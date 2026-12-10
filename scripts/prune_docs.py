#!/usr/bin/env python3
"""Copy the doc-gen4 site with only this library's pages, linking everything else to the official documentation.

    python3 scripts/prune_docs.py docbuild/.lake/build/doc docbuild/.lake/build/site

doc-gen4 v4.33.1 writes a page for every module the library imports: Lean's core libraries, Batteries, Mathlib
and the rest, about 8,700 pages and more than GitHub Pages' limit of 1 GB for a site. This script copies the site
without the pages of the modules outside the library (`--root`, default RayTracing; a root may be a module such as
RayTracing.Rays) and points the links to them at the official Mathlib documentation (`--docs-url`), which documents
Lean, Batteries and Mathlib's other dependencies as well:

- a link to a declaration (to an anchor that is the name of a declaration, on any page) becomes
  `<docs-url>/find/?pattern=<name>#doc`, which looks the name up, so it still works after the declaration has
  moved to another module; an eliminator such as `Nat.rec`, which the search index leaves out, links to its type
  instead;
- a link to a module, or to an anchor of a module page that names no declaration, goes to the module's page.

These are the links that doc-gen4's interproject linking (doc-gen4 pull request 396) writes; no doc-gen4 release
has it yet. The search index (declarations/declaration-data.bmp) and the navigation bar keep only the library's
modules. A link that leads nowhere even in doc-gen4's own output (doc-gen4 turns a file name such as
`proofs/x.lean` in a docstring into a link to `proofs/x.html`, also when the file belongs to another project)
loses its link and keeps its text. Finally, every relative link in the new site must point at a file that exists,
or the script fails.

doc-gen4's output is left as it is, so the script gives the same site when it runs again after the next
`lake build RayTracing:docs`. The folder it writes to must be new, empty or an earlier output of the script
(which it replaces).
"""

import argparse
import html
import json
import os
import posixpath
import re
import shutil
import sys
import urllib.parse

DOCS_URL = "https://leanprover-community.github.io/mathlib4_docs"
# Pages of doc-gen4 that are not modules, and folders that hold no module pages (as doc-gen4's
# `scanModuleHtmlFiles` has them).
STATIC_PAGES = {"index.html", "404.html", "navbar.html", "search.html", "foundational_types.html",
                "references.html", "tactics.html"}
STATIC_DIRS = {"find", "declarations", "src"}
INDEX = "declarations/declaration-data.bmp"
# The eliminators Lean generates for an inductive type, which doc-gen4's search index leaves out.
ELIMINATORS = {"rec", "recOn", "casesOn", "noConfusion", "noConfusionType", "below", "brecOn"}
# The characters that JavaScript's encodeURIComponent leaves as they are (besides letters, digits and `_.-~`).
URI_COMPONENT_SAFE = "!*'()"

# doc-gen4 writes every attribute as name="value", escaping & < > and ".
ATTR = re.compile(r'(\s(?:href|src)=")([^"]*)(")')
ANCHOR = re.compile(r'<a\s[^>]*?\bhref="([^"]*)"[^>]*>(.*?)</a>', re.S)
# The navigation bar's sections (<details data-path="...">, opening and closing tags) and its links to single
# modules (<div class="nav_link"><a href="...">...</a></div>).
NAV_ITEM = re.compile(r'<(/?)details\b[^>]*>'
                      r'|<div class="nav_link[^"]*">\s*<a\s[^>]*?\bhref="([^"]*)"[^>]*>[^<]*</a>\s*</div>')
DATA_PATH = re.compile(r'\sdata-path="([^"]*)"')
SCHEME = re.compile(r"^[A-Za-z][A-Za-z0-9+.-]*:")


def escape(value):
    """Escapes an attribute value as doc-gen4 does."""
    return value.replace("&", "&amp;").replace("<", "&lt;").replace(">", "&gt;").replace('"', "&quot;")


def site_files(doc_dir):
    """Every file of the site, as a path relative to `doc_dir` with `/` separators."""
    files = set()
    for folder, _, names in os.walk(doc_dir):
        rel = os.path.relpath(folder, doc_dir)
        for name in names:
            files.add(posixpath.normpath(posixpath.join(rel.replace(os.sep, "/"), name)))
    return files


def module_of(path):
    """The module whose page is `path`, or None if `path` is not a module page."""
    if not path.endswith(".html") or path in STATIC_PAGES or path.split("/")[0] in STATIC_DIRS:
        return None
    return path[: -len(".html")].replace("/", ".")


def is_local(module, roots):
    """Whether `module` is one of the library's: a root, or a module whose name starts with a root and a dot."""
    return any(module == root or module.startswith(root + ".") for root in roots)


def leads_to_local(module, roots):
    """Whether the navigation bar's entry of `module` holds modules of the library: `module` is one of them, or a
    root is a module under it (as RayTracing.Rays is under RayTracing)."""
    return is_local(module, roots) or any(root.startswith(module + ".") for root in roots)


def resolve(page, link, files):
    """The site file that the relative link `link` on `page` points at, or None if it is not a relative link.

    Returns `(target, fragment)`; `target` is the path relative to the site root, which may not exist."""
    if not link or link.startswith("#") or link.startswith("//") or SCHEME.match(link):
        return None
    path, _, fragment = link.partition("#")
    path = path.partition("?")[0]
    target = posixpath.normpath(posixpath.join(posixpath.dirname(page), path)) if path else page
    for candidate in (target, urllib.parse.unquote(target)):
        for file in (candidate, posixpath.normpath(posixpath.join(candidate, "index.html"))):
            if file in files:
                return file, fragment
    return target, fragment


def declaration(fragment, declarations):
    """The declaration that the anchor `fragment` of a module page stands for, or None if it names none.

    doc-gen4 writes a declaration's name as its anchor; a link written by hand may percent-encode it. An
    eliminator such as `Nat.rec`, which the search index leaves out, stands for its type (`Nat`)."""
    names = dict.fromkeys((fragment, urllib.parse.unquote(fragment)))
    for name in names:
        if name in declarations:
            return name
    for name in names:
        parent, _, last = name.rpartition(".")
        if last in ELIMINATORS and parent in declarations:
            return parent
    return None


def find_link(docs_url, name):
    """The link that looks up the declaration `name` on the documentation site at `docs_url`."""
    return f"{docs_url}/find/?pattern={urllib.parse.quote(name, safe=URI_COMPONENT_SAFE)}#doc"


def unlink_dead(page, text, files, dead):
    """Keeps the text of the links on `page` that lead nowhere in doc-gen4's own output, and drops the links.

    doc-gen4 links every `Path/To/File.lean` in a docstring to `Path/To/File.html`, even when that file belongs to
    another project and has no page here."""

    def replace(match):
        resolved = resolve(page, html.unescape(match.group(1)), files)
        if resolved is None or resolved[0] in files:
            return match.group(0)
        dead.append(f"{page}: {match.group(1)}")
        return match.group(2)

    return ANCHOR.sub(replace, text)


def rewrite_links(page, text, files, external, declarations, docs_url, counts):
    """Points the links on `page` that go to an external module's page at the documentation site."""

    def replace(match):
        resolved = resolve(page, html.unescape(match.group(2)), files)
        if resolved is None or resolved[0] not in external:
            return match.group(0)
        target, fragment = resolved
        name = declaration(fragment, declarations) if fragment else None
        if name is not None:
            new = find_link(docs_url, name)
            counts["declaration links"] += 1
        else:
            new = f"{docs_url}/{target}" + (f"#{fragment}" if fragment else "")
            counts["module links"] += 1
        return match.group(1) + escape(new) + match.group(3)

    return ATTR.sub(replace, text)


def prune_navbar(text, roots):
    """Removes the navigation bar's sections and links of the modules that are not the library's.

    A section (<details>) goes with everything in it, unless it holds modules of the library: then only the entries
    in it that hold none go. Returns the new text and the number of entries removed."""

    def goes(link):
        module = module_of(posixpath.normpath(html.unescape(link)))
        return module is not None and not leads_to_local(module, roots)

    spans, sections = [], []  # for each open section: where it starts, and whether it goes
    for item in NAV_ITEM.finditer(text):
        inside_removed = any(removed for _, removed in sections)
        if item.group(2) is not None:  # a link to a module
            if not inside_removed and goes(item.group(2)):
                spans.append((item.start(), item.end()))
        elif not item.group(1):  # a section opens
            path = DATA_PATH.search(item.group(0))
            sections.append((item.start(), path is not None and goes(path.group(1))))
        else:  # a section closes
            if not sections:
                sys.exit("prune_docs: navbar.html has unbalanced <details> elements")
            start, removed = sections.pop()
            if removed and not any(outer for _, outer in sections):
                spans.append((start, item.end()))
    if sections:
        sys.exit("prune_docs: navbar.html has unbalanced <details> elements")
    for begin, end in sorted(spans, reverse=True):
        text = text[:begin] + text[end:].lstrip("\n")
    return text, len(spans)


def prune_index(index, local_modules, files):
    """Keeps the library's declarations, instances and modules in the search index."""

    def local_link(link):
        target = posixpath.normpath(link.partition("#")[0])
        return target in files and module_of(target) in local_modules

    declarations = {name: info for name, info in index["declarations"].items() if local_link(info["docLink"])}
    instance_lists = {}
    for field in ("instances", "instancesFor"):
        instance_lists[field] = {}
        for key, names in index[field].items():
            kept = [name for name in names if name in declarations]
            # A class or type has its instances listed on its own page; the foundational types page lists the
            # instances of `_builtin_prop` and the like, which are no declarations.
            if kept and (key in declarations or key not in index["declarations"]):
                instance_lists[field][key] = kept
    modules = {name: {**info, "importedBy": [m for m in info["importedBy"] if m in local_modules]}
               for name, info in index["modules"].items() if name in local_modules}
    return {"declarations": declarations, **instance_lists, "modules": modules}


def check_links(doc_dir, files, index):
    """Every relative link and script in the site, and every link of the search index, that leads nowhere."""
    broken = []
    for page in sorted(f for f in files if f.endswith(".html")):
        with open(os.path.join(doc_dir, page), encoding="utf-8") as f:
            text = f.read()
        for match in ATTR.finditer(text):
            resolved = resolve(page, html.unescape(match.group(2)), files)
            if resolved is not None and resolved[0] not in files:
                broken.append(f"{page}: {match.group(2)}")
    for name, info in index["declarations"].items():
        if posixpath.normpath(info["docLink"].partition("#")[0]) not in files:
            broken.append(f"{INDEX}: declaration {name}: {info['docLink']}")
    for name, info in index["modules"].items():
        if posixpath.normpath(info["url"]) not in files:
            broken.append(f"{INDEX}: module {name}: {info['url']}")
    for field in ("instances", "instancesFor"):
        for key, names in index[field].items():
            broken += [f"{INDEX}: {field} {key}: {name}" for name in names if name not in index["declarations"]]
    return broken


def megabytes(doc_dir, files):
    return sum(os.path.getsize(os.path.join(doc_dir, f)) for f in files) / 1e6


def clear_output(doc_dir, site_dir, roots):
    """Makes way for the new site in `site_dir`, which must be new, empty or an earlier output of this script: a
    site with a search index, a navigation bar and only pages of the library, which goes."""
    source, output = os.path.realpath(doc_dir), os.path.realpath(site_dir)
    if output == source or output.startswith(source + os.sep) or source.startswith(output + os.sep):
        sys.exit(f"prune_docs: write the site to a folder outside {doc_dir}, not {site_dir}")
    if not os.path.lexists(site_dir):
        return
    if os.path.islink(site_dir) or not os.path.isdir(site_dir):
        sys.exit(f"prune_docs: {site_dir} is not a folder")
    files = site_files(site_dir)
    earlier = (INDEX in files and "navbar.html" in files
               and all(is_local(m, roots) for f in files if (m := module_of(f)) is not None))
    if os.listdir(site_dir) and not earlier:
        sys.exit(f"prune_docs: {site_dir} holds files that are not an earlier output of this script; "
                 "remove them or choose another folder")
    shutil.rmtree(site_dir)


def prune(doc_dir, site_dir, roots, docs_url):
    """Writes the site in `doc_dir` with only the pages of the modules under `roots` to `site_dir`."""
    if not os.path.isdir(doc_dir):
        sys.exit(f"prune_docs: {doc_dir} is not a folder")
    files = site_files(doc_dir)
    modules = {m: f for f in files if (m := module_of(f)) is not None}
    local = {m for m in modules if is_local(m, roots)}
    external = {f for m, f in modules.items() if m not in local}
    if not local:
        sys.exit(f"prune_docs: no pages of {', '.join(sorted(roots))} in {doc_dir}")
    if INDEX not in files:
        sys.exit(f"prune_docs: {doc_dir} has no {INDEX}")
    clear_output(doc_dir, site_dir, roots)
    print(f"site: {megabytes(doc_dir, files):.1f} MB in {len(files)} files, "
          f"{len(local)} pages of the library and {len(external)} of other modules")

    with open(os.path.join(doc_dir, INDEX), encoding="utf-8") as f:
        index = json.load(f)
    kept = files - external
    counts, dead = {"declaration links": 0, "module links": 0}, []
    for page in sorted(kept):
        source, target = os.path.join(doc_dir, page), os.path.join(site_dir, page)
        os.makedirs(os.path.dirname(target), exist_ok=True)
        if page == INDEX:
            continue  # written below
        if not page.endswith(".html"):
            shutil.copyfile(source, target)
            continue
        with open(source, encoding="utf-8", newline="") as f:
            text = f.read()
        if page == "navbar.html":
            text, removed = prune_navbar(text, roots)
            print(f"navbar.html: removed {removed} entries of other libraries")
        text = unlink_dead(page, text, files, dead)
        text = rewrite_links(page, text, files, external, index["declarations"], docs_url, counts)
        with open(target, "w", encoding="utf-8", newline="") as f:
            f.write(text)
    print(f"pointed {counts['declaration links']} links to declarations and {counts['module links']} links to "
          f"modules at {docs_url}")
    for link in dead:
        print(f"dropped a link that leads nowhere in doc-gen4's output, kept its text: {link}")

    pruned = prune_index(index, local, files)
    with open(os.path.join(site_dir, INDEX), "w", encoding="utf-8") as f:
        json.dump(pruned, f, ensure_ascii=False, separators=(",", ":"))
    print(f"{INDEX}: kept {len(pruned['declarations'])} of {len(index['declarations'])} declarations")

    broken = check_links(site_dir, kept, pruned)
    for link in broken[:50]:
        print(f"broken link: {link}")
    if broken:
        sys.exit(f"prune_docs: {len(broken)} links lead nowhere")
    print(f"published site: {megabytes(site_dir, kept):.1f} MB in {len(kept)} files in {site_dir}; "
          "every relative link resolves")


def main():
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("doc_dir", help="the site doc-gen4 wrote, e.g. docbuild/.lake/build/doc (left as it is)")
    parser.add_argument("site_dir", help="the folder to write the site to, e.g. docbuild/.lake/build/site: new, "
                                         "empty or an earlier output of this script, which it replaces")
    parser.add_argument("--root", action="append", dest="roots", metavar="ROOT",
                        help="a root module of the library, whose modules keep their pages; may be given more than "
                             "once (default: RayTracing)")
    parser.add_argument("--docs-url", default=DOCS_URL, help=f"where the other modules are documented ({DOCS_URL})")
    args = parser.parse_args()
    prune(args.doc_dir, args.site_dir, set(args.roots or ["RayTracing"]), args.docs_url.rstrip("/"))


if __name__ == "__main__":
    main()
