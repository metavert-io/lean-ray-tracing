#!/usr/bin/env python3
"""Tests of scripts/prune_docs.py on small sites written the way doc-gen4 v4.33.1 writes them.

    python3 -I scripts/tests/test_prune_docs.py
"""

import contextlib
import importlib.util
import io
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True  # no __pycache__ folder in scripts/
SCRIPT = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "prune_docs.py")
spec = importlib.util.spec_from_file_location("prune_docs", SCRIPT)
prune_docs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(prune_docs)

DOCS = "https://docs.example.org"
ROOTS = {"RayTracing"}


def find(name):
    return f"{DOCS}/find/?pattern={name}#doc"


def page(root, body):
    """A page as doc-gen4 writes it, `root` being the way back to the site's root (`./`, `../`, ...)."""
    return (f'<!DOCTYPE html>\n<html lang="en">\n<head>\n<link rel="stylesheet" href="{root}style.css">\n'
            f'<script src="{root}declaration-data.js"></script>\n</head>\n<body>\n{body}</body>\n</html>')


def nav_link(href, text):
    return f'<div class="nav_link">\n<a href="{href}">{text}</a>\n</div>\n'


def section(module_path, title, children, is_file=True, open_=False):
    summary = (f'<summary>\n{title} (<a href="{module_path}">file</a>\n)</summary>\n' if is_file
               else f"<summary>{title}</summary>\n")
    attrs = f'class="nav_sect" data-path="{module_path}"' + (' open=""' if open_ else "")
    return f"<details {attrs}>\n{summary}{''.join(children)}</details>\n"


NAVBAR = page("./", (
    '<div class="navframe">\n<nav class="nav">\n<h3>General documentation</h3>\n'
    + nav_link("./", "index") + nav_link("./foundational_types.html", "foundational types")
    + nav_link("./tactics.html", "tactics") + nav_link("./references.html", "references")
    + '<h3>Library</h3>\n<div class="module_list">\n'
    + section("./Aesop.html", "Aesop", [nav_link("./Aesop/Check.html", "Check")])
    # A top-level module without submodules as a single link: doc-gen4 v4.33.1 writes a <details> for every
    # top-level module, but the script removes such a link as well.
    + nav_link("./Foo.html", "Foo")
    + section("./Init.html", "Init", [
        section("./Init/Data.html", "Data", [nav_link("./Init/Data/List.html", "List")], is_file=False),
        nav_link("./Init/Prelude.html", "Prelude")])
    + section("./Mathlib.html", "Mathlib", [
        section("./Mathlib/Order.html", "Order", [nav_link("./Mathlib/Order/Basic.html", "Basic")], is_file=False)])
    + section("./RayTracing.html", "RayTracing", [
        nav_link("./RayTracing/Halton.html", "Halton"), nav_link("./RayTracing/Rays.html", "Rays")])
    + section("./references.html", "references", [])
    + '</div>\n<div id="settings" hidden="hidden">\n<h3>Color scheme</h3>\n</div>\n</nav>\n</div>\n'))

RAYS = page("../", (
    '<div class="imports">\n<a href="../Mathlib.html">Mathlib</a>\n</div>\n'
    '<div class="decl" id="Rays.mt_hit_iff">\n'
    '<a href="../Mathlib/Order/Basic.html#le_refl">le_refl</a>\n'
    '<a href="../Init/Prelude.html#Nat.rec">Nat.rec</a>\n'
    '<a href="../Foo.html#%C2%ABFoo%C2%BB.rec">«Foo».rec</a>\n'
    '<a href="../Foo.html#%C2%ABFoo%C2%BB">«Foo»</a>\n'
    '<a href="../Mathlib/Order/Basic.html#some%20anchor">an anchor</a>\n'
    '<a href="../Mathlib/Order/Basic.html#a&amp;b">an anchor with an ampersand</a>\n'
    '<a href="../RayTracing/Halton.html#Halton.halton_discrepancy">a local declaration</a>\n'
    '<a href="../find/?pattern=Rays.unknown#doc">a name doc-gen4 did not find</a>\n'
    '<a href=".././proofs/example_1.html">proofs/example_1.lean</a>\n'
    '<a href="https://example.org/paper">a paper</a>\n'
    '<a href="#Rays.mt_hit_iff">this declaration</a>\n'
    '</div>\n'))

HALTON = page("../", (
    '<div class="decl" id="Halton.halton_discrepancy">\n<a href="../Init/Prelude.html#Nat">Nat</a>\n</div>\n'))

ROOT_PAGE = page("./", (
    '<div class="imports">\n<a href="./RayTracing/Rays.html">RayTracing.Rays</a>\n'
    '<a href="./RayTracing/Halton.html">RayTracing.Halton</a>\n</div>\n'))

TACTICS = page("./", (
    '<div id="Mathlib.Tactic.Ring.ring"> <div id="userName-ring">\n<h2>ring</h2>\n<dl>\n'
    '<dt>Defined in module:</dt>\n'
    '<dd><a href="./Mathlib/Tactic/Ring/Basic.html#Mathlib.Tactic.Ring.ring">Mathlib.Tactic.Ring.Basic</a></dd>\n'
    '</dl>\n</div> </div>\n'
    '<div id="Mathlib.Tactic.Ring.notIndexed"> <div id="userName-notIndexed">\n<h2>notIndexed</h2>\n<dl>\n'
    '<dt>Defined in module:</dt>\n'
    '<dd><a href="./Mathlib/Tactic/Ring/Basic.html#Mathlib.Tactic.Ring.notIndexed">Mathlib.Tactic.Ring.Basic</a>'
    '</dd>\n</dl>\n</div> </div>\n'))

REFERENCES = page("./", (
    '<li id="ref_example">An example reference. <small>'
    '<a href="./RayTracing/Halton.html#_backref_0" title="File: RayTracing.Halton">[0]</a> '
    '<a href="./Mathlib/Order/Basic.html#_backref_3" title="File: Mathlib.Order.Basic">[1]</a></small></li>\n'))

INDEX_PAGE = page("./", (
    '<a href="./RayTracing.html">RayTracing</a>\n<a href="./Init/Prelude.html#Nat">Nat</a>\n'
    '<a href="./find/?pattern=Nat#doc">find</a>\n'))

INDEX = {
    "declarations": {
        "Rays.mt_hit_iff": {"kind": "theorem", "docLink": "./RayTracing/Rays.html#Rays.mt_hit_iff"},
        "Halton.halton_discrepancy": {"kind": "theorem",
                                      "docLink": "./RayTracing/Halton.html#Halton.halton_discrepancy"},
        "Halton.Seq": {"kind": "structure", "docLink": "./RayTracing/Halton.html#Halton.Seq"},
        "Halton.instInhabitedSeq": {"kind": "instance",
                                    "docLink": "./RayTracing/Halton.html#Halton.instInhabitedSeq"},
        "Halton.instSort": {"kind": "instance", "docLink": "./RayTracing/Halton.html#Halton.instSort"},
        "le_refl": {"kind": "theorem", "docLink": "./Mathlib/Order/Basic.html#le_refl"},
        "Nat": {"kind": "inductive", "docLink": "./Init/Prelude.html#Nat"},
        "Inhabited": {"kind": "class", "docLink": "./Init/Prelude.html#Inhabited"},
        "instInhabitedNat": {"kind": "instance", "docLink": "./Init/Prelude.html#instInhabitedNat"},
        "«Foo»": {"kind": "inductive", "docLink": "./Foo.html#«Foo»"},
        "Mathlib.Tactic.Ring.ring": {"kind": "def",
                                     "docLink": "./Mathlib/Tactic/Ring/Basic.html#Mathlib.Tactic.Ring.ring"},
    },
    "instances": {"Inhabited": ["Halton.instInhabitedSeq", "instInhabitedNat"]},
    "instancesFor": {"Halton.Seq": ["Halton.instInhabitedSeq"], "Nat": ["instInhabitedNat"],
                     "_builtin_sortu": ["Halton.instSort"]},
    "modules": {
        "RayTracing": {"url": "./RayTracing.html", "importedBy": []},
        "RayTracing.Rays": {"url": "./RayTracing/Rays.html", "importedBy": ["RayTracing"]},
        "RayTracing.Halton": {"url": "./RayTracing/Halton.html", "importedBy": ["RayTracing"]},
        "Mathlib.Order.Basic": {"url": "./Mathlib/Order/Basic.html",
                                "importedBy": ["Mathlib", "RayTracing.Rays", "RayTracing.Halton"]},
        "Init.Prelude": {"url": "./Init/Prelude.html", "importedBy": ["Mathlib.Order.Basic"]},
    },
}

EXTERNAL_PAGES = ["Aesop.html", "Aesop/Check.html", "Foo.html", "Init.html", "Init/Data/List.html",
                  "Init/Prelude.html", "Mathlib.html", "Mathlib/Order/Basic.html", "Mathlib/Tactic/Ring/Basic.html"]


def write(folder, path, text):
    full = os.path.join(folder, path)
    os.makedirs(os.path.dirname(full), exist_ok=True)
    with open(full, "w", encoding="utf-8") as f:
        f.write(text)


def read(folder, path):
    with open(os.path.join(folder, path), encoding="utf-8") as f:
        return f.read()


def make_site(doc):
    """Writes a small doc-gen4 site with three pages of the library and nine of other modules to `doc`."""
    pages = {
        "index.html": INDEX_PAGE, "404.html": page("./", "not found\n"), "navbar.html": NAVBAR,
        "search.html": page("./", "search\n"), "foundational_types.html": page("./", "types\n"),
        "references.html": REFERENCES, "tactics.html": TACTICS, "RayTracing.html": ROOT_PAGE,
        "RayTracing/Rays.html": RAYS, "RayTracing/Halton.html": HALTON,
        "find/index.html": '<script src="./find.js"></script>\n',
    }
    for path, text in pages.items():
        write(doc, path, text)
    for path in EXTERNAL_PAGES:
        depth = path.count("/")
        root = "../" * depth or "./"
        write(doc, path, page(root, f'<a href="{root}Init/Prelude.html#Nat">Nat</a>\n'))
    for path in ("style.css", "declaration-data.js", "find/find.js", "references.bib"):
        write(doc, path, f"/* {path} */\n")
    write(doc, prune_docs.INDEX, json.dumps(INDEX, ensure_ascii=False))


def snapshot(folder):
    files = {}
    for path in prune_docs.site_files(folder):
        with open(os.path.join(folder, path), "rb") as f:
            files[path] = f.read()
    return files


def run_prune(doc, site, roots=ROOTS):
    """Runs the script's work in this process; returns what it printed."""
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        prune_docs.prune(doc, site, roots, DOCS)
    return out.getvalue()


class Declarations(unittest.TestCase):
    declarations = INDEX["declarations"]

    def test_names(self):
        self.assertEqual(prune_docs.declaration("le_refl", self.declarations), "le_refl")
        self.assertIsNone(prune_docs.declaration("_backref_3", self.declarations))
        self.assertIsNone(prune_docs.declaration("Mathlib.Tactic.Ring.notIndexed", self.declarations))

    def test_eliminators_stand_for_their_type(self):
        self.assertEqual(prune_docs.declaration("Nat.rec", self.declarations), "Nat")
        self.assertEqual(prune_docs.declaration("Nat.casesOn", self.declarations), "Nat")
        self.assertIsNone(prune_docs.declaration("Nat.recAux", self.declarations))
        self.assertIsNone(prune_docs.declaration("Int.rec", self.declarations))

    def test_percent_encoded_names(self):
        self.assertEqual(prune_docs.declaration("%C2%ABFoo%C2%BB", self.declarations), "«Foo»")
        # Decoded before the eliminator is looked for (it used to stay encoded and miss).
        self.assertEqual(prune_docs.declaration("%C2%ABFoo%C2%BB.rec", self.declarations), "«Foo»")
        self.assertIsNone(prune_docs.declaration("some%20anchor", self.declarations))

    def test_a_name_with_a_percent_sign_is_not_decoded(self):
        declarations = {"«term_%20_»": {}, "«term_%_»": {}}
        self.assertEqual(prune_docs.declaration("«term_%20_»", declarations), "«term_%20_»")
        self.assertEqual(prune_docs.declaration("«term_%_»", declarations), "«term_%_»")
        self.assertEqual(prune_docs.declaration("«term_%20_».rec", declarations), "«term_%20_»")

    def test_find_link_encodes_once(self):
        self.assertEqual(prune_docs.find_link(DOCS, "Nat.add"), find("Nat.add"))
        self.assertEqual(prune_docs.find_link(DOCS, "«Foo»"), find("%C2%ABFoo%C2%BB"))
        self.assertEqual(prune_docs.find_link(DOCS, "«term_%_»"), find("%C2%ABterm_%25_%C2%BB"))
        self.assertEqual(prune_docs.find_link(DOCS, "«a b»"), find("%C2%ABa%20b%C2%BB"))
        self.assertEqual(prune_docs.find_link(DOCS, "f!*'()"), find("f!*'()"))
        self.assertEqual(prune_docs.find_link(DOCS, "a&b#c"), find("a%26b%23c"))


class Roots(unittest.TestCase):
    def test_top_level_root(self):
        for module in ("RayTracing", "RayTracing.Rays", "RayTracing.Rays.Deeper"):
            self.assertTrue(prune_docs.is_local(module, {"RayTracing"}), module)
        for module in ("RayTracingExtra", "Mathlib", "Init.RayTracing"):
            self.assertFalse(prune_docs.is_local(module, {"RayTracing"}), module)

    def test_dotted_roots(self):
        roots = {"RayTracing.Rays", "RayTracing.Halton"}
        for module in ("RayTracing.Rays", "RayTracing.Rays.Deeper", "RayTracing.Halton"):
            self.assertTrue(prune_docs.is_local(module, roots), module)
        for module in ("RayTracing", "RayTracing.RaysExtra", "RayTracing.Refraction", "Rays"):
            self.assertFalse(prune_docs.is_local(module, roots), module)
        self.assertTrue(prune_docs.leads_to_local("RayTracing", roots))
        self.assertFalse(prune_docs.leads_to_local("RayTracing.Refraction", roots))
        self.assertFalse(prune_docs.leads_to_local("Ray", roots))


class Links(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.doc = self.tmp.name
        make_site(self.doc)
        self.files = prune_docs.site_files(self.doc)
        self.external = set(EXTERNAL_PAGES)
        self.counts = {"declaration links": 0, "module links": 0}

    def tearDown(self):
        self.tmp.cleanup()

    def rewrite(self, page, text):
        return prune_docs.rewrite_links(page, text, self.files, self.external, INDEX["declarations"], DOCS,
                                        self.counts)

    def test_module_page(self):
        new = self.rewrite("RayTracing/Rays.html", RAYS)
        self.assertIn(f'href="{DOCS}/Mathlib.html"', new)
        self.assertIn(f'href="{find("le_refl")}"', new)
        self.assertIn(f'href="{find("Nat")}"', new)  # Nat.rec
        self.assertIn(f'href="{find("%C2%ABFoo%C2%BB")}">«Foo».rec<', new)
        self.assertIn(f'href="{find("%C2%ABFoo%C2%BB")}">«Foo»<', new)
        self.assertNotIn("%25", new)
        # Anchors that name no declaration keep their module page.
        self.assertIn(f'href="{DOCS}/Mathlib/Order/Basic.html#some%20anchor"', new)
        self.assertIn(f'href="{DOCS}/Mathlib/Order/Basic.html#a&amp;b"', new)
        # The library's own links, links within the page and absolute links stay as they are.
        for kept in ('href="../RayTracing/Halton.html#Halton.halton_discrepancy"',
                     'href="../find/?pattern=Rays.unknown#doc"', 'href="https://example.org/paper"',
                     'href="#Rays.mt_hit_iff"', 'href="../style.css"', 'src="../declaration-data.js"'):
            self.assertIn(kept, new)
        self.assertEqual(self.counts, {"declaration links": 4, "module links": 3})

    def test_references_page_links_backrefs_to_their_module(self):
        new = self.rewrite("references.html", REFERENCES)
        self.assertIn(f'href="{DOCS}/Mathlib/Order/Basic.html#_backref_3"', new)
        self.assertIn('href="./RayTracing/Halton.html#_backref_0"', new)
        self.assertNotIn("find/?pattern=_backref", new)

    def test_tactics_page_links_declarations_by_name(self):
        new = self.rewrite("tactics.html", TACTICS)
        self.assertIn(f'href="{find("Mathlib.Tactic.Ring.ring")}"', new)
        self.assertIn(f'href="{DOCS}/Mathlib/Tactic/Ring/Basic.html#Mathlib.Tactic.Ring.notIndexed"', new)

    def test_static_page(self):
        new = self.rewrite("index.html", INDEX_PAGE)
        self.assertIn(f'href="{find("Nat")}"', new)
        self.assertIn('href="./RayTracing.html"', new)
        self.assertIn('href="./find/?pattern=Nat#doc"', new)

    def test_dead_links_keep_their_text(self):
        dead = []
        new = prune_docs.unlink_dead("RayTracing/Rays.html", RAYS, self.files, dead)
        self.assertEqual(dead, ["RayTracing/Rays.html: .././proofs/example_1.html"])
        self.assertIn("\nproofs/example_1.lean\n", new)
        self.assertNotIn("proofs/example_1.html", new)
        self.assertIn('<a href="../Mathlib/Order/Basic.html#le_refl">', new)


class Navbar(unittest.TestCase):
    def entries(self, text):
        return [m.group(1) or m.group(2) for m in re.finditer(r'data-path="([^"]*)"|<a href="([^"]*)">', text)]

    def test_top_level_root(self):
        new, removed = prune_docs.prune_navbar(NAVBAR, {"RayTracing"})
        self.assertEqual(removed, 4)  # Aesop, Foo, Init, Mathlib
        self.assertEqual(self.entries(new), [
            "./", "./foundational_types.html", "./tactics.html", "./references.html",
            "./RayTracing.html", "./RayTracing.html", "./RayTracing/Halton.html", "./RayTracing/Rays.html",
            "./references.html", "./references.html"])
        self.assertNotIn("Foo", new)
        self.assertIn('<div id="settings" hidden="hidden">', new)

    def test_dotted_root_keeps_the_sections_above_it(self):
        new, removed = prune_docs.prune_navbar(NAVBAR, {"RayTracing.Rays"})
        self.assertEqual(removed, 5)  # Aesop, Foo, Init, Mathlib, and Halton inside RayTracing
        self.assertIn('data-path="./RayTracing.html"', new)
        self.assertIn('<a href="./RayTracing/Rays.html">Rays</a>', new)
        self.assertNotIn("Halton", new)

    def test_unbalanced(self):
        with self.assertRaises(SystemExit):
            prune_docs.prune_navbar(NAVBAR.replace("</details>", "", 1), ROOTS)
        with self.assertRaises(SystemExit):
            prune_docs.prune_navbar(NAVBAR + "</details>", ROOTS)


class Prune(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.doc = os.path.join(self.tmp.name, "doc")
        self.site = os.path.join(self.tmp.name, "site")
        make_site(self.doc)

    def tearDown(self):
        self.tmp.cleanup()

    def test_site(self):
        before = snapshot(self.doc)
        output = run_prune(self.doc, self.site)
        self.assertEqual(snapshot(self.doc), before, "doc-gen4's output must stay as it is")
        self.assertEqual(prune_docs.site_files(self.site), set(before) - set(EXTERNAL_PAGES))
        self.assertIn("every relative link resolves", output)
        self.assertIn("navbar.html: removed 4 entries", output)
        self.assertIn("kept 5 of 11 declarations", output)
        rays = read(self.site, "RayTracing/Rays.html")
        self.assertIn(f'href="{find("le_refl")}"', rays)
        self.assertNotIn("proofs/example_1.html", rays)
        index = json.loads(read(self.site, prune_docs.INDEX))
        self.assertEqual(set(index["declarations"]), {"Rays.mt_hit_iff", "Halton.halton_discrepancy", "Halton.Seq",
                                                      "Halton.instInhabitedSeq", "Halton.instSort"})
        self.assertEqual(index["instances"], {})
        self.assertEqual(index["instancesFor"], {"Halton.Seq": ["Halton.instInhabitedSeq"],
                                                 "_builtin_sortu": ["Halton.instSort"]})
        self.assertEqual(index["modules"]["RayTracing.Rays"]["importedBy"], ["RayTracing"])
        self.assertEqual(set(index["modules"]), {"RayTracing", "RayTracing.Rays", "RayTracing.Halton"})
        self.assertEqual(read(self.site, "style.css"), read(self.doc, "style.css"))

    def test_again_after_an_incremental_rebuild(self):
        run_prune(self.doc, self.site)
        # The next `lake build RayTracing:docs` rewrites a page of the library; the earlier output is replaced.
        write(self.doc, "RayTracing/Halton.html",
              HALTON.replace("</div>", '<a href="../Mathlib/Order/Basic.html#le_refl">le_refl</a>\n</div>'))
        write(self.site, "RayTracing/Old.html", page("../", "an earlier page\n"))
        output = run_prune(self.doc, self.site)
        self.assertIn("every relative link resolves", output)
        halton = read(self.site, "RayTracing/Halton.html")
        self.assertIn(f'href="{find("le_refl")}">le_refl<', halton)
        self.assertIn(f'href="{find("Nat")}">Nat<', halton)
        self.assertIn(f'href="{find("le_refl")}"', read(self.site, "RayTracing/Rays.html"))
        self.assertFalse(os.path.exists(os.path.join(self.site, "RayTracing/Old.html")))
        for path in EXTERNAL_PAGES:
            self.assertTrue(os.path.exists(os.path.join(self.doc, path)), path)

    def test_dotted_root(self):
        output = run_prune(self.doc, self.site, {"RayTracing.Rays"})
        self.assertIn("every relative link resolves", output)
        files = prune_docs.site_files(self.site)
        self.assertIn("RayTracing/Rays.html", files)
        self.assertNotIn("RayTracing.html", files)
        self.assertNotIn("RayTracing/Halton.html", files)
        # Modules outside the roots are linked to the documentation site, even the package's own.
        self.assertIn(f'href="{find("Halton.halton_discrepancy")}"', read(self.site, "RayTracing/Rays.html"))
        self.assertIn(f'href="{DOCS}/RayTracing.html"', read(self.site, "index.html"))
        self.assertIn(f'href="{DOCS}/RayTracing/Halton.html#_backref_0"', read(self.site, "references.html"))
        self.assertIn('<a href="./RayTracing/Rays.html">Rays</a>', read(self.site, "navbar.html"))
        index = json.loads(read(self.site, prune_docs.INDEX))
        self.assertEqual(set(index["modules"]), {"RayTracing.Rays"})
        self.assertEqual(index["modules"]["RayTracing.Rays"]["importedBy"], [])

    def test_refuses_to_write_into_doc_gen4s_output(self):
        before = snapshot(self.doc)
        for site in (self.doc, os.path.join(self.doc, "site"), self.tmp.name):
            with self.assertRaises(SystemExit, msg=site):
                run_prune(self.doc, site)
        self.assertEqual(snapshot(self.doc), before)

    def test_refuses_a_folder_with_other_files(self):
        write(self.site, "notes.txt", "keep me\n")
        with self.assertRaises(SystemExit):
            run_prune(self.doc, self.site)
        self.assertEqual(read(self.site, "notes.txt"), "keep me\n")
        # An earlier output for other roots holds pages that are not the library's under the new roots.
        os.remove(os.path.join(self.site, "notes.txt"))
        run_prune(self.doc, self.site)
        with self.assertRaises(SystemExit):
            run_prune(self.doc, self.site, {"RayTracing.Rays"})
        self.assertTrue(os.path.exists(os.path.join(self.site, "RayTracing/Halton.html")))

    def test_refuses_a_file(self):
        write(self.tmp.name, "site", "a file\n")
        with self.assertRaises(SystemExit):
            run_prune(self.doc, self.site)

    def test_no_pages_of_the_roots(self):
        with self.assertRaises(SystemExit):
            run_prune(self.doc, self.site, {"Nothing"})
        self.assertFalse(os.path.exists(self.site))

    def test_broken_link(self):
        script = '<script src="../missing.js"></script>\n</body>'
        write(self.doc, "RayTracing/Rays.html", RAYS.replace("</body>", script))
        with self.assertRaises(SystemExit):
            run_prune(self.doc, self.site)


class CommandLine(unittest.TestCase):
    def test_runs_isolated(self):
        with tempfile.TemporaryDirectory() as tmp:
            doc, site = os.path.join(tmp, "doc"), os.path.join(tmp, "site")
            make_site(doc)
            result = subprocess.run([sys.executable, "-I", SCRIPT, doc, site, "--docs-url", DOCS + "/"],
                                    capture_output=True, text=True, cwd=tmp)
            self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
            self.assertIn("every relative link resolves", result.stdout)
            self.assertIn(f'href="{find("le_refl")}"', read(site, "RayTracing/Rays.html"))
            result = subprocess.run([sys.executable, "-I", SCRIPT, doc], capture_output=True, text=True, cwd=tmp)
            self.assertEqual(result.returncode, 2)


if __name__ == "__main__":
    unittest.main()
