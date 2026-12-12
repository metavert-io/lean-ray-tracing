# Contributing

Issues and pull requests are welcome: bug reports, clearer statements or docstrings, new results about rays, light,
refraction, spherical geometry or sampling, ports to newer versions of Lean and Mathlib, and pointers to earlier work
we missed (see "Prior art and credit" in the [README](README.md)). For a larger change, please open an issue first
so that we can agree on the approach.

## Build and test

You need elan, git and Python 3 (see [Building and checking](README.md#building-and-checking)). From the repository
folder:

```bash
lake exe cache get
lake build 2>&1 | tee build.log
grep -E "declaration uses .sorry." build.log || echo "ok: no sorry"
lake env lean examples/Quickstart.lean
python3 scripts/check_axioms.py
```

`lake exe cache get` downloads Mathlib's prebuilt files (once). `lake build` builds the twelve libraries and
`RayTracing.lean`; it must end with `Build completed successfully`. The `grep` line must print `ok: no sorry`, the
example must compile, and `check_axioms.py` must report that every target uses only `propext`, `Classical.choice`
and `Quot.sound`. Continuous integration ([.github/workflows/build.yml](.github/workflows/build.yml)) runs the same
checks on every push and pull request.

To work on one library, `lake build +RayTracing.Halton` builds that module alone, and
`python3 scripts/check_axioms.py Halton` checks only its targets.

If you change [scripts/prune_docs.py](scripts/prune_docs.py), which writes the published API documentation, run its
tests: `python3 -I scripts/tests/test_prune_docs.py`.

## What a change should keep

- **No `sorry`, no new `axiom`, no `native_decide`.** If you add a headline theorem, add it to `TARGETS` in
  [scripts/check_axioms.py](scripts/check_axioms.py).
- **One import.** Each file in `RayTracing/` imports only `Mathlib`, so that it can be imported or copied on its own,
  and keeps its five-line header with the licence and the citation. If two files need the same helper, each keeps
  its own copy, in its own namespace. The one exception is `SmoothIllumination.lean`, which imports
  `RayTracing.Illumination` to build on its released definitions instead of repeating them. A new library gets a file
  in `RayTracing/`, a line in `RayTracing.lean`, a root in `lakefile.toml` and a row in the README's table.
- **Names.** Public names are other people's API: renaming a declaration or changing its statement breaks their
  proofs. Say so in the pull request, so that it can go into a new major version.
- **Versions.** Lean `v4.33.1` and Mathlib `v4.33.1` (`lean-toolchain`, `lake-manifest.json`). A move to newer
  versions is welcome as a pull request of its own; it also moves the doc-gen4 tag in
  [docbuild/lakefile.toml](docbuild/lakefile.toml) to the new Lean version. Then, in `docbuild/`, undo the
  doc-gen4 patch with `bash apply-doc-gen4-patch.sh --revert` (git does not check out another doc-gen4 over it;
  `git -C ../.lake/packages/doc-gen4 checkout -- lakefile.lean` does the same) and run
  `MATHLIB_NO_CACHE_ON_UPDATE=1 lake update doc-gen4`. The doc-gen4 patch in `docbuild/` is written for v4.33.1.
  doc-gen4 v4.37.0 and later have its fix: from there on, delete the patch, `apply-doc-gen4-patch.sh` and the step
  of the docs workflow that runs it (for a version in between, redo the patch).
- **Docstrings.** Every definition and theorem that others may use has a docstring that says in words what it
  states; the API documentation is generated from them. Add a line to [CHANGELOG.md](CHANGELOG.md).
- **Style.** Mathlib's naming conventions and layout as far as practical; please keep new lines to at most 100
  characters.

## Licence of contributions

Contributions are accepted under the MIT License ([LICENSE](LICENSE)), the licence of everything in this repository
written for it.

`scripts/check-public.sh` is a check the maintainers run before publishing; contributors do not need it.
