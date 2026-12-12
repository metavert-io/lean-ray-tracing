# Changelog

Notable changes to lean-ray-tracing. Version numbers follow [semantic versioning](https://semver.org/): renaming a
public declaration or changing its statement means a new major version.

## 1.1.0 (2026-12-12)

Two new libraries, still for Lean `v4.33.1` and Mathlib `v4.33.1`. Every declaration of 1.0.0 is unchanged.

### Added

- `RayTracing.PolytopeEuler`: convex polyhedra in `ℝ³` as convex hulls of finite point sets; Euler's formula
  `V − E + F = 2` by a sweep with a generic linear functional (`euler`, `euler_finset`), `E ≤ 3V − 6` (`edges_le`),
  the angle sum of a convex polygon (`angle_sum`), Descartes' theorem on angular defects (`descartes`,
  `descartes_polyhedron`), positive defects (`defect_pos`), convex deltahedra (`deltahedron_facets_le`) and the
  frustum of MathOverflow 376267 (`frus_visible`). It was built for that problem on Left to Solve and is not part of
  Following the Light.
- `RayTracing.SmoothIllumination`: outer normals and the normal-cone criterion for illumination (`illuminates_iff`);
  Hadwiger's and Boltyanski's theorems in every dimension: smooth bodies, and bodies with at most `n` singular
  boundary points, are illuminated by `n + 1` directions (`smooth_illuminated`, `boltyanski`), bodies with `m`
  singular points by `n + 1 + (m − n)` (`exists_illuminating_finset_le`), and no convex body by `n`
  (`not_illuminated_of_le`); Boltyanski's equivalence of covering and illumination (`coveredBy_iff_illuminated`), and
  the same counts as covers by smaller homothets. It imports `RayTracing.Illumination` for `CoveredBy`,
  `Illuminates` and `coveredBy_of_illuminates`, the first module of this library that imports another one.
- Six targets in `scripts/check_axioms.py`, 23 in all.

### Fixed

- The docs workflow no longer runs out of memory: `docbuild/apply-doc-gen4-patch.sh` applies doc-gen4's fix for
  it (in doc-gen4 from v4.37.0-rc1 on) to the pinned doc-gen4 v4.33.1, and `--revert` undoes it before
  `lake update doc-gen4` moves doc-gen4 to another version. The workflow adds swap space as a margin and reports
  the most memory in use, also when the build fails.

### Changed

- The API documentation site has this library's pages only, which GitHub Pages can host; names from Mathlib and
  Lean link to the official Mathlib documentation. `scripts/prune_docs.py` writes this site to a folder of its own
  and leaves doc-gen4's output as it is; its tests run with `python3 -I scripts/tests/test_prune_docs.py`.
- The site is published from `main`, and republished after each release by running the docs workflow on `main`.
- `scripts/check_axioms.py` prints wider columns, for the longer module and theorem names.

## 1.0.0 (2026-12-09)

First release, for Lean `v4.33.1` and Mathlib `v4.33.1`.

The ten libraries are the toolkits of [Following the Light](https://github.com/metavert-io/following-the-light)
1.1.0, moved under `RayTracing/` so that their module names cannot collide with modules of other projects
(`toolkits/Rays.lean` is now the module `RayTracing.Rays`, and so on). Every declaration, namespace, statement and
proof is unchanged; the only edit to each file is its five-line header, which now names this repository.

### Added

- `RayTracing.Rays`: rays and first hits on closed sets and on finitely many compact pieces, visibility, ray–plane
  intersection, direction caps of planar pieces, a pinhole camera, `four_lit_faces`, and Möller–Trumbore with a
  correctness theorem (`mt_hit_iff`).
- `RayTracing.RigidMotions`: mirrors and the law of reflection, billiard unfolding and Heron's shortest path,
  Rodrigues' rotation formula, unit quaternions onto SO(3) (`quatMat_surjective`).
- `RayTracing.PlanarGraphs`: straight-line plane drawings, winding numbers, Euler's bound, K₅ and K₃,₃
  (`not_isPlaneDrawing_K5`, `not_isPlaneDrawing_K33`).
- `RayTracing.SphereGeometry`: geodesic drawings on the sphere, the half-area separation invariant, Euler's bound,
  K₅ and K₃,₃ on the sphere, three convex corners, six pieces (`arrangement_six_pieces`).
- `RayTracing.Refraction`: the vector Snell law, total internal reflection, Fermat's principle, slabs, prisms,
  layered and step media, Snell rays, resonant rays (`not_rayEquationFromSnell`).
- `RayTracing.ConfocalQuadrics`: confocal quadrics, Chasles' theorem and the Jacobi–Darboux system
  (`Sol35017.jacobi_system`).
- `RayTracing.Discrepancy`: Schmidt's lower bound by Halász's method (`schmidt_anchored`).
- `RayTracing.Halton`: the radical inverse and Halton's theorem (`halton_discrepancy`).
- `RayTracing.Illumination`: covering by smaller homothets and Levi's planar theorem (`levi`, `levi_full`).
- `RayTracing.SolidAngle`: lunes, Girard's theorem, the Van Oosterom–Strackee formula, and sharp bounds for the
  vertex solid angles of a simplex in every dimension (`minSolidAngle_bounds`, `lower_order_attained`,
  `upper_order_attained`).
- `RayTracing.lean`, which imports all ten, and `examples/Quickstart.lean`.
- API documentation with doc-gen4 (`docbuild/`), published to GitHub Pages by `.github/workflows/docs.yml` on
  every release tag.
- Checks: `scripts/check_axioms.py` (the axioms of 17 headline theorems) and a CI workflow that builds everything,
  rejects `sorry`, compiles the example and runs the axiom check.
- Citation metadata: `CITATION.cff` and `.zenodo.json`.
