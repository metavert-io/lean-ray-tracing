# lean-ray-tracing

**Lean 4 libraries for ray tracing and the geometry around it.** Rays and first hits, a pinhole camera and the
Möller–Trumbore ray–triangle test; mirrors and rotations; graph drawings in the plane and on the sphere; refraction; confocal
quadrics; discrepancy and Halton points for sampling; illumination of convex bodies; and solid angles, with Girard's theorem and the
Van Oosterom–Strackee formula. Ten libraries, 18,800 lines, built on [Mathlib](https://github.com/leanprover-community/mathlib4).
Every proof is checked by the Lean kernel using only the standard axioms (`propext`, `Classical.choice`,
`Quot.sound`): no `sorry`, no new axioms, no `native_decide`.

[![build](https://github.com/metavert-io/lean-ray-tracing/actions/workflows/build.yml/badge.svg)](https://github.com/metavert-io/lean-ray-tracing/actions/workflows/build.yml)
[![API docs](https://img.shields.io/badge/API%20docs-doc--gen4-blue.svg)](https://metavert-io.github.io/lean-ray-tracing/)
[![Lean v4.33.1](https://img.shields.io/badge/Lean-v4.33.1-blue.svg)](lean-toolchain)
[![License: MIT](https://img.shields.io/badge/license-MIT-blue.svg)](LICENSE)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25028347.svg)](https://doi.org/10.5281/zenodo.25028347)

The libraries were written for [Following the Light](https://github.com/metavert-io/following-the-light), a set of
machine-checked answers to ray-tracing and 3D-geometry questions from MathOverflow, and are published here as a
library of their own so that other Lean projects can depend on them.

## Contents

- [The libraries](#the-libraries)
- [Using it from your project](#using-it-from-your-project)
- [A first example](#a-first-example)
- [API documentation](#api-documentation)
- [Building and checking](#building-and-checking)
- [How the libraries were used](#how-the-libraries-were-used)
- [Prior art and credit](#prior-art-and-credit)
- [Notes and limitations](#notes-and-limitations)
- [How this was made](#how-this-was-made)
- [Citation](#citation)
- [Licence](#licence)
- [Contributing](#contributing)

## The libraries

| Module | What it provides |
|---|---|
| [**Rays**](RayTracing/Rays.lean)<br>944 lines | Rays and hit parameters; first hits on closed sets and on finitely many compact pieces; visibility of the first hit (Mathlib's `IsVisible`); rays leaving a bounded component; ray–plane intersection; direction caps of planar pieces; a pinhole camera with Lipschitz transfer of null sets; Möller–Trumbore with a correctness theorem<br>**Headline results:** `exists_first_hit`, `isVisible_of_first_hit`, `ray_meets_of_isBounded`, `face_dirs`, `persp_lipschitzOn`, `four_lit_faces`, `mt_hit_iff` |
| [**RigidMotions**](RayTracing/RigidMotions.lean)<br>712 lines | Mirrors and the law of reflection in any inner product space; billiard unfolding and Heron's shortest path; Rodrigues' rotation formula; unit quaternions onto SO(3)<br>**Headline results:** `mirror_eq_reflection`, `unfold_reflect`, `heron_le`, `rodriguesMat_mem_SO3`, `quatMat_mem_SO3`, `quatMat_surjective` |
| [**PlanarGraphs**](RayTracing/PlanarGraphs.lean)<br>1,606 lines | Straight-line plane drawings; winding numbers by principal arguments (polygon separation without the Jordan curve theorem); faces next to edges; Euler's bound `E + 2 ≤ V + F`, `E ≤ 3V − 6`, `E ≤ 2V − 4` without triangles; K₅ and K₃,₃ have no straight-line plane drawing<br>**Headline results:** `windSum_mem_int`, `windSum_jump`, `euler_lower`, `card_edgeFinset_le`, `not_isPlaneDrawing_K5`, `not_isPlaneDrawing_K33` |
| [**SphereGeometry**](RayTracing/SphereGeometry.lean)<br>5,812 lines | Geodesic drawings on the unit sphere; a separation invariant from half-areas (`areaSum`, telescoping through quaternions); Euler's bound; K₅ and K₃,₃ have no geodesic drawing; three convex corners of a face in a cap; six pieces; labelled great-circle arrangements<br>**Headline results:** `areaSum_mem`, `areaSum_jump`, `not_isSphereDrawing_K5`, `three_convexCorners`, `six_pieces_general`, `arrangement_six_pieces` |
| [**Refraction**](RayTracing/Refraction.lean)<br>1,642 lines | Snell's law in vector form and the refracted direction; total internal reflection; Fermat's principle at a plane and for polylines; slabs, thin prisms, layered media and a discrete ray equation; step media and Snell rays; dyadic meshes and resonant rays<br>**Headline results:** `isRefraction_iff_tang`, `IsRefraction.sin`, `no_refraction_of_tir`, `fermat_of_snell`, `fermat_polyline`, `discrete_ray_eq`, `isSnellRay_ray`, `not_rayEquationFromSnell` |
| [**ConfocalQuadrics**](RayTracing/ConfocalQuadrics.lean)<br>1,483 lines | Confocal quadrics, Joachimsthal's discriminant, Chasles' theorem, Lagrange interpolation sums, Vandermonde and Cauchy systems, the Jacobi–Darboux system for lines tangent to confocal caustics, in both directions and every dimension<br>**Headline results:** `chasles`, `lagrange_sum`, `vandermonde_solve`, `cauchy_zero`, `parallel_accel`, `jacobi_system` |
| [**Discrepancy**](RayTracing/Discrepancy.lean)<br>1,126 lines | Schmidt's lower bound for the discrepancy of `N` points in the unit square, by Halász's Riesz product on a dyadic grid, with finite sums only; Haar block sums; a powerset estimate<br>**Headline results:** `gsum_D_f`, `comb_bound`, `exists_big_D`, `schmidt_anchored` |
| [**Halton**](RayTracing/Halton.lean)<br>954 lines | The radical inverse; `b`-adic boxes and residue classes; the Chinese remainder theorem in residue form; Halton's discrepancy theorem for Halton and Hammersley point sets<br>**Headline results:** `floor_radInv_eq_iff`, `card_elementary_box`, `box_error`, `halton_discrepancy` |
| [**Illumination**](RayTracing/Illumination.lean)<br>1,104 lines | Illumination by directions gives a cover by smaller homothets (any dimension); parallelepipeds need exactly `2ⁿ`; outer normal angles, normal arcs and gap angles in the plane; Levi's theorem<br>**Headline results:** `coveredBy_of_illuminates`, `parallelepiped_coveredBy`, `normal_arc`, `exists_normal_of_not_illuminates`, `levi`, `levi_full` |
| [**SolidAngle**](RayTracing/SolidAngle.lean)<br>3,417 lines | Solid angles with Mathlib's sphere measure: rotation invariance; lunes; Girard's theorem; the Van Oosterom–Strackee formula for the solid angle of a triangle; the minimum vertex solid angle of a `d`-simplex against `r/R`, both bounds and the sharpness of both exponents<br>**Headline results:** `toSphere_isometry_invariant`, `toSphere_lune`, `girard`, `van_oosterom_strackee`, `octant_triangle`, `minSolidAngle_bounds`, `lower_exponent_sharp`, `upper_exponent_sharp` |

Import a module as `RayTracing.<Module>` (for example `import RayTracing.Rays`), or all ten with `import RayTracing`.
Each module's results are in the namespace of the same name, except `RayTracing.ConfocalQuadrics` (`Sol35017`);
`RayTracing.SolidAngle` also has `SolidAngle.Simplex`. Line counts include each file's five-line header. Every file
starts with a module docstring that lists what it proves and how; the [API documentation](#api-documentation) shows
every declaration. Some highlights:

- **Rays.** A ray from a point outside a closed set that meets the set has a first hit, and the first hit is visible
  (no point of the set strictly between). `mt_hit_iff`: when the determinant is nonzero, Möller–Trumbore's four
  tests `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`, `t ≥ 0` hold exactly when the ray meets the triangle.
- **PlanarGraphs and SphereGeometry.** Separation without the Jordan curve theorem: winding numbers by principal
  arguments in the plane, and on the sphere a sum of half-areas `arg((1 + y·a + a·b + b·y) + i det[y, a, b])` made
  constant by a quaternion telescoping identity. On top of it: faces, darts, Euler's bound, K₅ and K₃,₃, three
  convex corners of a face in a cap, and the six-pieces theorem for labelled great-circle arrangements.
- **Refraction.** Snell's law in vector form in any real inner product space, Fermat's principle without calculus,
  and a counterexample: Snell rays on finer and finer step media need not converge to solutions of the ray
  equation.
- **ConfocalQuadrics.** Chasles' theorem `A(z) J(z) = |v|² ∏(α_k − z)` and the Jacobi–Darboux system: the lines
  tangent to `d − 1` confocal caustics (tangency at infinity included) are exactly the curves that solve Jacobi's
  equations, in every dimension, with no ODE theory.
- **Discrepancy and Halton.** Among any `N` points of the plane some anchored box in the unit square has counting
  error at least `(log₂ N + 3)/3072` (Schmidt), and Halton point sets have error `O((log N)^s / N)` in every box
  (Halton). Together they give the order `log N / N` of the best rectangle discrepancy of `N` points in the square.
- **Illumination.** A convex body illuminated by `m` directions is covered by `m` smaller homothetic copies of
  itself, and Levi's theorem: a planar convex body that is not a parallelogram is covered by three.
- **SolidAngle.** Lunes measure `2(π − angle)`; Girard's theorem; `Ω = 2 arg(D + i |det(a, b, c)|)` for the solid
  angle of a triangle; and for every `d`-simplex `c_d ρ^(d−1) ≤ σ_min ≤ d² 2^(d−1) √ρ` with `ρ = r/R`, where
  neither exponent can be improved.

## Using it from your project

Add the library to your Lake project. In `lakefile.toml`:

```toml
[[require]]
name = "lean_ray_tracing"
git = "https://github.com/metavert-io/lean-ray-tracing"
rev = "v1.0.0"
```

or, in `lakefile.lean`:

```lean
require lean_ray_tracing from git
  "https://github.com/metavert-io/lean-ray-tracing" @ "v1.0.0"
```

Then fetch it and Mathlib's prebuilt files, and build:

```bash
lake update lean_ray_tracing
lake exe cache get
lake build
```

Import everything, or only the libraries you need:

```lean
import RayTracing               -- all ten libraries
import RayTracing.Rays          -- one library: rays, first hits, Möller–Trumbore
import RayTracing.SolidAngle    -- one library: lunes, Girard, Van Oosterom–Strackee, simplices
```

The modules are `RayTracing.Rays`, `RayTracing.RigidMotions`, `RayTracing.PlanarGraphs`,
`RayTracing.SphereGeometry`, `RayTracing.Refraction`, `RayTracing.ConfocalQuadrics`, `RayTracing.Discrepancy`,
`RayTracing.Halton`, `RayTracing.Illumination` and `RayTracing.SolidAngle`. Each imports only Mathlib, so importing
one does not pull in the others.

**Versions.** Release 1.0.0 is built and checked with Lean `v4.33.1` and Mathlib `v4.33.1` (commit
[`0df444a360eaa60ab8c11dca51a86af692955474`](https://github.com/leanprover-community/mathlib4/commit/0df444a360eaa60ab8c11dca51a86af692955474)),
locked with all of Mathlib's dependencies in [lake-manifest.json](lake-manifest.json). Your project should use the
same: `leanprover/lean4:v4.33.1` in its `lean-toolchain`, and `rev = "v4.33.1"` if it requires Mathlib itself. A
workspace has one copy of each package and your own requirement takes precedence, so with another Mathlib these
files may need small fixes. Each file can also be copied into a project on its own (keep its header, which carries
the licence and the citation).

## A first example

[examples/Quickstart.lean](examples/Quickstart.lean) uses a few headline theorems the way your own project would; CI
compiles it. Two of its examples:

```lean
import RayTracing

/-- Möller–Trumbore's test is correct: if the four tests pass, the ray meets the triangle. -/
example {O D v0 v1 v2 : Rays.E3} (h : Rays.mtDet D v0 v1 v2 ≠ 0)
    (hu : 0 ≤ Rays.mtU O D v0 v1 v2) (hv : 0 ≤ Rays.mtV O D v0 v1 v2)
    (huv : Rays.mtU O D v0 v1 v2 + Rays.mtV O D v0 v1 v2 ≤ 1) (ht : 0 ≤ Rays.mtT O D v0 v1 v2) :
    ∃ t : ℝ, 0 ≤ t ∧ O + t • D ∈ Rays.triangle v0 v1 v2 :=
  (Rays.mt_hit_iff h).2 ⟨hu, hv, huv, ht⟩

/-- Levi's theorem, first half: a planar convex body is covered by four smaller homothetic copies. -/
example {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) : Illumination.CoveredBy K 4 :=
  (Illumination.levi_full hK hKc hKi).1
```

To try it, run `lake env lean examples/Quickstart.lean` in a clone of this repository after `lake build`.

## API documentation

**<https://metavert-io.github.io/lean-ray-tracing/>**. The documentation is generated by
[doc-gen4](https://github.com/leanprover/doc-gen4) and has a page for each module, with every definition and
theorem, its docstring, its statement and a link to its source. Search by name with the box at the top, or start
from the module [`RayTracing`](https://metavert-io.github.io/lean-ray-tracing/RayTracing.html). Names from Mathlib
and Lean link to the [Mathlib documentation](https://leanprover-community.github.io/mathlib4_docs/), which follows
the latest Mathlib rather than the v4.33.1 that the libraries are pinned to: a name that Mathlib has renamed since
may not be found there.

The site is published from `main`, and republished after each release by running the
[docs workflow](.github/workflows/docs.yml) on `main` (Actions > docs > Run workflow, or
`gh workflow run docs.yml --ref main`). To build it yourself, use the nested Lake project in
[docbuild/](docbuild/lakefile.toml), as doc-gen4 recommends:

```bash
lake exe cache get                                                  # in the repository root, once
cd docbuild
bash apply-doc-gen4-patch.sh                                        # once: backports a doc-gen4 fix, see below
lake build RayTracing:docs                                          # writes the whole site to .lake/build/doc
python3 ../scripts/prune_docs.py .lake/build/doc .lake/build/site   # the site as published, in .lake/build/site
python3 -m http.server -d .lake/build/site
```

doc-gen4 documents everything the library imports, so besides Lean's core libraries this analyzes about 8,700
modules of Mathlib and its dependencies: expect about two hours on four CPU threads, and a site of 1.3 GB, more than
GitHub Pages hosts. [scripts/prune_docs.py](scripts/prune_docs.py) copies this library's pages (about 4 MB) to
`.lake/build/site` and links the rest to the Mathlib documentation; it leaves doc-gen4's site as it is, so it can
run again after the next build. Lake runs one analysis per CPU thread;
`LEAN_NUM_THREADS=2 lake build RayTracing:docs` limits it to two. The patch makes that limit hold: doc-gen4 v4.33.1
makes Lake start far more analyses at once than there are threads, which exhausts the memory of a GitHub runner
([doc-gen4#434](https://github.com/leanprover/doc-gen4/issues/434), fixed upstream from v4.37.0). In a clone without
a git remote named `origin`, set `DOCGEN_SRC=file`.

## Building and checking

You need [elan](https://github.com/leanprover/elan) (it installs the pinned Lean by itself), git, about 10 GB of free
disk for Mathlib, and Python 3 for the axiom check.

```bash
git clone https://github.com/metavert-io/lean-ray-tracing
cd lean-ray-tracing
lake exe cache get                      # prebuilt Mathlib for the pinned commit
lake build 2>&1 | tee build.log         # the ten libraries and RayTracing.lean
grep -E "declaration uses .sorry." build.log || echo "ok: no sorry"
lake env lean examples/Quickstart.lean  # the example
python3 scripts/check_axioms.py         # axioms of the headline theorems
```

`lake build +RayTracing.Rays` builds one module. With Mathlib's cache, the ten modules build in about five minutes
one after another (15–55 seconds each, SolidAngle the slowest; each Lean process takes up to about 6.5 GB of
memory, most of it Mathlib's files mapped into memory). [`scripts/check_axioms.py`](scripts/check_axioms.py) imports each module and runs
`#print axioms` on 17 headline theorems; each must report a subset of `[propext, Classical.choice, Quot.sound]`:

```
ok   RayTracing.SolidAngle        SolidAngle.girard                          [propext, Classical.choice, Quot.sound]
```

[The build workflow](.github/workflows/build.yml) runs the same steps on every push and pull request.

## How the libraries were used

The libraries were built, as they were needed, for the proofs in
[Following the Light](https://github.com/metavert-io/following-the-light), which answers questions from MathOverflow
with Lean proofs merged into [Left to Solve](https://lefttosolve.com) on 1 December 2026. A merged proof had to be a
single file, so each proof contains copies of the parts it needs rather than importing a library; the libraries are
the reusable versions.

| Problem | Question | Libraries |
|---|---|---|
| [mo-171439](https://github.com/metavert-io/following-the-light/blob/main/docs/mo-171439.md) ([MathOverflow](https://mathoverflow.net/questions/171439)) | Does a light inside a polyhedron always see part of four faces, and of six edges? (Yes to both.) | Rays (four faces; copied into the proof), SphereGeometry (six edges; copied into the proof); PlanarGraphs (the planar prototype of the drawing theory) and RigidMotions were built alongside |
| [mo-89807](https://github.com/metavert-io/following-the-light/blob/main/docs/mo-89807.md) ([MathOverflow](https://mathoverflow.net/questions/89807)) | How do the minimum solid angle and the aspect ratio `r/R` of a `d`-simplex control each other? | SolidAngle, part B: the two bounds of the proof as a library, and their sharpness |
| [mo-500956](https://github.com/metavert-io/following-the-light/blob/main/docs/mo-500956.md) ([MathOverflow](https://mathoverflow.net/questions/500956)) | Does Snell's law on finer and finer step media give the ray equation in the limit? (No.) | Refraction, built alongside; it generalises the counterexample to every index constant on dyadic cubes |
| [mo-35017](https://github.com/metavert-io/following-the-light/blob/main/docs/mo-35017.md) ([MathOverflow](https://mathoverflow.net/questions/35017)) | Why do Jacobi's equations describe the lines tangent to confocal caustics? | ConfocalQuadrics, the same development as a library |
| [mo-332167](https://github.com/metavert-io/following-the-light/blob/main/docs/mo-332167.md) ([MathOverflow](https://mathoverflow.net/questions/332167)) | How fast does the best rectangle discrepancy `a(N)` of `N` points in the unit square go to zero? (`a(N) ≍ log N / N`.) | Discrepancy (the lower bound), Halton (the upper bound; copied into the proof) |
| [Illumination conjecture, first step](https://github.com/metavert-io/following-the-light/blob/main/docs/wpc-illumination-conjecture.md) | Levi's planar theorem, the case `n = 2` of the Levi–Hadwiger covering conjecture | Illumination |

The write-ups linked in the first column explain each proof and the role of each library.

## Prior art and credit

The libraries formalize known mathematics, with the exceptions noted. "First that we found" means that we searched
the literature and other Lean libraries (Mathlib and, in December 2026, TauCeti, LeanPool and
google-deepmind/formal-papers) without finding one.

- **Rays.** Visibility is Mathlib's `IsVisible`. The ray–triangle test is Möller and Trumbore's (1997).
  `four_lit_faces` is the positive-area form of question Q1 of MathOverflow 171439, which Tóth, Urrutia and
  Viglietta sketch in Section 6 of "Minimizing visible edges in polyhedra" (Graphs and Combinatorics 39 (2023),
  article 111; [arXiv:2208.09702](https://arxiv.org/abs/2208.09702)).
- **SphereGeometry.** The six-pieces theorem is the spherical core of Tóth, Urrutia and Viglietta's theorem that a
  point inside a polyhedron sees positive lengths of six edges (their Theorem 2), reached by a different route:
  corner counting on a spherical drawing instead of their contact graph and K₅. Following the Light's proof of
  mo-171439, which contains this library, is the first machine-checked proof of these results that we found.
- **PlanarGraphs and RigidMotions.** Classical results (Euler's bound, the non-planarity of K₅ and K₃,₃, the law
  of reflection, Heron's shortest path, Rodrigues' formula, unit quaternions and rotations); no novelty is claimed.
- **Refraction.** Snell's law and Fermat's principle are classical. MathOverflow 500956 had no answers; in its
  comments Pinelis and others suggest Fermat's principle instead. The mechanism of the counterexample (normal
  incidence transfers no transverse momentum) is elementary and may be folklore in numerical ray tracing, but we
  found no written source for it or for the negative answer.
- **ConfocalQuadrics.** Classical: Jacobi's elliptic coordinates, Chasles' theorem on lines tangent to confocal
  quadrics, Darboux; modern accounts in J. Moser, "Geometry of quadrics and spectral theory" (1980), and V. Dragović
  and M. Radnović, "Geometry of integrable billiards and pencils of quadrics" (J. Math. Pures Appl. 85 (2006);
  [arXiv:math-ph/0512049](https://arxiv.org/abs/math-ph/0512049)) and *Poncelet Porisms and Beyond* (2011). The
  ODE-free converse through a Cauchy matrix is our own route, probably not new. It is the first machine-checked
  proof of the Jacobi–Darboux characterization that we found; google-deepmind/formal-papers formalizes confocal
  families of complex quadrics and Ivory's theorem.
- **Discrepancy.** The lower bound is W. M. Schmidt's ("Irregularities of distribution VII", Acta Arith. 21
  (1972)); the proof is G. Halász's (1981), made finite on a dyadic grid. It is the first machine-checked proof of
  a Roth–Schmidt–Halász type discrepancy bound that we found.
- **Halton.** J. H. Halton's theorem (1960), with the van der Corput and Hammersley constructions.
  google-deepmind/formal-papers proves star-discrepancy bounds for `(t, m, s)`-nets, a related family of point
  sets.
- **Illumination.** F. W. Levi, "Überdeckung eines Eibereiches durch Parallelverschiebung seines offenen Kerns",
  Arch. Math. 6 (1955) 369–370. The general covering problem is due to Hadwiger (1957), Gohberg and Markus (1960)
  and Boltyanski (1960); survey: K. Bezdek and M. A. Khan, [arXiv:1602.06040](https://arxiv.org/abs/1602.06040).
  We found no earlier formalization of Levi's theorem. The bodies of the definitions `CoveredBy` and
  `IsParallelepiped` are the same text as in a Left to Solve statement written by another contributor
  (see [NOTICE](NOTICE)).
- **SolidAngle.** The lune computation is Archimedes'. Girard's theorem is classical; HOL Light's Multivariate
  library proves it in volume form (`VOLUME_SOLID_TRIANGLE`). We found no other Lean proof that the sphere measure
  of a spherical triangle is its angle excess; google-deepmind/formal-papers expresses the spherical excess as the
  integral of an area 1-form along a geodesic arc. The solid angle formula is A. van Oosterom and J. Strackee's
  (IEEE Trans. Biomed. Eng. 30, 1983), and no novelty is claimed for it; formal-papers also has half-angle formulas
  for the solid angles of a tetrahedron. The simplex bounds are Liu and Joe's for `d = 3` (BIT 34, 1994); M. W.
  Licht ([arXiv:2610.05883](https://arxiv.org/abs/2610.05883)) compares the minimum solid angle with the fullness
  `V/δ^d` in every dimension. We found no other formalization of these bounds.

More detail on each result, with the questions' own credits, is in the write-ups of
[Following the Light](https://github.com/metavert-io/following-the-light#overview).

## Notes and limitations

- **Pinned versions.** The libraries track no Mathlib release other than `v4.33.1`. Ports to newer versions are
  welcome (see [Contributing](#contributing)).
- **Self-contained files.** Each file imports only Mathlib, so a few small helpers exist in more than one file,
  each in its own namespace (for example `Rays.E3` and `Refraction.E3`, both `EuclideanSpace ℝ (Fin 3)`). All ten
  can be imported together.
- **Names.** Declarations follow Mathlib's naming style only roughly. Helper namespaces named `CodexW<digits>`
  hold lemmas that worker agents added while the proofs were written (see [How this was made](#how-this-was-made)).
  ConfocalQuadrics keeps the namespace `Sol35017` for its proofs and `OMA.S_mo_35017` for the definitions it shares
  with the formal statement of MathOverflow 35017; do not import it together with that statement's own module.
- **Docstrings.** Some module docstrings name files and problem ids of Following the Light (for example
  `proofs/mo_332167.lean` or mo-171439); those files are in that repository.
- **What Lean checks.** The kernel checks that every theorem proves its statement. Whether a definition captures
  the intended notion (a "plane drawing", a "Snell ray") is a modelling choice, explained in the docstrings.
- **Not in Mathlib.** None of this has been reviewed for Mathlib. Pieces could be proposed upstream, which would
  need Mathlib's style and review.

## How this was made

The libraries were written by an AI agent pipeline (Claude Code, with OpenAI's Codex and Google's Gemini as
reviewers) under the direction of Jon Radoff, while proving the problems of Following the Light, in November and
December 2026. Codex workers filled proof gaps, which is where the `CodexW…` namespaces come from. The
Lean kernel is the judge: every theorem here compiles against Mathlib with only the standard axioms, which CI checks
again on every change.

## Citation

If you use these libraries, please cite them (the same data is in [CITATION.cff](CITATION.cff)):

```bibtex
@software{radoff_lean_ray_tracing_2026,
  author    = {Radoff, Jon},
  title     = {lean-ray-tracing: Lean 4 libraries for ray tracing and geometry},
  year      = {2026},
  month     = dec,
  version   = {1.0.0},
  publisher = {Zenodo},
  doi       = {10.5281/zenodo.25028347},
  url       = {https://github.com/metavert-io/lean-ray-tracing}
}
```

The libraries were first published in Jon Radoff, *Following the Light* (2026),
[doi:10.5281/zenodo.24730791](https://doi.org/10.5281/zenodo.24730791), which you can cite for the proofs that use
them.

## Licence

MIT License, © 2026 Metavert LLC ([LICENSE](LICENSE)): the Lean files, the scripts, the workflows and the
documentation. The bodies of two definitions in `RayTracing/Illumination.lean` are the same text as in a Left to
Solve statement under the Apache License 2.0; see [NOTICE](NOTICE) and [LICENSES/Apache-2.0.txt](LICENSES/Apache-2.0.txt).

## Contributing

Issues and pull requests are welcome: bug reports, clearer statements or docstrings, new results about rays, light
and sampling, ports to newer Lean and Mathlib, and pointers to earlier work we missed. See
[CONTRIBUTING.md](CONTRIBUTING.md) for how to build, test and what a change should keep, and
[CHANGELOG.md](CHANGELOG.md) for the history.
