/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import RayTracing.Rays
import RayTracing.RigidMotions
import RayTracing.PlanarGraphs
import RayTracing.SphereGeometry
import RayTracing.Refraction
import RayTracing.ConfocalQuadrics
import RayTracing.Discrepancy
import RayTracing.Halton
import RayTracing.Illumination
import RayTracing.SolidAngle

/-!
# lean-ray-tracing

Lean 4 libraries for ray tracing and the geometry around it. Importing `RayTracing` imports all ten
modules; each one imports only `Mathlib` and can also be imported (or copied) on its own.

* `RayTracing.Rays` (namespace `Rays`): rays and first hits on closed sets, visibility, ray–plane
  intersection, direction caps of planar pieces, a pinhole camera, a light inside a surface lights
  four faces (`Rays.four_lit_faces`), and the Möller–Trumbore ray–triangle test with a correctness
  theorem (`Rays.mt_hit_iff`).
* `RayTracing.RigidMotions` (namespace `RigidMotions`): mirrors and the law of reflection,
  billiard unfolding and Heron's shortest path, Rodrigues' rotation formula, and unit quaternions
  onto `SO(3)` (`RigidMotions.quatMat_surjective`).
* `RayTracing.PlanarGraphs` (namespace `PlanarGraphs`): straight-line plane drawings, winding
  numbers without the Jordan curve theorem, Euler's bound, and `K₅` and `K₃,₃` have no
  straight-line plane drawing.
* `RayTracing.SphereGeometry` (namespace `SphereGeometry`): geodesic drawings on the sphere, a
  separation invariant from half-areas, Euler's bound, `K₅` and `K₃,₃` have no geodesic drawing,
  and the six-pieces theorem for labelled great-circle arrangements.
* `RayTracing.Refraction` (namespace `Refraction`): Snell's law in vector form, total internal
  reflection, Fermat's principle, slabs, thin prisms, layered media, step media and Snell rays, and
  Snell rays that do not converge to rays (`Refraction.not_rayEquationFromSnell`).
* `RayTracing.ConfocalQuadrics` (namespaces `Sol35017` and `OMA.S_mo_35017`): confocal quadrics,
  Joachimsthal's discriminant, Chasles' theorem, and the Jacobi–Darboux system for lines tangent to
  confocal caustics (`Sol35017.jacobi_system`).
* `RayTracing.Discrepancy` (namespace `Discrepancy`): Schmidt's lower bound for the discrepancy of
  `N` points in the unit square, by Halász's method with finite sums
  (`Discrepancy.schmidt_anchored`).
* `RayTracing.Halton` (namespace `Halton`): the radical inverse, `b`-adic boxes and Halton's
  discrepancy theorem (`Halton.halton_discrepancy`).
* `RayTracing.Illumination` (namespace `Illumination`): illumination by directions and covering by
  smaller homothets, parallelepipeds, and Levi's planar theorem (`Illumination.levi_full`).
* `RayTracing.SolidAngle` (namespaces `SolidAngle` and `SolidAngle.Simplex`): lunes, Girard's
  theorem (`SolidAngle.girard`), the Van Oosterom–Strackee formula for the solid angle of a triangle
  (`SolidAngle.van_oosterom_strackee`), and sharp bounds for the vertex solid angles of a simplex in
  every dimension (`SolidAngle.Simplex.minSolidAngle_bounds`).

Helper namespaces named `CodexW<digits>` hold lemmas that worker agents added while the proofs were
written. Module docstrings sometimes name files of Following the Light
(https://github.com/metavert-io/following-the-light), where these libraries were first published.
-/
