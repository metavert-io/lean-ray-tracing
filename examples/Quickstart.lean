/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import RayTracing

/-!
# Quick start

A few headline results, used the way a project of your own would use them. Check this file with
`lake env lean examples/Quickstart.lean` (after `lake build`); CI does the same.
-/

open MeasureTheory

/-- Möller–Trumbore's test is correct: if the four tests pass, the ray from `O` along `D` meets the
triangle `v0 v1 v2` (and conversely, by the other direction of `Rays.mt_hit_iff`). -/
example {O D v0 v1 v2 : Rays.E3} (h : Rays.mtDet D v0 v1 v2 ≠ 0)
    (hu : 0 ≤ Rays.mtU O D v0 v1 v2) (hv : 0 ≤ Rays.mtV O D v0 v1 v2)
    (huv : Rays.mtU O D v0 v1 v2 + Rays.mtV O D v0 v1 v2 ≤ 1) (ht : 0 ≤ Rays.mtT O D v0 v1 v2) :
    ∃ t : ℝ, 0 ≤ t ∧ O + t • D ∈ Rays.triangle v0 v1 v2 :=
  (Rays.mt_hit_iff h).2 ⟨hu, hv, huv, ht⟩

/-- Girard's theorem: the spherical triangle cut out by three half-spaces has area `2π` minus the
sum of the angles between their normals. -/
example {p q r : EuclideanSpace ℝ (Fin 3)} (h : SolidAngle.det3 p q r ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (Subtype.val ⁻¹' SolidAngle.sphTri p q r) =
      ENNReal.ofReal (2 * Real.pi - (InnerProductGeometry.angle q r +
        InnerProductGeometry.angle r p + InnerProductGeometry.angle p q)) :=
  SolidAngle.girard h

/-- The triangle with vertices `e₁, e₂, e₃` subtends a solid angle of `π / 2` from the origin. -/
example :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (Subtype.val ⁻¹' (SolidAngle.proj '' convexHull ℝ
          {EuclideanSpace.single (0 : Fin 3) (1 : ℝ), EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1})) =
      ENNReal.ofReal (Real.pi / 2) :=
  SolidAngle.octant_triangle

/-- Schmidt's theorem, in a weaker but simpler form: among any `N ≥ 1` points of the plane, some
anchored box `[0, x] × [0, y]` inside the unit square has counting error at least `1 / 1024`. -/
example {N : ℕ} (p : Fin N → ℝ × ℝ) (hN : 1 ≤ N) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      1 / 1024 ≤
        |((Finset.univ.filter (fun t => (p t).1 ≤ x ∧ (p t).2 ≤ y)).card : ℝ) - N * (x * y)| := by
  obtain ⟨x, y, hx0, hx1, hy0, hy1, h⟩ := Discrepancy.schmidt_anchored p hN
  refine ⟨x, y, hx0, hx1, hy0, hy1, le_trans ?_ h⟩
  have : (0 : ℝ) ≤ (Nat.log 2 N : ℝ) := Nat.cast_nonneg _
  linarith

/-- Levi's theorem, first half: every planar convex body is covered by four smaller homothetic
copies of itself. -/
example {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) : Illumination.CoveredBy K 4 :=
  (Illumination.levi_full hK hKc hKi).1

-- Browse a toolkit from here: `#check` prints a statement, `#print axioms` what it depends on.
#check @Halton.halton_discrepancy
#check @Refraction.not_rayEquationFromSnell
#check @SphereGeometry.not_isSphereDrawing_K5
