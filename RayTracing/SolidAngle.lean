/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib

/-!
# Solid angles of triangles and of simplex vertices (SolidAngle)

Solid angles are measured with Mathlib's surface measure on the unit sphere, `volume.toSphere` (total mass `4π` on
the unit sphere of `ℝ³`).

Part A (namespace `SolidAngle`): the solid angle of a triangle in `ℝ³`.
* `toSphere_eq_cone`: the measure of a measurable subset `X` of the sphere is `3 vol((0, 1) · X)`;
  `toSphere_isometry_invariant`: linear isometries of `ℝ^d` preserve the sphere measure.
* Lunes: the standard lune `0 ≤ φ ≤ θ` has measure `2θ` (`toSphere_stdLune`, Archimedes' computation in polar
  coordinates); every lune `{x : ⟪x, m⟫ ≥ 0, ⟪x, m'⟫ ≥ 0}` is a rotated standard lune (`exists_isometry_lune`), so
  its measure is `2(π − ∠(m, m'))` (`toSphere_lune`); great circles are null (`toSphere_plane_null`).
* **Girard's theorem** (`girard`): if `det(p, q, r) ≠ 0`, the spherical triangle `sphTri p q r` cut out by
  `⟪x, p⟫ ≥ 0`, `⟪x, q⟫ ≥ 0`, `⟪x, r⟫ ≥ 0` has area `2π − (∠(q, r) + ∠(r, p) + ∠(p, q))`, i.e. `α + β + γ − π` for
  its interior angles `α = π − ∠(q, r)`, …; proved by counting lunes.
* **The Van Oosterom–Strackee formula** (`van_oosterom_strackee`): for linearly independent `a, b, c`, the radial
  image of the triangle `conv {a, b, c}` under `proj x = x / |x|` has measure `2 arg(D + i |det(a, b, c)|)` with
  `D = |a||b||c| + ⟪a, b⟫|c| + ⟪a, c⟫|b| + ⟪b, c⟫|a|` (`vosD`). Route: the image is the spherical triangle of the
  face normals (`proj_hull_eq`, `det3_normals`); Girard's theorem; a polynomial identity in the Gram entries turns
  the angle sum into the argument (`vos_poly_re`, `vos_poly_im`, `vos_angles`). Also the half-angle form
  `Ω = 2 arctan(|det| / D)` when `D > 0` (`van_oosterom_strackee_arctan`), and the triangle `e₁ e₂ e₃`, which
  subtends `π / 2` (`octant_triangle`).

Part B (namespace `SolidAngle.Simplex`): solid angles at the vertices of a `d`-simplex, in every dimension `d ≥ 2`.
`solidAngle v i` is the measure of the directions from the vertex `v i` into the simplex, `minSolidAngle v` its
minimum over the vertices, `inradius v` the largest radius of a ball inside the simplex, `R` Mathlib's
`Affine.Simplex.circumradius`, and `ρ = r / R`.
* Lower bound: a ball of radius `s` inside the simplex gives every vertex a solid angle of at least
  `(1/8) (s/(8R))^(d−1) |S^(d−1)|` (`solidAngle_ge_of_ball`, `solidAngle_ge`), through a spherical-cap lower bound
  with the sharp exponent (`toSphere_cap_ge`).
* Upper bound `σ_min ≤ d² 2^(d−1) √ρ` (`minSolidAngle_le`): at the vertex farthest from the incenter, whose
  distance `L` satisfies `L² ≥ R r` (`exists_far_vertex`), one facet normal confines the whole vertex cone to a thin
  slab (`cone_slab`), and a band of width `w` on the sphere has measure at most `d 2^(d−1) w` (`toSphere_slab_le`).
  Both bounds together: `minSolidAngle_bounds`.
* Sharpness: neither exponent can be improved (`lower_exponent_sharp`, `upper_exponent_sharp`), and both orders are
  attained along simplices with `ρ → 0` (`lower_order_attained`, `upper_order_attained`): tall and flat corner
  pyramids (`cpyr`), with a spherical-cap upper bound (`toSphere_cap_le`).

`import Mathlib` only; no `sorry`. `proofs/mo_89807.lean` proves the two bounds of Part B for the definitions of
its merged statement. Helper lemmas written by worker agents live in namespaces `CodexW<digits>`.
-/

namespace SolidAngle

open MeasureTheory Set
open scoped Pointwise

/-- The projection `π(x) = x / |x|` onto the unit sphere. -/
noncomputable def proj (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := ‖x‖⁻¹ • x

/-- The first two coordinates of a point of `ℝ³`, as a point of `ℝ²`. -/
noncomputable def e12 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

theorem e12_apply (w : EuclideanSpace ℝ (Fin 3)) :
    e12 w = !₂[w 0, w 1] := by
  ext i
  fin_cases i <;> simp [e12, PiLp.single_apply]

/-- S3: the sphere measure of a measurable subset of the sphere is `3 ·` the volume of its cone. -/
theorem toSphere_eq_cone {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : MeasurableSet X)
    (hXs : X ⊆ Metric.sphere 0 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Subtype.val ⁻¹' X) =
      3 * volume (Ioo (0 : ℝ) 1 • X) := by
  rw [Measure.toSphere_apply' volume (measurable_subtype_coe hX)]
  simp only [Subtype.image_preimage_coe, inter_eq_right.mpr hXs,
    finrank_euclideanSpace_fin]
  norm_num

namespace CodexW82357

noncomputable def split : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

theorem split_apply (w : EuclideanSpace ℝ (Fin 3)) :
    split w = (w 2, e12 w) := by
  apply Prod.ext
  · rfl
  · rw [e12_apply]
    ext i
    fin_cases i <;> rfl

theorem split_volume : MeasurePreserving split := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 2))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
        (PiLp.volume_preserving_ofLp (Fin 3)))

end CodexW82357


/-! ### The solid angle of a triangle: lunes, Girard's theorem and the Van Oosterom–Strackee formula

For linearly independent `a, b, c`, the triangle `conv {a, b, c}` subtends the solid angle
`Ω = 2 arg (D + i |det(a, b, c)|)` with `D = |a||b||c| + ⟨a,b⟩|c| + ⟨a,c⟩|b| + ⟨b,c⟩|a|`
(`van_oosterom_strackee`), i.e. `tan(Ω/2) = |det| / D` when `D > 0`. Route: the spherical image is the sign region of
the three face normals (`proj_hull_eq`); lunes have measure `2(π − angle)` (`toSphere_lune`, via Archimedes' chart
of the standard lune, `toSphere_stdLune`); counting lunes gives Girard's theorem `Ω = 2π − Σ angles between the
face normals` (`girard`); a polynomial identity in the Gram variables turns the angle sum into the argument
(`vos_angles`). -/

/-- A linear isometry of `ℝ^d`, acting on the unit sphere. -/
noncomputable def sphereMap {d : ℕ} (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
  ⟨Q x, by simpa only [mem_sphere_zero_iff_norm, Q.norm_map] using x.2⟩

/-- **Rotation invariance**: the surface measure is invariant under linear isometries. -/
theorem toSphere_isometry_invariant {d : ℕ}
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)) :
    MeasurePreserving (sphereMap Q) ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere)
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere) := by
  have hm : Measurable (sphereMap Q) := by
    exact (Continuous.subtype_mk (Q.continuous.comp continuous_subtype_val) _).measurable
  refine ⟨hm, ?_⟩
  apply Measure.ext
  intro A hA
  rw [Measure.map_apply hm hA, Measure.toSphere_apply' _ (hm hA),
    Measure.toSphere_apply' _ hA]
  have hcone :
      Ioo (0 : ℝ) 1 • ((↑) '' (sphereMap Q ⁻¹' A)) =
        Q ⁻¹' (Ioo (0 : ℝ) 1 • ((↑) '' A)) := by
    ext z
    constructor
    · intro hz
      rcases Set.mem_smul.mp hz with ⟨r, hr, x, hx, rfl⟩
      rcases hx with ⟨x, hx, rfl⟩
      change Q (r • (x : EuclideanSpace ℝ (Fin d))) ∈
        Ioo (0 : ℝ) 1 • ((↑) '' A)
      rw [Q.map_smul]
      exact Set.mem_smul.mpr ⟨r, hr, Q x, ⟨sphereMap Q x, hx, rfl⟩, rfl⟩
    · intro hz
      rcases Set.mem_smul.mp hz with ⟨r, hr, x, hx, he⟩
      rcases hx with ⟨x, hx, rfl⟩
      refine Set.mem_smul.mpr ⟨r, hr, Q.symm x, ?_, ?_⟩
      · refine ⟨sphereMap Q.symm x, ?_, rfl⟩
        change sphereMap Q (sphereMap Q.symm x) ∈ A
        have heq : sphereMap Q (sphereMap Q.symm x) = x := by
          apply Subtype.ext
          exact Q.apply_symm_apply x
        rwa [heq]
      · apply Q.injective
        simpa only [Q.map_smul, Q.apply_symm_apply] using he
  rw [hcone, Q.measurePreserving.measure_preimage_emb Q.toHomeomorph.measurableEmbedding]

/-- The cross product of `ℝ³`. -/
noncomputable def cross3 (x y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The determinant `det(a, b, c) = ⟪a, b × c⟫`. -/
noncomputable def det3 (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ := inner ℝ a (cross3 b c)

/-- The closed lune of the unit sphere between `⟪x, m⟫ ≥ 0` and `⟪x, m'⟫ ≥ 0`. -/
def lune (m m' : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ 0 ≤ inner ℝ x m ∧ 0 ≤ inner ℝ x m'}

/-- The standard lune `0 ≤ φ ≤ θ` around the `z`-axis. -/
def stdLune (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ 0 ≤ x 1 ∧ 0 ≤ Real.sin θ * x 0 - Real.cos θ * x 1}

/-- The closed spherical triangle cut out by three half-spaces. -/
def sphTri (p q r : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ 0 ≤ inner ℝ x p ∧ 0 ≤ inner ℝ x q ∧ 0 ≤ inner ℝ x r}

/-- The Van Oosterom–Strackee denominator. -/
noncomputable def vosD (a b c : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖a‖ * ‖b‖ * ‖c‖ + inner ℝ a b * ‖c‖ + inner ℝ a c * ‖b‖ + inner ℝ b c * ‖a‖

namespace CodexW48023

noncomputable def radial (t r : ℝ) : ENNReal :=
  {r : ℝ | r ^ 2 < t}.indicator (fun r => ENNReal.ofReal r) r

theorem radial_meas (t : ℝ) : Measurable (radial t) := by
  exact ENNReal.measurable_ofReal.indicator
    (measurableSet_lt (measurable_id.pow_const 2) measurable_const)

theorem polar_measure (S : Set (ℝ × ℝ)) (hS : MeasurableSet S)
    (A : Set ℝ) (hA : MeasurableSet A) (t : ℝ)
    (he : ∀ p ∈ polarCoord.target,
      polarCoord.symm p ∈ S ↔ p.1 ^ 2 < t ∧ p.2 ∈ A) :
    volume S = (∫⁻ r in Ioi (0 : ℝ), radial t r) *
      volume (Ioo (-Real.pi) Real.pi ∩ A) := by
  classical
  rw [← lintegral_indicator_one hS, ← lintegral_comp_polarCoord_symm]
  calc
    _ = ∫⁻ p in polarCoord.target,
        radial t p.1 * A.indicator (1 : ℝ → ENNReal) p.2 := by
      apply setLIntegral_congr_fun polarCoord.open_target.measurableSet
      intro p hp
      have hh := he p hp
      change (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ S ↔ _ at hh
      by_cases hr : p.1 ^ 2 < t <;> by_cases ha : p.2 ∈ A <;>
        simp [radial, Set.indicator, hh, hr, ha]
    _ = _ := by
      rw [polarCoord_target, MeasureTheory.Measure.volume_eq_prod, ← Measure.prod_restrict,
        lintegral_prod_mul (f := radial t) (g := A.indicator 1)
          (radial_meas t).aemeasurable (measurable_one.indicator hA).aemeasurable,
        lintegral_indicator_one hA, Measure.restrict_apply hA]
      rw [inter_comm]

theorem trig_wedge {θ φ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi)
    (hφ : φ ∈ Ioo (-Real.pi) Real.pi) :
    (0 ≤ Real.sin φ ∧ 0 ≤ Real.sin (θ - φ)) ↔ φ ∈ Icc 0 θ := by
  constructor
  · rintro ⟨hs, ht⟩
    have hp : 0 ≤ φ := by
      by_contra h
      exact (not_lt_of_ge hs) (Real.sin_neg_of_neg_of_neg_pi_lt (lt_of_not_ge h) hφ.1)
    refine ⟨hp, ?_⟩
    by_contra h
    have hh : θ - φ < 0 := by linarith
    have hh' : -Real.pi < θ - φ := by linarith [hφ.2]
    exact (not_lt_of_ge ht) (Real.sin_neg_of_neg_of_neg_pi_lt hh hh')
  · rintro ⟨hp, ht⟩
    exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi hp hφ.2.le,
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)⟩

def disk (t : ℝ) : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 < t}

def sector (t θ : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < t ∧ 0 ≤ p.2 ∧
    0 ≤ Real.sin θ * p.1 - Real.cos θ * p.2}

theorem disk_meas (t : ℝ) : MeasurableSet (disk t) := by
  exact measurableSet_lt (by fun_prop) measurable_const

theorem sector_meas (t θ : ℝ) : MeasurableSet (sector t θ) := by
  exact (disk_meas t).inter ((measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_le measurable_const
      (show Measurable (fun p : ℝ × ℝ => Real.sin θ * p.1 - Real.cos θ * p.2) from by fun_prop)))

theorem disk_volume (t : ℝ) : volume (disk t) =
    (∫⁻ r in Ioi (0 : ℝ), radial t r) * ENNReal.ofReal (2 * Real.pi) := by
  have he (p : ℝ × ℝ) :
      (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 = p.1 ^ 2 := by
    simp only [polarCoord_symm_apply]
    nlinarith [Real.cos_sq_add_sin_sq p.2]
  convert polar_measure (disk t) (disk_meas t) univ MeasurableSet.univ t
    (fun p _ => by
      change (polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2 < t ↔ _
      rw [he p]
      simp) using 1
  simp [Real.volume_Ioo, sub_neg_eq_add, two_mul]

theorem sector_volume {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) (t : ℝ) :
    volume (sector t θ) =
      (∫⁻ r in Ioi (0 : ℝ), radial t r) * ENNReal.ofReal θ := by
  have he (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
      polarCoord.symm p ∈ sector t θ ↔ p.1 ^ 2 < t ∧ p.2 ∈ Icc 0 θ := by
    have hr : 0 < p.1 := hp.1
    have hφ : p.2 ∈ Ioo (-Real.pi) Real.pi := hp.2
    have hn : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      nlinarith [Real.cos_sq_add_sin_sq p.2]
    have ht : Real.sin θ * (p.1 * Real.cos p.2) -
        Real.cos θ * (p.1 * Real.sin p.2) = p.1 * Real.sin (θ - p.2) := by
      rw [Real.sin_sub]
      ring
    simp only [sector, mem_ofPred_eq, polarCoord_symm_apply, hn, ht,
      mul_nonneg_iff_of_pos_left hr]
    rw [trig_wedge h0 hπ hφ]
  rw [polar_measure _ (sector_meas t θ) _ measurableSet_Icc t he]
  have hs : Ioo (-Real.pi) Real.pi ∩ Icc 0 θ = Icc 0 θ := by
    apply inter_eq_right.mpr
    intro x hx
    exact ⟨by linarith [hx.1, Real.pi_pos], lt_of_le_of_lt hx.2 hπ⟩
  rw [hs, Real.volume_Icc, sub_zero]

noncomputable def split3 : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × (ℝ × ℝ) :=
  CodexW82357.split.trans (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
    ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow))

theorem split3_apply (x : EuclideanSpace ℝ (Fin 3)) :
    split3 x = (x 2, (x 0, x 1)) := by
  rw [split3, MeasurableEquiv.trans_apply, CodexW82357.split_apply, e12_apply]
  rfl

theorem split3_volume : MeasurePreserving split3 := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    ((volume_preserving_finTwoArrow ℝ).comp (PiLp.volume_preserving_ofLp (Fin 2)))).comp
      CodexW82357.split_volume

def wedge (θ : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ < 1 ∧ 0 ≤ x 1 ∧ 0 ≤ Real.sin θ * x 0 - Real.cos θ * x 1}

theorem norm_lt (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ < 1 ↔ x 0 ^ 2 + x 1 ^ 2 < 1 - x 2 ^ 2 := by
  have h := EuclideanSpace.real_norm_sq_eq x
  simp only [Fin.sum_univ_three] at h
  constructor <;> intro hx <;> nlinarith [norm_nonneg x]

theorem wedge_slices (θ : ℝ) :
    volume (wedge θ) = ∫⁻ z : ℝ, volume (sector (1 - z ^ 2) θ) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {p | p.2 ∈ sector (1 - p.1 ^ 2) θ}
  have hm : MeasurableSet S := by
    exact (measurableSet_lt
      (show Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.1 ^ 2 + p.2.2 ^ 2) from by fun_prop)
      (show Measurable (fun p : ℝ × (ℝ × ℝ) => 1 - p.1 ^ 2) from by fun_prop)).inter
      ((measurableSet_le measurable_const (show Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.2) from by fun_prop)).inter
        (measurableSet_le measurable_const
          (show Measurable (fun p : ℝ × (ℝ × ℝ) => Real.sin θ * p.2.1 - Real.cos θ * p.2.2) from by fun_prop)))
  have he : wedge θ = split3 ⁻¹' S := by
    ext x
    simp only [wedge, mem_ofPred_eq, mem_preimage, split3_apply, S, sector, norm_lt]
  rw [he, split3_volume.measure_preimage hm.nullMeasurableSet]
  exact Measure.prod_apply hm

theorem ball_slices :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1) =
      ∫⁻ z : ℝ, volume (disk (1 - z ^ 2)) := by
  let S : Set (ℝ × (ℝ × ℝ)) := {p | p.2 ∈ disk (1 - p.1 ^ 2)}
  have hm : MeasurableSet S := by
    exact measurableSet_lt
      (show Measurable (fun p : ℝ × (ℝ × ℝ) => p.2.1 ^ 2 + p.2.2 ^ 2) from by fun_prop)
      (show Measurable (fun p : ℝ × (ℝ × ℝ) => 1 - p.1 ^ 2) from by fun_prop)
  have he : Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) 1 = split3 ⁻¹' S := by
    ext x
    simp only [mem_ball_zero_iff, mem_preimage, split3_apply, S, disk, mem_ofPred_eq, norm_lt]
  rw [he, split3_volume.measure_preimage hm.nullMeasurableSet]
  exact Measure.prod_apply hm

theorem wedge_volume {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    volume (wedge θ) = ENNReal.ofReal (2 * θ / 3) := by
  let R : ENNReal := ∫⁻ z : ℝ, ∫⁻ r in Ioi (0 : ℝ), radial (1 - z ^ 2) r
  have hb : R * ENNReal.ofReal (2 * Real.pi) = ENNReal.ofReal (Real.pi * 4 / 3) := by
    have h := ball_slices
    simp only [disk_volume] at h
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top] at h
    simpa using h.symm
  have hw : volume (wedge θ) = R * ENNReal.ofReal θ := by
    rw [wedge_slices]
    simp only [sector_volume h0 hπ]
    exact lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  have hp : ENNReal.ofReal (2 * Real.pi) ≠ 0 := by
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))
  have hr : R = ENNReal.ofReal (2 / 3 : ℝ) := by
    apply (ENNReal.mul_right_inj hp ENNReal.ofReal_ne_top).mp
    rw [mul_comm _ R, hb, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  rw [hw, hr, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem cone_eq (θ : ℝ) :
    Ioo (0 : ℝ) 1 • stdLune θ = wedge θ \ {0} := by
  ext x
  constructor
  · intro hx
    obtain ⟨t, ht, u, hu, rfl⟩ := Set.mem_smul.mp hx
    have hn : ‖t • u‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1, hu.1, mul_one]
    refine ⟨⟨by simpa [hn] using ht.2, ?_, ?_⟩, ?_⟩
    · change 0 ≤ t * u 1
      exact mul_nonneg ht.1.le hu.2.1
    · change 0 ≤ Real.sin θ * (t * u 0) - Real.cos θ * (t * u 1)
      nlinarith [mul_nonneg ht.1.le hu.2.2]
    · intro hh
      have hz : t • u = 0 := hh
      have ht0 : t = 0 := by simpa only [hz, norm_zero] using hn.symm
      exact ht.1.ne' ht0
  · rintro ⟨hx, hx0⟩
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx0
    have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hn)
    refine Set.mem_smul.mpr ⟨‖x‖, ⟨hp, hx.1⟩, ‖x‖⁻¹ • x, ?_, ?_⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
          inv_mul_cancel₀ hn]
      · change 0 ≤ ‖x‖⁻¹ * x 1
        exact mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) hx.2.1
      · change 0 ≤ Real.sin θ * (‖x‖⁻¹ * x 0) - Real.cos θ * (‖x‖⁻¹ * x 1)
        nlinarith [mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) hx.2.2]
    · rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

theorem lune_meas (θ : ℝ) : MeasurableSet (stdLune θ) := by
  exact (isClosed_eq continuous_norm continuous_const).measurableSet.inter
    ((measurableSet_le measurable_const (PiLp.continuous_apply 2 _ 1).measurable).inter
      (measurableSet_le measurable_const
        (show Measurable (fun x : EuclideanSpace ℝ (Fin 3) =>
          Real.sin θ * x 0 - Real.cos θ * x 1) from by fun_prop)))

end CodexW48023

/-- V1a: the standard lune has measure `2θ` (Archimedes). -/
theorem toSphere_stdLune {θ : ℝ} (h0 : 0 < θ) (hπ : θ < Real.pi) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Subtype.val ⁻¹' stdLune θ) =
      ENNReal.ofReal (2 * θ) := by
  rw [toSphere_eq_cone (CodexW48023.lune_meas θ)
    (fun x hx => mem_sphere_zero_iff_norm.mpr hx.1),
    CodexW48023.cone_eq, measure_sdiff_null (measure_singleton _),
    CodexW48023.wedge_volume h0 hπ]
  have hc : (3 : ENNReal) = ENNReal.ofReal (3 : ℝ) := by norm_num
  rw [hc, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

namespace CodexW23553

theorem cross_self_smul (x : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    cross3 x (r • x) = 0 := by
  ext i
  fin_cases i <;> simp [cross3] <;> ring

theorem pair_basis (u v : EuclideanSpace ℝ (Fin 3))
    (hu : inner ℝ u u = 1) (hv : inner ℝ v v = 1) (huv : inner ℝ u v = 0) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      b 0 = v ∧ b 1 = u := by
  classical
  let f : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![v, u, 0]
  let s : Set (Fin 3) := {0, 1}
  have horth : Orthonormal ℝ (s.domRestrict f) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    have hi' : i = 0 ∨ i = 1 := by simpa [s] using hi
    have hj' : j = 0 ∨ j = 1 := by simpa [s] using hj
    have hvu : inner ℝ v u = 0 := by rwa [real_inner_comm]
    rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl <;>
      simp only [Set.domRestrict, f, Matrix.cons_val_zero, Matrix.cons_val_one,
        hu, hv, huv, hvu]
    all_goals norm_num
  obtain ⟨b, hb⟩ := horth.exists_orthonormalBasis_extension_of_card_eq (by simp)
  exact ⟨b, by simpa [f] using hb 0 (by simp [s]),
    by simpa [f] using hb 1 (by simp [s])⟩

end CodexW23553

/-- V1b: every lune is the image of a standard lune under a linear isometry. -/
theorem exists_isometry_lune {m m' : EuclideanSpace ℝ (Fin 3)} (h : cross3 m m' ≠ 0) :
    ∃ Q : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
      Q ⁻¹' lune m m' = stdLune (Real.pi - InnerProductGeometry.angle m m') := by
  classical
  have hm : m ≠ 0 := by
    intro he
    apply h
    simp [he, cross3]
  have hm' : m' ≠ 0 := by
    intro he
    apply h
    simp [he, cross3]
  have hn : 0 < ‖m‖ := norm_pos_iff.mpr hm
  have hn' : 0 < ‖m'‖ := norm_pos_iff.mpr hm'
  let a := InnerProductGeometry.angle m m'
  have hs : Real.sin a ≠ 0 := by
    intro he
    rcases InnerProductGeometry.sin_eq_zero_iff_angle_eq_zero_or_angle_eq_pi.mp he with he | he
    · obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp he
      exact h (hr ▸ CodexW23553.cross_self_smul m r)
    · obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp he
      exact h (hr ▸ CodexW23553.cross_self_smul m r)
  let u : EuclideanSpace ℝ (Fin 3) := ‖m‖⁻¹ • m
  let w : EuclideanSpace ℝ (Fin 3) := ‖m'‖⁻¹ • m'
  have hu : inner ℝ u u = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have he : ‖u‖ = 1 := by
      exact norm_smul_inv_norm (𝕜 := ℝ) hm
    rw [he, one_pow]
  have hw : inner ℝ w w = 1 := by
    rw [real_inner_self_eq_norm_sq]
    have he : ‖w‖ = 1 := by
      exact norm_smul_inv_norm (𝕜 := ℝ) hm'
    rw [he, one_pow]
  have huw : inner ℝ u w = Real.cos a := by
    simp only [u, w, real_inner_smul_left, real_inner_smul_right]
    rw [InnerProductGeometry.cos_angle]
    field_simp
  have hwu : inner ℝ w u = Real.cos a := by rwa [real_inner_comm]
  let v : EuclideanSpace ℝ (Fin 3) := (Real.sin a)⁻¹ • (w - Real.cos a • u)
  have huv : inner ℝ u v = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, hu, huw,
      mul_one, sub_self, mul_zero]
  have hv : inner ℝ v v = 1 := by
    simp only [v, real_inner_smul_left, real_inner_smul_right, inner_sub_left,
      inner_sub_right, hu, hw, huw, hwu]
    have ht := Real.sin_sq_add_cos_sq a
    field_simp
    nlinarith
  obtain ⟨b, hb0, hb1⟩ := CodexW23553.pair_basis u v hu hv huv
  let Q := b.repr.symm
  have hQu (x : EuclideanSpace ℝ (Fin 3)) : inner ℝ (Q x) u = x 1 := by
    rw [real_inner_comm, ← hb1, ← b.repr_apply_apply]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) (b.repr.apply_symm_apply x)
  have hQv (x : EuclideanSpace ℝ (Fin 3)) : inner ℝ (Q x) v = x 0 := by
    rw [real_inner_comm, ← hb0, ← b.repr_apply_apply]
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) (b.repr.apply_symm_apply x)
  have hwv : w = Real.sin a • v + Real.cos a • u := by
    simp [v, smul_smul, hs]
  have hmrep : m = ‖m‖ • u := by simp [u, smul_smul, ne_of_gt hn]
  have hmrep' : m' = ‖m'‖ • w := by simp [w, smul_smul, ne_of_gt hn']
  have hQm (x : EuclideanSpace ℝ (Fin 3)) : inner ℝ (Q x) m = ‖m‖ * x 1 := by
    conv_lhs => rw [hmrep]
    rw [real_inner_smul_right, hQu]
  have hQm' (x : EuclideanSpace ℝ (Fin 3)) :
      inner ℝ (Q x) m' = ‖m'‖ * (Real.sin a * x 0 + Real.cos a * x 1) := by
    conv_lhs => rw [hmrep', hwv]
    simp only [real_inner_smul_right, inner_add_right, hQu, hQv]
  refine ⟨Q, ?_⟩
  ext x
  change (‖Q x‖ = 1 ∧ 0 ≤ inner ℝ (Q x) m ∧ 0 ≤ inner ℝ (Q x) m') ↔ _
  rw [Q.norm_map, hQm, hQm']
  simp only [stdLune, Set.mem_ofPred_eq, Real.sin_pi_sub, Real.cos_pi_sub,
    neg_mul, sub_neg_eq_add, mul_nonneg_iff_of_pos_left hn,
    mul_nonneg_iff_of_pos_left hn']
  rfl

/-- V1: the measure of a lune is `2 (π − angle)`. -/
theorem toSphere_lune {m m' : EuclideanSpace ℝ (Fin 3)} (h : cross3 m m' ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Subtype.val ⁻¹' lune m m') =
      ENNReal.ofReal (2 * (Real.pi - InnerProductGeometry.angle m m')) := by
  have hcross (r : ℝ) : cross3 m (r • m) = 0 := by
    ext i
    fin_cases i <;> simp [cross3] <;> ring
  have ha0 : InnerProductGeometry.angle m m' ≠ 0 := by
    intro he
    obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_zero_iff.mp he
    exact h (hr ▸ hcross r)
  have haπ : InnerProductGeometry.angle m m' ≠ Real.pi := by
    intro he
    obtain ⟨_, r, _, hr⟩ := InnerProductGeometry.angle_eq_pi_iff.mp he
    exact h (hr ▸ hcross r)
  have h0 : 0 < Real.pi - InnerProductGeometry.angle m m' := by
    have := InnerProductGeometry.angle_le_pi m m'
    exact sub_pos.mpr (lt_of_le_of_ne this haπ)
  have hπ : Real.pi - InnerProductGeometry.angle m m' < Real.pi := by
    have := InnerProductGeometry.angle_nonneg m m'
    have : 0 < InnerProductGeometry.angle m m' := lt_of_le_of_ne this (Ne.symm ha0)
    linarith
  obtain ⟨Q, hQ⟩ := exists_isometry_lune h
  have hclosed : IsClosed (lune m m') := by
    change IsClosed ({x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} ∩
      ({x | 0 ≤ inner ℝ x m} ∩ {x | 0 ≤ inner ℝ x m'}))
    apply IsClosed.inter
    · exact isClosed_eq continuous_norm continuous_const
    · apply IsClosed.inter
      · exact isClosed_le continuous_const (continuous_id.inner continuous_const)
      · exact isClosed_le continuous_const (continuous_id.inner continuous_const)
  have hmeas : MeasurableSet
      ((Subtype.val : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
        EuclideanSpace ℝ (Fin 3)) ⁻¹' lune m m') :=
    hclosed.measurableSet.preimage measurable_subtype_coe
  rw [← (toSphere_isometry_invariant Q).measure_preimage hmeas.nullMeasurableSet]
  change (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    (Subtype.val ⁻¹' (Q ⁻¹' lune m m')) = _
  rw [hQ]
  exact toSphere_stdLune h0 hπ

/-- V2: great circles are null. -/
theorem toSphere_plane_null {m : EuclideanSpace ℝ (Fin 3)} (hm : m ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
      (Subtype.val ⁻¹' {x | inner ℝ x m = 0}) = 0 := by
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (innerSL ℝ m).toLinearMap
  have hK : K ≠ ⊤ := by
    intro h
    have hmem : m ∈ K := by rw [h]; trivial
    have hz : inner ℝ m m = 0 := hmem
    exact hm (inner_self_eq_zero.mp hz)
  have hnull : volume (K : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    Measure.addHaar_submodule volume K hK
  let X : Set (EuclideanSpace ℝ (Fin 3)) := Metric.sphere 0 1 ∩ K
  have hX : MeasurableSet X :=
    Metric.isClosed_sphere.measurableSet.inter K.closed_of_finiteDimensional.measurableSet
  have hXs : X ⊆ Metric.sphere 0 1 := inter_subset_left
  have he : (Subtype.val ⁻¹' {x | inner ℝ x m = 0} :
      Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) =
      Subtype.val ⁻¹' X := by
    ext x
    change inner ℝ (x : EuclideanSpace ℝ (Fin 3)) m = 0 ↔
      (x : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 ∧
        (x : EuclideanSpace ℝ (Fin 3)) ∈ K
    change inner ℝ (x : EuclideanSpace ℝ (Fin 3)) m = 0 ↔
      (x : EuclideanSpace ℝ (Fin 3)) ∈ Metric.sphere 0 1 ∧
        inner ℝ m (x : EuclideanSpace ℝ (Fin 3)) = 0
    rw [real_inner_comm]
    exact ⟨fun h => ⟨x.property, h⟩, fun h => h.2⟩
  have hcone : volume (Ioo (0 : ℝ) 1 • X) = 0 := by
    apply measure_mono_null _ hnull
    intro y hy
    obtain ⟨t, ht, x, hx, rfl⟩ := Set.mem_smul.mp hy
    exact K.smul_mem t hx.2
  rw [he, toSphere_eq_cone hX hXs, hcone, mul_zero]

namespace CodexW14751

abbrev Sphere := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

noncomputable abbrev μ : Measure Sphere :=
  (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere

def L (p q : EuclideanSpace ℝ (Fin 3)) : Set Sphere :=
  Subtype.val ⁻¹' lune p q

def T (p q r : EuclideanSpace ℝ (Fin 3)) : Set Sphere :=
  Subtype.val ⁻¹' sphTri p q r

lemma measL (p q : EuclideanSpace ℝ (Fin 3)) : MeasurableSet (L p q) := by
  change MeasurableSet ({x : Sphere | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ∩
    ({x : Sphere | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) p} ∩
    {x : Sphere | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) q}))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_)
  · exact (isClosed_eq continuous_subtype_val.norm continuous_const).measurableSet
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_le measurable_const (by fun_prop)

lemma measT (p q r : EuclideanSpace ℝ (Fin 3)) : MeasurableSet (T p q r) := by
  change MeasurableSet ({x : Sphere | ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1} ∩
    ({x : Sphere | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) p} ∩
    ({x : Sphere | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) q} ∩
    {x : Sphere | 0 ≤ inner ℝ (x : EuclideanSpace ℝ (Fin 3)) r})))
  refine MeasurableSet.inter ?_ (MeasurableSet.inter ?_ (MeasurableSet.inter ?_ ?_))
  · exact (isClosed_eq continuous_subtype_val.norm continuous_const).measurableSet
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_le measurable_const (by fun_prop)
  · exact measurableSet_le measurable_const (by fun_prop)

lemma cyc (p q r : EuclideanSpace ℝ (Fin 3)) : det3 p q r = det3 q r p := by
  simp [det3, cross3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

lemma cross_ne {p q r : EuclideanSpace ℝ (Fin 3)} (h : det3 p q r ≠ 0) :
    cross3 q r ≠ 0 := by
  intro hz
  apply h
  simp [det3, hz]

lemma first_ne {p q r : EuclideanSpace ℝ (Fin 3)} (h : det3 p q r ≠ 0) : p ≠ 0 := by
  intro hz
  apply h
  simp [det3, hz]

lemma cross_neg (p q : EuclideanSpace ℝ (Fin 3)) : cross3 (-p) (-q) = cross3 p q := by
  ext i
  fin_cases i <;> simp [cross3]

lemma ae_ne {p : EuclideanSpace ℝ (Fin 3)} (h : p ≠ 0) :
    ∀ᵐ (x : Sphere) ∂μ, inner ℝ (x : EuclideanSpace ℝ (Fin 3)) p ≠ 0 := by
  apply ae_iff.mpr
  simpa only [μ, not_not, Set.preimage_setOf_eq] using toSphere_plane_null h

lemma negT (p q r : EuclideanSpace ℝ (Fin 3)) : μ (T (-p) (-q) (-r)) = μ (T p q r) := by
  have he : sphereMap (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3))) ⁻¹'
      T p q r = T (-p) (-q) (-r) := by
    ext x
    simp [T, sphTri, sphereMap, inner_neg_left, inner_neg_right]
  have hm := (toSphere_isometry_invariant
    (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 3)))).measure_preimage
      (measT p q r).nullMeasurableSet
  simpa only [he] using hm

lemma total : μ.real Set.univ = 4 * Real.pi := by
  simp only [μ, measureReal_def, Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    EuclideanSpace.volume_ball_fin_three, ENNReal.ofReal_one, one_pow, one_mul,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  rw [ENNReal.toReal_ofReal (by positivity)]
  ring

noncomputable def mark (s : Set Sphere) : Sphere → ℝ := s.indicator (fun _ => 1)

lemma intMark {s : Set Sphere} (hs : MeasurableSet s) : Integrable (mark s) μ := by
  exact (integrable_const (1 : ℝ)).indicator hs

lemma valMark {s : Set Sphere} (hs : MeasurableSet s) :
    (∫ x, mark s x ∂μ) = μ.real s := by
  simpa [mark] using integral_indicator_const (μ := μ) (1 : ℝ) hs

lemma count {p q r : EuclideanSpace ℝ (Fin 3)} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0) :
    μ.real (L q r) + μ.real (L r p) + μ.real (L p q) +
      μ.real (L (-q) (-r)) + μ.real (L (-r) (-p)) + μ.real (L (-p) (-q)) =
      μ.real Set.univ + 2 * μ.real (T p q r) + 2 * μ.real (T (-p) (-q) (-r)) := by
  have he : (fun x => mark (L q r) x + mark (L r p) x + mark (L p q) x +
      mark (L (-q) (-r)) x + mark (L (-r) (-p)) x + mark (L (-p) (-q)) x) =ᵐ[μ]
      (fun x => 1 + 2 * mark (T p q r) x + 2 * mark (T (-p) (-q) (-r)) x) := by
    filter_upwards [ae_ne hp, ae_ne hq, ae_ne hr] with x hx hy hz
    have hn : ‖(x : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
    rcases lt_or_gt_of_ne hx with hx | hx <;>
      rcases lt_or_gt_of_ne hy with hy | hy <;>
      rcases lt_or_gt_of_ne hz with hz | hz <;>
      norm_num [mark, L, T, lune, sphTri, hn, inner_neg_right,
        le_of_lt, not_le_of_gt, hx, hy, hz]
  have hi := integral_congr_ae he
  have hL (a b : EuclideanSpace ℝ (Fin 3)) := intMark (measL a b)
  have hT (a b c : EuclideanSpace ℝ (Fin 3)) := intMark (measT a b c)
  have h1 := integral_add (((((hL q r).add (hL r p)).add (hL p q)).add
      (hL (-q) (-r))).add (hL (-r) (-p))) (hL (-p) (-q))
  have h2 := integral_add ((((hL q r).add (hL r p)).add (hL p q)).add
      (hL (-q) (-r))) (hL (-r) (-p))
  have h3 := integral_add (((hL q r).add (hL r p)).add (hL p q)) (hL (-q) (-r))
  have h4 := integral_add ((hL q r).add (hL r p)) (hL p q)
  have h5 := integral_add (hL q r) (hL r p)
  have h6 := integral_add ((integrable_const (1 : ℝ)).add ((hT p q r).const_mul 2))
      ((hT (-p) (-q) (-r)).const_mul 2)
  have h7 := integral_add (integrable_const (1 : ℝ)) ((hT p q r).const_mul 2)
  simp only [Pi.add_apply] at h1 h2 h3 h4 h5 h6 h7
  rw [h1, h2, h3, h4, h5, h6, h7] at hi
  simpa only [integral_const_mul, valMark (measL _ _),
    valMark (measT _ _ _), integral_const, smul_eq_mul, mul_one] using hi

lemma areaL {p q : EuclideanSpace ℝ (Fin 3)} (h : cross3 p q ≠ 0) :
    μ.real (L p q) = 2 * (Real.pi - InnerProductGeometry.angle p q) := by
  rw [measureReal_def]
  change ((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
    (Subtype.val ⁻¹' lune p q)).toReal = _
  rw [toSphere_lune h, ENNReal.toReal_ofReal]
  linarith [InnerProductGeometry.angle_le_pi p q]

end CodexW14751

/-- V3: **Girard's theorem** (normal form): a spherical triangle with face normals `p, q, r` has area
`2π − (∠(q,r) + ∠(r,p) + ∠(p,q))`. -/
theorem girard {p q r : EuclideanSpace ℝ (Fin 3)} (h : det3 p q r ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Subtype.val ⁻¹' sphTri p q r) =
      ENNReal.ofReal (2 * Real.pi - (InnerProductGeometry.angle q r +
        InnerProductGeometry.angle r p + InnerProductGeometry.angle p q)) := by
  have hq : det3 q r p ≠ 0 := by rwa [← CodexW14751.cyc p q r]
  have hr : det3 r p q ≠ 0 := by rwa [← CodexW14751.cyc q r p]
  have hpq := CodexW14751.cross_ne hr
  have hqr := CodexW14751.cross_ne h
  have hrp := CodexW14751.cross_ne hq
  have hcount := CodexW14751.count (CodexW14751.first_ne h)
    (CodexW14751.first_ne hq) (CodexW14751.first_ne hr)
  rw [CodexW14751.areaL hqr, CodexW14751.areaL hrp, CodexW14751.areaL hpq,
    CodexW14751.areaL (by rwa [CodexW14751.cross_neg] : cross3 (-q) (-r) ≠ 0),
    CodexW14751.areaL (by rwa [CodexW14751.cross_neg] : cross3 (-r) (-p) ≠ 0),
    CodexW14751.areaL (by rwa [CodexW14751.cross_neg] : cross3 (-p) (-q) ≠ 0),
    InnerProductGeometry.angle_neg_neg, InnerProductGeometry.angle_neg_neg,
    InnerProductGeometry.angle_neg_neg, CodexW14751.total] at hcount
  have hn := CodexW14751.negT p q r
  simp only [measureReal_def, hn] at hcount
  have he : (CodexW14751.μ (CodexW14751.T p q r)).toReal =
      2 * Real.pi - (InnerProductGeometry.angle q r +
        InnerProductGeometry.angle r p + InnerProductGeometry.angle p q) := by
    linarith
  change CodexW14751.μ (CodexW14751.T p q r) = _
  rw [← he, ENNReal.ofReal_toReal (measure_ne_top CodexW14751.μ _)]

namespace CodexW22346

lemma dual_values (a b c : EuclideanSpace ℝ (Fin 3)) (u v w : ℝ) :
    inner ℝ (u • a + v • b + w • c) (cross3 b c) = u * det3 a b c ∧
    inner ℝ (u • a + v • b + w • c) (cross3 c a) = v * det3 a b c ∧
    inner ℝ (u • a + v • b + w • c) (cross3 a b) = w * det3 a b c := by
  simp [cross3, det3, PiLp.inner_apply, Fin.sum_univ_three]
  constructor
  · ring
  constructor <;> ring

lemma expand_mul (a b c x : EuclideanSpace ℝ (Fin 3)) :
    det3 a b c • x = inner ℝ x (cross3 b c) • a +
      inner ℝ x (cross3 c a) • b + inner ℝ x (cross3 a b) • c := by
  ext i
  fin_cases i <;>
    simp [cross3, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

lemma expand {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3 a b c ≠ 0)
    (x : EuclideanSpace ℝ (Fin 3)) :
    x = (inner ℝ x (cross3 b c) / det3 a b c) • a +
      (inner ℝ x (cross3 c a) / det3 a b c) • b +
      (inner ℝ x (cross3 a b) / det3 a b c) • c := by
  have he := congrArg (fun z => (det3 a b c)⁻¹ • z)
    (CodexW22346.expand_mul a b c x)
  simpa [smul_add, smul_smul, h, div_eq_mul_inv, mul_comm] using he

lemma hull_coeff {a b c x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ convexHull ℝ {a, b, c}) :
    ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ u + v + w = 1 ∧
      x = u • a + v • b + w • c := by
  rw [← convexJoin_singleton_segment] at hx
  rcases mem_convexJoin.mp hx with ⟨y, hy, z, hz, u, t, hu, ht, hut, hx⟩
  have hy' : y = a := Set.mem_singleton_iff.mp hy
  subst y
  rcases hz with ⟨v, w, hv, hw, hvw, rfl⟩
  refine ⟨u, t * v, t * w, hu, mul_nonneg ht hv, mul_nonneg ht hw, ?_, ?_⟩
  · nlinarith
  · rw [← hx]
    module

lemma coeff_mem_hull (a b c : EuclideanSpace ℝ (Fin 3)) (u v w : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1) :
    u • a + v • b + w • c ∈ convexHull ℝ {a, b, c} := by
  apply mem_convexHull_of_exists_fintype (ι := Fin 3) ![u, v, w] ![a, b, c]
  · intro i
    fin_cases i
    · exact hu
    · exact hv
    · exact hw
  · simpa [Fin.sum_univ_three, add_assoc] using hs
  · intro i
    fin_cases i <;> simp
  · simp [Fin.sum_univ_three, add_assoc]

lemma quotient_nonneg {d t : ℝ} (h : d ≠ 0) (ht : 0 ≤ d * t) : 0 ≤ t / d := by
  rcases lt_or_gt_of_ne h with hd | hd
  · exact div_nonneg_of_nonpos (by nlinarith) hd.le
  · exact div_nonneg (by nlinarith) hd.le

end CodexW22346

/-- V4: the radial image of a triangle is the spherical triangle of its face normals. -/
theorem proj_hull_eq {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3 a b c ≠ 0) :
    proj '' convexHull ℝ {a, b, c} =
      sphTri (det3 a b c • cross3 b c) (det3 a b c • cross3 c a) (det3 a b c • cross3 a b) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨u, v, w, hu, hv, hw, hs, he⟩ := CodexW22346.hull_coeff hy
    have hd := CodexW22346.dual_values a b c u v w
    rw [← he] at hd
    have hy0 : y ≠ 0 := by
      intro hy0
      rw [hy0] at hd
      simp only [inner_zero_left] at hd
      have hu0 : u = 0 := (mul_eq_zero.mp hd.1.symm).resolve_right h
      have hv0 : v = 0 := (mul_eq_zero.mp hd.2.1.symm).resolve_right h
      have hw0 : w = 0 := (mul_eq_zero.mp hd.2.2.symm).resolve_right h
      linarith
    change ‖proj y‖ = 1 ∧ 0 ≤ inner ℝ (proj y) (det3 a b c • cross3 b c) ∧
      0 ≤ inner ℝ (proj y) (det3 a b c • cross3 c a) ∧
      0 ≤ inner ℝ (proj y) (det3 a b c • cross3 a b)
    constructor
    · simp [proj, norm_smul, norm_inv, norm_ne_zero_iff.mpr hy0]
    simp only [proj, inner_smul_left, inner_smul_right, conj_trivial, hd.1, hd.2.1, hd.2.2]
    have hn : 0 ≤ ‖y‖⁻¹ := inv_nonneg.mpr (norm_nonneg y)
    constructor
    · nlinarith [mul_nonneg hn (mul_nonneg hu (sq_nonneg (det3 a b c)))]
    constructor
    · nlinarith [mul_nonneg hn (mul_nonneg hv (sq_nonneg (det3 a b c)))]
    · nlinarith [mul_nonneg hn (mul_nonneg hw (sq_nonneg (det3 a b c)))]
  · rintro ⟨hx, ha, hb, hc⟩
    simp only [inner_smul_right] at ha hb hc
    let u := inner ℝ x (cross3 b c) / det3 a b c
    let v := inner ℝ x (cross3 c a) / det3 a b c
    let w := inner ℝ x (cross3 a b) / det3 a b c
    have hu : 0 ≤ u := CodexW22346.quotient_nonneg h ha
    have hv : 0 ≤ v := CodexW22346.quotient_nonneg h hb
    have hw : 0 ≤ w := CodexW22346.quotient_nonneg h hc
    have he : x = u • a + v • b + w • c := CodexW22346.expand h x
    have hs : 0 < u + v + w := by
      by_contra hn
      have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      have hw0 : w = 0 := by linarith
      simp [hu0, hv0, hw0] at he
      simp [he] at hx
    refine ⟨(u + v + w)⁻¹ • x, ?_, ?_⟩
    · have hm := CodexW22346.coeff_mem_hull a b c
        (u / (u + v + w)) (v / (u + v + w)) (w / (u + v + w))
        (div_nonneg hu hs.le) (div_nonneg hv hs.le) (div_nonneg hw hs.le)
        (by rw [← add_div, ← add_div, div_self (ne_of_gt hs)])
      convert hm using 1
      rw [he]
      simp [smul_add, smul_smul, div_eq_mul_inv, mul_comm]
    · simp [proj, norm_smul, Real.norm_eq_abs, abs_of_pos hs, hx,
        smul_smul, ne_of_gt hs]

/-- V5: the face normals are linearly independent. -/
theorem det3_normals {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3 a b c ≠ 0) :
    det3 (det3 a b c • cross3 b c) (det3 a b c • cross3 c a) (det3 a b c • cross3 a b) ≠ 0 := by
  have hs (d : ℝ) (x y z : EuclideanSpace ℝ (Fin 3)) :
      det3 (d • x) (d • y) (d • z) = d ^ 3 * det3 x y z := by
    simp [det3, cross3, PiLp.inner_apply, Fin.sum_univ_three, smul_eq_mul]
    ring
  have hc : det3 (cross3 b c) (cross3 c a) (cross3 a b) = (det3 a b c) ^ 2 := by
    simp [det3, cross3, PiLp.inner_apply, Fin.sum_univ_three]
    ring
  rw [hs, hc]
  exact mul_ne_zero (pow_ne_zero 3 h) (pow_ne_zero 2 h)

/-- V6: the polynomial identity behind Van Oosterom–Strackee, in Gram variables (`ab = ⟪a,b⟫`, `A = ‖a‖²`, …,
`sa = ‖a‖`, …, `t = |det|`): real part. -/
theorem vos_poly_re (ab bc ca A B C sa sb sc t : ℝ) (h1 : sa ^ 2 = A) (h2 : sb ^ 2 = B) (h3 : sc ^ 2 = C)
    (h4 : t ^ 2 = A * B * C + 2 * ab * bc * ca - A * bc ^ 2 - B * ca ^ 2 - C * ab ^ 2) :
    ((ab * ca - A * bc) * (bc * ab - B * ca) * (ca * bc - C * ab) -
        t ^ 2 * ((ab * ca - A * bc) * sb * sc + sa * (bc * ab - B * ca) * sc + sa * sb * (ca * bc - C * ab))) *
        ((sa * sb * sc + ab * sc + ca * sb + bc * sa) ^ 2 + t ^ 2) =
      (A * B - ab ^ 2) * (B * C - bc ^ 2) * (C * A - ca ^ 2) *
        ((sa * sb * sc + ab * sc + ca * sb + bc * sa) ^ 2 - t ^ 2) := by
  linear_combination (-A^2*B^2*C^2*bc^2 - 2*A^2*B^2*C^2*bc*sb*sc - A^2*B^2*C^2*sb^2*sc^2 + A^2*B*C*bc^4 + 2*A^2*B*C*bc^3*sb*sc + A^2*B*C*bc^2*sb^2*sc^2 + A*B^2*C*bc^2*ca^2 + 2*A*B^2*C*bc*ca^2*sb*sc + A*B^2*C*ca^2*sb^2*sc^2 + A*B*C^2*ab^2*bc^2 + 2*A*B*C^2*ab^2*bc*sb*sc + A*B*C^2*ab^2*sb^2*sc^2 - A*B*C*ab*bc^3*ca - 2*A*B*C*ab*bc^2*ca*sb*sc - A*B*C*ab*bc*ca*sb^2*sc^2 - A*ab*bc^5*ca - 2*A*ab*bc^4*ca*sb*sc - A*ab*bc^3*ca*sb^2*sc^2 + A*bc^3*sb*sc*t^2 + 2*A*bc^2*sb^2*sc^2*t^2 + A*bc*sb^3*sc^3*t^2 - B*ab*bc^3*ca^3 - 2*B*ab*bc^2*ca^3*sb*sc - B*ab*bc*ca^3*sb^2*sc^2 + 2*B*ab*bc*ca*sc^2*t^2 + 2*B*ab*ca*sb*sc^3*t^2 + B*bc^2*ca*sa*sc*t^2 + 2*B*bc*ca^2*sb*sc*t^2 + 2*B*bc*ca*sa*sb*sc^2*t^2 + 2*B*ca^2*sb^2*sc^2*t^2 + B*ca*sa*sb^2*sc^3*t^2 - C*ab^3*bc^3*ca - 2*C*ab^3*bc^2*ca*sb*sc - C*ab^3*bc*ca*sb^2*sc^2 + 2*C*ab^2*bc*sb*sc*t^2 + 2*C*ab^2*sb^2*sc^2*t^2 + C*ab*bc^2*sa*sb*t^2 + 2*C*ab*bc*ca*sb^2*t^2 + 2*C*ab*bc*sa*sb^2*sc*t^2 + 2*C*ab*ca*sb^3*sc*t^2 + C*ab*sa*sb^3*sc^2*t^2 + 2*ab^2*bc^4*ca^2 + 4*ab^2*bc^3*ca^2*sb*sc + 2*ab^2*bc^2*ca^2*sb^2*sc^2 - 2*ab^2*bc^2*sc^2*t^2 - 2*ab^2*bc*sb*sc^3*t^2 - ab*bc^3*sa*sc*t^2 - 5*ab*bc^2*ca*sb*sc*t^2 - 2*ab*bc^2*sa*sb*sc^2*t^2 - 6*ab*bc*ca*sb^2*sc^2*t^2 - ab*bc*sa*sb^2*sc^3*t^2 - ab*ca*sb^3*sc^3*t^2 - bc^3*ca*sa*sb*t^2 - 2*bc^2*ca^2*sb^2*t^2 - 2*bc^2*ca*sa*sb^2*sc*t^2 - 2*bc*ca^2*sb^3*sc*t^2 - bc*ca*sa*sb^3*sc^2*t^2) * h1 + (-A^3*B^2*C^2*sc^2 + A^3*B*C*bc^2*sc^2 - A^2*B^2*C^2*ca^2 - 2*A^2*B^2*C^2*ca*sa*sc + A^2*B^2*C*ca^2*sc^2 + A^2*B*C^2*ab^2*sc^2 - A^2*B*C*ab*bc*ca*sc^2 + A^2*B*C*bc^2*ca^2 + 2*A^2*B*C*bc^2*ca*sa*sc - A^2*ab*bc^3*ca*sc^2 + 2*A^2*bc^2*sc^2*t^2 + A^2*bc*sb*sc^3*t^2 + A*B^2*C*ca^4 + 2*A*B^2*C*ca^3*sa*sc + A*B*C^2*ab^2*ca^2 + 2*A*B*C^2*ab^2*ca*sa*sc - A*B*C*ab*bc*ca^3 - 2*A*B*C*ab*bc*ca^2*sa*sc - A*B*ab*bc*ca^3*sc^2 + 2*A*B*ca^2*sc^2*t^2 + A*B*ca*sa*sc^3*t^2 - A*C*ab^3*bc*ca*sc^2 + 2*A*C*ab^2*sc^2*t^2 + 2*A*C*ab*bc*ca*t^2 + 2*A*C*ab*bc*sa*sc*t^2 + 2*A*C*ab*ca*sb*sc*t^2 + A*C*ab*sa*sb*sc^2*t^2 + 2*A*ab^2*bc^2*ca^2*sc^2 - A*ab*bc^3*ca^3 - 2*A*ab*bc^3*ca^2*sa*sc - 4*A*ab*bc*ca*sc^2*t^2 + A*ab*bc*sa*sc^3*t^2 - A*ab*ca*sb*sc^3*t^2 - 2*A*bc^2*ca^2*t^2 - A*bc*ca^2*sb*sc*t^2 + A*bc*ca*sa*sb*sc^2*t^2 - B*ab*bc*ca^5 - 2*B*ab*bc*ca^4*sa*sc + B*ca^3*sa*sc*t^2 - C*ab^3*bc*ca^3 - 2*C*ab^3*bc*ca^2*sa*sc + 2*C*ab^2*ca*sa*sc*t^2 + C*ab*ca^2*sa*sb*t^2 + 2*ab^2*bc^2*ca^4 + 4*ab^2*bc^2*ca^3*sa*sc - 2*ab^2*ca^2*sc^2*t^2 - 2*ab^2*ca*sa*sc^3*t^2 - 5*ab*bc*ca^2*sa*sc*t^2 - ab*ca^3*sb*sc*t^2 - 2*ab*ca^2*sa*sb*sc^2*t^2 - bc*ca^3*sa*sb*t^2) * h2 + (-A^3*B^3*C^2 + A^3*B^2*C*bc^2 + A^2*B^3*C*ca^2 - 2*A^2*B^2*C^2*ab*sa*sb - A^2*B^2*C*ab*bc*ca + A^2*B*C*ab^2*bc^2 + 2*A^2*B*C*ab*bc^2*sa*sb - A^2*B*ab*bc^3*ca + 2*A^2*B*bc^2*t^2 + A^2*B*bc*sb*sc*t^2 + A*B^2*C*ab^2*ca^2 + 2*A*B^2*C*ab*ca^2*sa*sb - A*B^2*ab*bc*ca^3 + 2*A*B^2*ca^2*t^2 + A*B^2*ca*sa*sc*t^2 + A*B*C^2*ab^4 + 2*A*B*C^2*ab^3*sa*sb - 2*A*B*C*ab^3*bc*ca - 2*A*B*C*ab^2*bc*ca*sa*sb + 2*A*B*C*ab^2*t^2 + A*B*C*ab*sa*sb*t^2 + 2*A*B*ab^2*bc^2*ca^2 - 2*A*B*ab*bc*ca*t^2 + A*B*ab*bc*sa*sc*t^2 + A*B*ab*ca*sb*sc*t^2 + 3*A*B*bc*ca*sa*sb*t^2 - A*ab^3*bc^3*ca - 2*A*ab^2*bc^3*ca*sa*sb - 2*A*ab^2*bc^2*t^2 - A*ab^2*bc*sb*sc*t^2 - B*ab^3*bc*ca^3 - 2*B*ab^2*bc*ca^3*sa*sb - 2*B*ab^2*ca^2*t^2 - B*ab^2*ca*sa*sc*t^2 - C*ab^5*bc*ca - 2*C*ab^4*bc*ca*sa*sb + C*ab^3*sa*sb*t^2 + 2*ab^4*bc^2*ca^2 + 4*ab^3*bc^2*ca^2*sa*sb - ab^3*bc*sa*sc*t^2 - ab^3*ca*sb*sc*t^2 - 5*ab^2*bc*ca*sa*sb*t^2) * h3 + (A^2*B^2*C^2 + A^2*B*C*bc^2 + 2*A^2*B*C*bc*sb*sc + A*B^2*C*ca^2 + 2*A*B^2*C*ca*sa*sc + A*B*C^2*ab^2 + 2*A*B*C^2*ab*sa*sb - A*B*C*ab*bc*ca + 2*A*B*C*ab*bc*sa*sc + 2*A*B*C*ab*ca*sb*sc + 2*A*B*C*bc*ca*sa*sb - A*ab*bc^3*ca - 2*A*ab*bc^2*ca*sb*sc + A*bc*sb*sc*t^2 - B*ab*bc*ca^3 - 2*B*ab*bc*ca^2*sa*sc + B*ca*sa*sc*t^2 - C*ab^3*bc*ca - 2*C*ab^2*bc*ca*sa*sb + C*ab*sa*sb*t^2 - 2*ab^2*bc^2*ca*sa*sc - 2*ab^2*bc*ca^2*sb*sc - 2*ab*bc^2*ca^2*sa*sb - ab*bc*sa*sc*t^2 - ab*ca*sb*sc*t^2 - bc*ca*sa*sb*t^2) * h4

/-- V6': imaginary part. -/
theorem vos_poly_im (ab bc ca A B C sa sb sc t : ℝ) (h1 : sa ^ 2 = A) (h2 : sb ^ 2 = B) (h3 : sc ^ 2 = C)
    (h4 : t ^ 2 = A * B * C + 2 * ab * bc * ca - A * bc ^ 2 - B * ca ^ 2 - C * ab ^ 2) :
    (t ^ 3 * sa * sb * sc - t * ((ab * ca - A * bc) * (bc * ab - B * ca) * sc +
        (ab * ca - A * bc) * sb * (ca * bc - C * ab) + sa * (bc * ab - B * ca) * (ca * bc - C * ab))) *
        ((sa * sb * sc + ab * sc + ca * sb + bc * sa) ^ 2 + t ^ 2) =
      (A * B - ab ^ 2) * (B * C - bc ^ 2) * (C * A - ca ^ 2) *
        (2 * (sa * sb * sc + ab * sc + ca * sb + bc * sa) * t) := by
  linear_combination (-A*B*bc^3*ca*sc*t - 2*A*B*bc^2*ca*sb*sc^2*t - A*B*bc*ca*sb^2*sc^3*t - A*C*ab*bc^3*sb*t - 2*A*C*ab*bc^2*sb^2*sc*t - A*C*ab*bc*sb^3*sc^2*t + A*ab*bc^4*sc*t + 2*A*ab*bc^3*sb*sc^2*t + A*ab*bc^2*sb^2*sc^3*t + A*bc^4*ca*sb*t + 2*A*bc^3*ca*sb^2*sc*t + A*bc^2*ca*sb^3*sc^2*t - 2*B*C*ab^2*bc*ca*sc*t - 2*B*C*ab^2*ca*sb*sc^2*t - B*C*ab*bc^2*ca*sa*t - 2*B*C*ab*bc*ca^2*sb*t - 2*B*C*ab*bc*ca*sa*sb*sc*t - 2*B*C*ab*ca^2*sb^2*sc*t - B*C*ab*ca*sa*sb^2*sc^2*t + 3*B*ab*bc^2*ca^2*sc*t + 4*B*ab*bc*ca^2*sb*sc^2*t + B*ab*ca^2*sb^2*sc^3*t + B*bc^3*ca^2*sa*t + 2*B*bc^2*ca^3*sb*t + 2*B*bc^2*ca^2*sa*sb*sc*t + 2*B*bc*ca^3*sb^2*sc*t + B*bc*ca^2*sa*sb^2*sc^2*t + 2*C*ab^3*bc^2*sc*t + 2*C*ab^3*bc*sb*sc^2*t + C*ab^2*bc^3*sa*t + 3*C*ab^2*bc^2*ca*sb*t + 2*C*ab^2*bc^2*sa*sb*sc*t + 4*C*ab^2*bc*ca*sb^2*sc*t + C*ab^2*bc*sa*sb^2*sc^2*t + C*ab^2*ca*sb^3*sc^2*t - 3*ab^2*bc^3*ca*sc*t - 4*ab^2*bc^2*ca*sb*sc^2*t - ab^2*bc*ca*sb^2*sc^3*t - ab*bc^4*ca*sa*t - 3*ab*bc^3*ca^2*sb*t - 2*ab*bc^3*ca*sa*sb*sc*t - 4*ab*bc^2*ca^2*sb^2*sc*t - ab*bc^2*ca*sa*sb^2*sc^2*t - ab*bc*ca^2*sb^3*sc^2*t + 2*ab*bc*sb*sc^2*t^3 + 2*ab*sb^2*sc^3*t^3 + bc^2*sa*sb*sc*t^3 + 2*bc*ca*sb^2*sc*t^3 + 2*bc*sa*sb^2*sc^2*t^3 + 2*ca*sb^3*sc^2*t^3 + sa*sb^3*sc^3*t^3) * h1 + (-A^2*B*bc*ca*sc^3*t - 2*A^2*C*ab*bc^2*sc*t - A^2*C*ab*bc*sb*sc^2*t + A^2*ab*bc^2*sc^3*t + 2*A^2*bc^3*ca*sc*t + A^2*bc^2*ca*sb*sc^2*t - 2*A*B*C*ab*ca^2*sc*t - A*B*C*ab*ca*sa*sc^2*t + A*B*ab*ca^2*sc^3*t + A*B*bc*ca^3*sc*t - A*B*bc*ca^2*sa*sc^2*t + 2*A*C*ab^2*bc*ca*sc*t - A*C*ab^2*bc*sa*sc^2*t + A*C*ab^2*ca*sb*sc^2*t - 2*A*C*ab*bc^2*ca*sa*t - A*C*ab*bc*ca^2*sb*t - 2*A*C*ab*bc*ca*sa*sb*sc*t - A*ab^2*bc*ca*sc^3*t - A*ab*bc^2*ca^2*sc*t + 3*A*ab*bc^2*ca*sa*sc^2*t - A*ab*bc*ca^2*sb*sc^2*t + 2*A*ab*sc^3*t^3 + 2*A*bc^3*ca^2*sa*t + A*bc^2*ca^3*sb*t + 2*A*bc^2*ca^2*sa*sb*sc*t + 2*A*bc*ca*sc*t^3 + 2*A*bc*sa*sc^2*t^3 + 2*A*ca*sb*sc^2*t^3 + A*sa*sb*sc^3*t^3 - B*C*ab*ca^3*sa*t + B*ab*ca^4*sc*t + 2*B*ab*ca^3*sa*sc^2*t + B*bc*ca^4*sa*t + 2*C*ab^3*ca^2*sc*t + 2*C*ab^3*ca*sa*sc^2*t + 3*C*ab^2*bc*ca^2*sa*t + C*ab^2*ca^3*sb*t + 2*C*ab^2*ca^2*sa*sb*sc*t - 3*ab^2*bc*ca^3*sc*t - 4*ab^2*bc*ca^2*sa*sc^2*t - 3*ab*bc^2*ca^3*sa*t - ab*bc*ca^4*sb*t - 2*ab*bc*ca^3*sa*sb*sc*t + 2*ab*ca*sa*sc^2*t^3 + ca^2*sa*sb*sc*t^3) * h2 + (-A^2*B^2*bc*ca*sc*t - A^2*B*C*ab*bc*sb*t + A^2*B*ab*bc^2*sc*t - A^2*B*bc^2*ca*sb*t + 2*A^2*ab*bc^3*sb*t - A*B^2*C*ab*ca*sa*t + A*B^2*ab*ca^2*sc*t - A*B^2*bc*ca^2*sa*t - A*B*C*ab^2*bc*sa*t - A*B*C*ab^2*ca*sb*t - 2*A*B*ab^2*bc*ca*sc*t + A*B*ab*bc^2*ca*sa*t + A*B*ab*bc*ca^2*sb*t - 2*A*B*ab*bc*ca*sa*sb*sc*t + 2*A*B*ab*sc*t^3 + 2*A*B*bc*sa*t^3 + 2*A*B*ca*sb*t^3 + A*B*sa*sb*sc*t^3 + A*C*ab^3*bc*sb*t + A*ab^3*bc^2*sc*t + 2*A*ab^2*bc^3*sa*t - A*ab^2*bc^2*ca*sb*t + 2*A*ab^2*bc^2*sa*sb*sc*t + 2*A*ab*bc*sb*t^3 + 2*B^2*ab*ca^3*sa*t + B*C*ab^3*ca*sa*t + B*ab^3*ca^2*sc*t - B*ab^2*bc*ca^2*sa*t + 2*B*ab^2*ca^3*sb*t + 2*B*ab^2*ca^2*sa*sb*sc*t + 2*B*ab*ca*sa*t^3 + C*ab^4*bc*sa*t + C*ab^4*ca*sb*t - ab^4*bc*ca*sc*t - 3*ab^3*bc^2*ca*sa*t - 3*ab^3*bc*ca^2*sb*t - 2*ab^3*bc*ca*sa*sb*sc*t + ab^2*sa*sb*sc*t^3) * h3 + (2*A*B*C*ab*sc*t + 2*A*B*C*bc*sa*t + 2*A*B*C*ca*sb*t + 2*A*B*C*sa*sb*sc*t + A*B*bc*ca*sc*t + A*C*ab*bc*sb*t + A*ab*bc^2*sc*t + A*bc^2*ca*sb*t + B*C*ab*ca*sa*t + B*ab*ca^2*sc*t + B*bc*ca^2*sa*t + C*ab^2*bc*sa*t + C*ab^2*ca*sb*t - ab^2*bc*ca*sc*t - ab*bc^2*ca*sa*t - ab*bc*ca^2*sb*t + 2*ab*bc*ca*sa*sb*sc*t + sa*sb*sc*t^3) * h4

namespace CodexW91076

theorem norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

theorem cross_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖cross3 x y‖ ^ 2 = ‖x‖ ^ 2 * ‖y‖ ^ 2 - (inner ℝ x y) ^ 2 := by
  simp [norm_sq, cross3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem cyclic (a b c : EuclideanSpace ℝ (Fin 3)) :
    det3 b c a = det3 a b c := by
  simp [det3, cross3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem cross_cross (a b c : EuclideanSpace ℝ (Fin 3)) :
    cross3 (cross3 c a) (cross3 a b) = det3 a b c • a := by
  ext i
  fin_cases i <;> simp [cross3, det3, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

theorem cross_inner (a b c : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (cross3 c a) (cross3 a b) =
      inner ℝ a b * inner ℝ c a - ‖a‖ ^ 2 * inner ℝ b c := by
  simp [norm_sq, cross3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem gram_eq (a b c : EuclideanSpace ℝ (Fin 3)) :
    |det3 a b c| ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 * ‖c‖ ^ 2 +
      2 * inner ℝ a b * inner ℝ b c * inner ℝ c a -
      ‖a‖ ^ 2 * (inner ℝ b c) ^ 2 - ‖b‖ ^ 2 * (inner ℝ c a) ^ 2 -
      ‖c‖ ^ 2 * (inner ℝ a b) ^ 2 := by
  rw [sq_abs]
  simp [norm_sq, det3, cross3, PiLp.inner_apply, Fin.sum_univ_three]
  ring

theorem cross_ne {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3 a b c ≠ 0) :
    cross3 b c ≠ 0 := by
  intro hz
  apply h
  simp [det3, hz]

theorem sin_cross (x y : EuclideanSpace ℝ (Fin 3)) :
    Real.sin (InnerProductGeometry.angle x y) * (‖x‖ * ‖y‖) = ‖cross3 x y‖ := by
  rw [InnerProductGeometry.sin_angle_mul_norm_mul_norm,
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, ← pow_two,
    ← cross_sq, Real.sqrt_sq (norm_nonneg _)]

theorem trig (a b c : EuclideanSpace ℝ (Fin 3)) (h : det3 a b c ≠ 0) :
    Real.cos (InnerProductGeometry.angle (cross3 c a) (cross3 a b)) =
      (inner ℝ a b * inner ℝ c a - ‖a‖ ^ 2 * inner ℝ b c) /
        (‖cross3 c a‖ * ‖cross3 a b‖) ∧
    Real.sin (InnerProductGeometry.angle (cross3 c a) (cross3 a b)) =
      (|det3 a b c| * ‖a‖) / (‖cross3 c a‖ * ‖cross3 a b‖) := by
  constructor
  · rw [InnerProductGeometry.cos_angle, cross_inner]
  · apply (eq_div_iff (mul_ne_zero
      (norm_ne_zero_iff.mpr (cross_ne (by rwa [cyclic])))
      (norm_ne_zero_iff.mpr (cross_ne (by rwa [cyclic, cyclic]))))).2
    rw [sin_cross, cross_cross, norm_smul, Real.norm_eq_abs]

theorem angles_bound (x y z : EuclideanSpace ℝ (Fin 3)) :
    0 ≤ 2 * Real.pi - (InnerProductGeometry.angle y z +
      InnerProductGeometry.angle z x + InnerProductGeometry.angle x y) ∧
    2 * Real.pi - (InnerProductGeometry.angle y z +
      InnerProductGeometry.angle z x + InnerProductGeometry.angle x y) ≤ 2 * Real.pi := by
  have ht := InnerProductGeometry.angle_le_angle_add_angle y (-x) z
  rw [InnerProductGeometry.angle_neg_right, InnerProductGeometry.angle_neg_left,
    InnerProductGeometry.angle_comm y x, InnerProductGeometry.angle_comm x z] at ht
  constructor
  · linarith
  · have h1 := InnerProductGeometry.angle_nonneg y z
    have h2 := InnerProductGeometry.angle_nonneg z x
    have h3 := InnerProductGeometry.angle_nonneg x y
    linarith

theorem trig_inj {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 2 * Real.pi)
    (hy0 : 0 < y) (hy1 : y < 2 * Real.pi)
    (hc : Real.cos x = Real.cos y) (hs : Real.sin x = Real.sin y) : x = y := by
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp
    (Real.Angle.cos_sin_inj hc hs)
  have hlo : (-1 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hhi : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have hk0 : k = 0 := by
    have : (-1 : ℤ) < k := by exact_mod_cast hlo
    have : k < (1 : ℤ) := by exact_mod_cast hhi
    omega
  simp only [hk0, Int.cast_zero, mul_zero, sub_eq_zero] at hk
  exact hk

theorem arg_trig (D t : ℝ) (ht : 0 < t) :
    0 < 2 * Complex.arg ⟨D, t⟩ ∧ 2 * Complex.arg ⟨D, t⟩ < 2 * Real.pi ∧
    Real.cos (2 * Complex.arg ⟨D, t⟩) = (D ^ 2 - t ^ 2) / (D ^ 2 + t ^ 2) ∧
    Real.sin (2 * Complex.arg ⟨D, t⟩) = (2 * D * t) / (D ^ 2 + t ^ 2) := by
  let z : ℂ := ⟨D, t⟩
  have hz : z ≠ 0 := by
    intro he
    have := congrArg Complex.im he
    change t = 0 at this
    linarith
  have hn : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hsq : ‖z‖ ^ 2 = D ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [z]
    ring
  have ha : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr ht.le
  have hap : 0 < z.arg := by
    have hs := Complex.sin_arg z
    have hsp : 0 < Real.sin z.arg := by
      rw [hs]
      exact div_pos ht (norm_pos_iff.mpr hz)
    exact lt_of_le_of_ne ha (by intro he; rw [← he, Real.sin_zero] at hsp; linarith)
  have hal : z.arg < Real.pi := Complex.arg_lt_pi_iff.mpr (Or.inr ht.ne')
  refine ⟨by change 0 < 2 * z.arg; linarith,
    by change 2 * z.arg < 2 * Real.pi; linarith, ?_, ?_⟩
  · change Real.cos (2 * z.arg) = _
    rw [Real.cos_two_mul, Complex.cos_arg hz, ← hsq]
    change 2 * (D / ‖z‖) ^ 2 - 1 = (D ^ 2 - t ^ 2) / ‖z‖ ^ 2
    field_simp
    nlinarith [hsq]
  · change Real.sin (2 * z.arg) = _
    rw [Real.sin_two_mul, Complex.sin_arg, Complex.cos_arg hz, ← hsq]
    change 2 * (t / ‖z‖) * (D / ‖z‖) = (2 * D * t) / ‖z‖ ^ 2
    field_simp <;> ring

theorem sum_trig (α β γ u v w x y z sa sb sc t : ℝ)
    (hu : u ≠ 0) (hv : v ≠ 0) (hw : w ≠ 0)
    (ha : Real.cos α = x / (v * w) ∧ Real.sin α = t * sa / (v * w))
    (hb : Real.cos β = y / (w * u) ∧ Real.sin β = t * sb / (w * u))
    (hc : Real.cos γ = z / (u * v) ∧ Real.sin γ = t * sc / (u * v)) :
    Real.cos (2 * Real.pi - (α + β + γ)) =
      (x * y * z - t ^ 2 * (x * sb * sc + sa * y * sc + sa * sb * z)) /
        (u ^ 2 * v ^ 2 * w ^ 2) ∧
    Real.sin (2 * Real.pi - (α + β + γ)) =
      (t ^ 3 * sa * sb * sc - t * (x * y * sc + x * sb * z + sa * y * z)) /
        (u ^ 2 * v ^ 2 * w ^ 2) := by
  constructor
  · rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
    simp only [one_mul, zero_mul, add_zero, Real.cos_add, Real.sin_add,
      ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
    field_simp
    <;> ring
  · rw [Real.sin_sub, Real.cos_two_pi, Real.sin_two_pi]
    simp only [one_mul, zero_mul, zero_sub, Real.cos_add, Real.sin_add,
      ha.1, ha.2, hb.1, hb.2, hc.1, hc.2]
    field_simp
    <;> ring

theorem finish {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3 a b c ≠ 0) :
    2 * Real.pi - (InnerProductGeometry.angle (det3 a b c • cross3 c a) (det3 a b c • cross3 a b) +
        InnerProductGeometry.angle (det3 a b c • cross3 a b) (det3 a b c • cross3 b c) +
        InnerProductGeometry.angle (det3 a b c • cross3 b c) (det3 a b c • cross3 c a)) =
      2 * Complex.arg ⟨vosD a b c, |det3 a b c|⟩ := by
  simp only [InnerProductGeometry.angle_smul_smul h]
  let ab := inner ℝ a b
  let bc := inner ℝ b c
  let ca := inner ℝ c a
  let sa := ‖a‖
  let sb := ‖b‖
  let sc := ‖c‖
  let t := |det3 a b c|
  let u := ‖cross3 b c‖
  let v := ‖cross3 c a‖
  let w := ‖cross3 a b‖
  let x := ab * ca - sa ^ 2 * bc
  let y := bc * ab - sb ^ 2 * ca
  let z := ca * bc - sc ^ 2 * ab
  let D := sa * sb * sc + ab * sc + ca * sb + bc * sa
  have hD : vosD a b c = D := by
    dsimp [vosD, D, sa, sb, sc, ab, bc, ca]
    rw [real_inner_comm c a]
  have ht : 0 < t := abs_pos.mpr h
  have hb : det3 b c a ≠ 0 := by rwa [cyclic]
  have hc : det3 c a b ≠ 0 := by rwa [cyclic, cyclic]
  have hu : u ≠ 0 := norm_ne_zero_iff.mpr (cross_ne h)
  have hv : v ≠ 0 := norm_ne_zero_iff.mpr (cross_ne hb)
  have hw : w ≠ 0 := norm_ne_zero_iff.mpr (cross_ne hc)
  have ha := trig a b c h
  have hbb := trig b c a hb
  have hcc := trig c a b hc
  rw [cyclic a b c] at hbb
  rw [cyclic b c a, cyclic a b c] at hcc
  have hs := sum_trig
    (InnerProductGeometry.angle (cross3 c a) (cross3 a b))
    (InnerProductGeometry.angle (cross3 a b) (cross3 b c))
    (InnerProductGeometry.angle (cross3 b c) (cross3 c a))
    u v w x y z sa sb sc t hu hv hw ha hbb hcc
  have hg := gram_eq a b c
  have hr := vos_poly_re ab bc ca (sa ^ 2) (sb ^ 2) (sc ^ 2) sa sb sc t rfl rfl rfl hg
  have hi := vos_poly_im ab bc ca (sa ^ 2) (sb ^ 2) (sc ^ 2) sa sb sc t rfl rfl rfl hg
  have hu2 : u ^ 2 = sb ^ 2 * sc ^ 2 - bc ^ 2 := cross_sq b c
  have hv2 : v ^ 2 = sc ^ 2 * sa ^ 2 - ca ^ 2 := cross_sq c a
  have hw2 : w ^ 2 = sa ^ 2 * sb ^ 2 - ab ^ 2 := cross_sq a b
  change (x * y * z - t ^ 2 * (x * sb * sc + sa * y * sc + sa * sb * z)) *
    (D ^ 2 + t ^ 2) = _ at hr
  change (t ^ 3 * sa * sb * sc - t * (x * y * sc + x * sb * z + sa * y * z)) *
    (D ^ 2 + t ^ 2) = _ at hi
  rw [← hu2, ← hv2, ← hw2] at hr hi
  have hK : u ^ 2 * v ^ 2 * w ^ 2 ≠ 0 := by positivity
  have hDt : D ^ 2 + t ^ 2 ≠ 0 := ne_of_gt (by positivity)
  have hr' :
      (x * y * z - t ^ 2 * (x * sb * sc + sa * y * sc + sa * sb * z)) /
        (u ^ 2 * v ^ 2 * w ^ 2) = (D ^ 2 - t ^ 2) / (D ^ 2 + t ^ 2) := by
    apply (div_eq_div_iff hK hDt).2
    calc
      _ = w ^ 2 * u ^ 2 * v ^ 2 * (D ^ 2 - t ^ 2) := hr
      _ = _ := by ring
  have hi' :
      (t ^ 3 * sa * sb * sc - t * (x * y * sc + x * sb * z + sa * y * z)) /
        (u ^ 2 * v ^ 2 * w ^ 2) = (2 * D * t) / (D ^ 2 + t ^ 2) := by
    apply (div_eq_div_iff hK hDt).2
    calc
      _ = w ^ 2 * u ^ 2 * v ^ 2 * (2 * D * t) := hi
      _ = _ := by ring
  have hbnd := angles_bound (cross3 b c) (cross3 c a) (cross3 a b)
  have harg := arg_trig D t ht
  rw [hD]
  exact trig_inj hbnd.1 hbnd.2 harg.1 harg.2.1
    (hs.1.trans (hr'.trans harg.2.2.1.symm))
    (hs.2.trans (hi'.trans harg.2.2.2.symm))

end CodexW91076

/-- V7: the angle sum and the argument: `2π − Σ angles = 2 arg (D + i |det|)`. -/
theorem vos_angles {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3 a b c ≠ 0) :
    2 * Real.pi - (InnerProductGeometry.angle (det3 a b c • cross3 c a) (det3 a b c • cross3 a b) +
        InnerProductGeometry.angle (det3 a b c • cross3 a b) (det3 a b c • cross3 b c) +
        InnerProductGeometry.angle (det3 a b c • cross3 b c) (det3 a b c • cross3 c a)) =
      2 * Complex.arg ⟨vosD a b c, |det3 a b c|⟩ := by
  exact CodexW91076.finish h

/-- V8: **Van Oosterom–Strackee.** -/
theorem van_oosterom_strackee {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3 a b c ≠ 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (Subtype.val ⁻¹' (proj '' convexHull ℝ {a, b, c})) =
      ENNReal.ofReal (2 * Complex.arg ⟨vosD a b c, |det3 a b c|⟩) := by
  rw [proj_hull_eq h, girard (det3_normals h), vos_angles h]


/-- V9: the classical half-angle form: when `D > 0`, `Ω = 2 arctan (|det| / D)`. -/
theorem van_oosterom_strackee_arctan {a b c : EuclideanSpace ℝ (Fin 3)} (h : det3 a b c ≠ 0)
    (hD : 0 < vosD a b c) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (Subtype.val ⁻¹' (proj '' convexHull ℝ {a, b, c})) =
      ENNReal.ofReal (2 * Real.arctan (|det3 a b c| / vosD a b c)) := by
  rw [van_oosterom_strackee h]
  have harg : Complex.arg ⟨vosD a b c, |det3 a b c|⟩ =
      Real.arctan (|det3 a b c| / vosD a b c) := by
    have hlo : -(Real.pi / 2) < Complex.arg ⟨vosD a b c, |det3 a b c|⟩ :=
      Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hD)
    have hhi : Complex.arg ⟨vosD a b c, |det3 a b c|⟩ < Real.pi / 2 :=
      Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hD)
    simpa only [Complex.tan_arg] using (Real.arctan_tan hlo hhi).symm
  rw [harg]

/-- V10: example: the triangle `e₁ e₂ e₃` subtends an octant, `π / 2`. -/
theorem octant_triangle :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
        (Subtype.val ⁻¹' (proj '' convexHull ℝ
          {EuclideanSpace.single (0 : Fin 3) (1 : ℝ), EuclideanSpace.single 1 1,
            EuclideanSpace.single 2 1})) =
      ENNReal.ofReal (Real.pi / 2) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have hd : det3 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = 1 := by
    norm_num [det3, cross3, PiLp.inner_apply, Fin.sum_univ_three,
      PiLp.single_apply, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]
  have hD : vosD (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single 1 1) (EuclideanSpace.single 2 1) = 1 := by
    norm_num [vosD, PiLp.norm_single, PiLp.inner_apply, Fin.sum_univ_three,
      PiLp.single_apply, h01, h02, h12, Ne.symm h01, Ne.symm h02, Ne.symm h12]
  rw [van_oosterom_strackee_arctan (by rw [hd]; norm_num) (by rw [hD]; norm_num),
    hd, hD, abs_one, div_one, Real.arctan_one]
  congr 1
  ring

end SolidAngle

namespace SolidAngle.Simplex

open MeasureTheory

/-- The solid angle of the simplex with vertices `v` at the vertex `v i`. -/
noncomputable def solidAngle {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (i : Fin (d + 1)) : ℝ :=
  ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
    {u : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∃ t : ℝ, 0 < t ∧ v i + t • (u : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range v)}).toReal

/-- The minimum solid angle over the vertices. -/
noncomputable def minSolidAngle {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⨅ i, solidAngle v i

/-- The inradius: the largest radius of a closed ball contained in the simplex. -/
noncomputable def inradius {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {s : ℝ | ∃ c : EuclideanSpace ℝ (Fin d),
    Metric.closedBall c s ⊆ convexHull ℝ (Set.range v)}


end SolidAngle.Simplex

namespace SolidAngle.Simplex


open MeasureTheory Metric Set
open scoped Pointwise ENNReal RealInnerProductSpace



/-- The diagonal linear map of `ℝ^d` that scales coordinate `i0` by `a` and every other coordinate
by `b`. -/
noncomputable def scal {d : ℕ} (i0 : Fin d) (a b : ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin (Matrix.diagonal (fun i => if i = i0 then a else b))

theorem scal_apply {d : ℕ} (i0 : Fin d) (a b : ℝ) (z : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    scal i0 a b z i = (if i = i0 then a else b) * z i := by
  simp [scal, Matrix.toLpLin_apply, Matrix.mulVec_diagonal]

theorem det_scal {d : ℕ} (i0 : Fin d) (a b : ℝ) :
    LinearMap.det (scal i0 a b) = a * b ^ (d - 1) := by
  classical
  unfold scal
  rw [LinearMap.det_toLpLin, Matrix.det_diagonal]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
  simp only [if_pos rfl]
  congr 1
  calc
    ∏ i ∈ Finset.univ.erase i0, (if i = i0 then a else b) =
        ∏ i ∈ Finset.univ.erase i0, b := by
      apply Finset.prod_congr rfl
      intro i hi
      exact if_neg (Finset.mem_erase.mp hi).1
    _ = b ^ (d - 1) := by simp

theorem norm_scal_sq {d : ℕ} (i0 : Fin d) (a b : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    ‖scal i0 a b z‖ ^ 2 = a ^ 2 * z i0 ^ 2 + b ^ 2 * (‖z‖ ^ 2 - z i0 ^ 2) := by
  classical
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  have h (i : Fin d) :
      (scal i0 a b z i) ^ 2 =
        b ^ 2 * z i ^ 2 + (if i = i0 then (a ^ 2 - b ^ 2) * z i ^ 2 else 0) := by
    rw [scal_apply]
    by_cases hi : i = i0
    · simp only [hi, if_true]
      ring
    · simp only [hi, if_false, add_zero, mul_pow]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  simp only [← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  ring

theorem volume_preimage_scal {d : ℕ} (i0 : Fin d) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (s : Set (EuclideanSpace ℝ (Fin d))) :
    volume (scal i0 a b ⁻¹' s) = ENNReal.ofReal (a⁻¹ * b⁻¹ ^ (d - 1)) * volume s := by
  have hdet : 0 < LinearMap.det (scal i0 a b) := by
    rw [det_scal]
    exact mul_pos ha (pow_pos hb _)
  rw [Measure.addHaar_preimage_linearMap volume (ne_of_gt hdet) s]
  rw [abs_of_pos (inv_pos.mpr hdet), det_scal, mul_inv, inv_pow]

/-- A linear isometry of `ℝ^d` taking a unit vector `y` to the basis vector `e_{i0}`. -/
theorem exists_isometry_to_single {d : ℕ} (i0 : Fin d) (y : EuclideanSpace ℝ (Fin d))
    (hy : ‖y‖ = 1) :
    ∃ Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      Q y = EuclideanSpace.single i0 1 := by
  refine ⟨Submodule.reflection (ℝ ∙ (y - EuclideanSpace.single i0 1))ᗮ, ?_⟩
  apply Submodule.reflection_sub
  simpa only [PiLp.norm_single, norm_one] using hy

/-- If `Q y = e_{i0}` then the `i0`-th coordinate of `Q z` is `⟪z, y⟫`. -/
theorem isometry_apply_coord {d : ℕ} (i0 : Fin d) (y : EuclideanSpace ℝ (Fin d))
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hQ : Q y = EuclideanSpace.single i0 1) (z : EuclideanSpace ℝ (Fin d)) :
    Q z i0 = ⟪z, y⟫ := by
  simpa [hQ, EuclideanSpace.inner_single_right] using Q.inner_map_map z y

/-- A point `r • x` of the cone over the cap `{x : ‖x‖ = 1, dist x y < ρ}` (with `0 < r < 1`)
has axial coordinate `⟪r • x, y⟫` of square `< 1` and squared distance `< ρ²` from the axis. -/

theorem ellipsoid_subset_cone {d : ℕ} (i0 : Fin d) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ = 1)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hQ : Q y = EuclideanSpace.single i0 1) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    Q ⁻¹' ((fun v => v - (5 / 8 : ℝ) • EuclideanSpace.single i0 1) ⁻¹'
        (scal i0 8 (4 / ρ) ⁻¹' ball 0 1)) ⊆
      Ioo (0 : ℝ) 1 • ((↑) '' {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        dist (x : EuclideanSpace ℝ (Fin d)) y < ρ}) := by
  intro w hw
  let n : ℝ := ‖w‖
  let s : ℝ := Q w i0
  have hn0 : 0 ≤ n := norm_nonneg w
  have hsinner : s = ⟪w, y⟫ := isometry_apply_coord i0 y Q hQ w
  have hab : |s| ≤ n := by
    rw [hsinner]
    simpa [n, hy] using abs_real_inner_le_norm w y
  have hsn : s ≤ n := (abs_le.mp hab).2
  have hns : -n ≤ s := (abs_le.mp hab).1
  have hp0 : 0 ≤ n ^ 2 - s ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsn) (show 0 ≤ n + s by linarith only [hns])]
  let z := Q w - (5 / 8 : ℝ) • EuclideanSpace.single i0 1
  have hzcoord : z i0 = s - 5 / 8 := by
    simp [z, s, PiLp.sub_apply, PiLp.smul_apply]
  have hznorm : ‖z‖ ^ 2 = n ^ 2 + (5 / 8 : ℝ) ^ 2 - 2 * (5 / 8 : ℝ) * s := by
    dsimp [z]
    rw [norm_sub_sq_real, Q.norm_map, real_inner_smul_right]
    simp [norm_smul, EuclideanSpace.inner_single_right, n, s]
    <;> ring
  have hzperp : ‖z‖ ^ 2 - z i0 ^ 2 = n ^ 2 - s ^ 2 := by
    rw [hznorm, hzcoord]
    ring
  have hw' : ‖scal i0 8 (4 / ρ) z‖ < 1 := by
    simpa only [mem_preimage, mem_ball, dist_zero_right] using hw
  have hw2 : ‖scal i0 8 (4 / ρ) z‖ ^ 2 < 1 := by
    nlinarith only [hw', norm_nonneg (scal i0 8 (4 / ρ) z)]
  rw [norm_scal_sq, hzperp, hzcoord] at hw2
  have haxis : 64 * (s - 5 / 8) ^ 2 < 1 := by
    nlinarith only [hw2, mul_nonneg (sq_nonneg (4 / ρ)) hp0]
  have hslo : 1 / 2 < s := by
    nlinarith only [haxis, sq_nonneg (s - 1 / 2)]
  have hshi : s < 3 / 4 := by
    nlinarith only [haxis, sq_nonneg (s - 3 / 4)]
  have hr2 : 0 < ρ ^ 2 := sq_pos_of_pos hρ0
  have hperp : n ^ 2 - s ^ 2 < ρ ^ 2 / 16 := by
    have ht : (4 / ρ) ^ 2 * (n ^ 2 - s ^ 2) < 1 := by
      nlinarith only [hw2, sq_nonneg (s - 5 / 8)]
    have he : (4 / ρ) ^ 2 * (n ^ 2 - s ^ 2) =
        16 * (n ^ 2 - s ^ 2) / ρ ^ 2 := by
      ring
    rw [he] at ht
    have ht' := (div_lt_iff₀ hr2).mp ht
    linarith only [ht']
  have hnlo : 1 / 2 < n := lt_of_lt_of_le hslo hsn
  have hnpos : 0 < n := by linarith only [hnlo]
  have hnne : n ≠ 0 := ne_of_gt hnpos
  have hrle : ρ ^ 2 ≤ 1 := by nlinarith only [hρ0, hρ1]
  have hnhi : n < 1 := by
    have hs2 : s ^ 2 < 9 / 16 := by
      nlinarith only [mul_pos (sub_pos.mpr hshi) (show 0 < 3 / 4 + s by linarith only [hslo])]
    nlinarith only [hs2, hperp, hrle, hn0]
  have hgap : n - s ≤ n ^ 2 - s ^ 2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hsn) (show 0 ≤ n + s - 1 by linarith only [hnlo, hslo])]
  have hcap : 2 * (n - s) < ρ ^ 2 * n := by
    have hm := mul_pos hr2 (show 0 < n - 1 / 2 by linarith only [hnlo])
    nlinarith only [hm, hgap, hperp, hr2]
  have hxnorm : ‖n⁻¹ • w‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnpos)]
    change n⁻¹ * n = 1
    exact inv_mul_cancel₀ hnne
  have hdist : dist (n⁻¹ • w) y < ρ := by
    have he : dist (n⁻¹ • w) y ^ 2 = 2 - 2 * (n⁻¹ * s) := by
      rw [dist_eq_norm, norm_sub_sq_real, hxnorm, hy, real_inner_smul_left, ← hsinner]
      ring
    have he' : (dist (n⁻¹ • w) y ^ 2) * n = 2 * (n - s) := by
      rw [he]
      field_simp
      <;> ring
    have hd2 : dist (n⁻¹ • w) y ^ 2 < ρ ^ 2 := by
      apply (mul_lt_mul_iff_left₀ hnpos).mp
      nlinarith only [he', hcap]
    nlinarith only [hd2, hρ0, (show 0 ≤ dist (n⁻¹ • w) y from dist_nonneg)]
  apply Set.mem_smul.mpr
  refine ⟨n, ⟨hnpos, hnhi⟩, n⁻¹ • w, ?_, ?_⟩
  · exact ⟨⟨n⁻¹ • w, mem_sphere_zero_iff_norm.mpr hxnorm⟩, hdist, rfl⟩
  · rw [smul_smul, mul_inv_cancel₀ hnne, one_smul]

/-- The volume of a translated ellipsoid `c + scal⁻¹' (ball 0 1)`. -/
theorem volume_ellipsoid {d : ℕ} (i0 : Fin d) (c : EuclideanSpace ℝ (Fin d)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) :
    volume ((fun v => v - c) ⁻¹' (scal i0 a b ⁻¹' ball (0 : EuclideanSpace ℝ (Fin d)) 1)) =
      ENNReal.ofReal (a⁻¹ * b⁻¹ ^ (d - 1)) * volume (ball (0 : EuclideanSpace ℝ (Fin d)) 1) := by
  simp only [sub_eq_add_neg]
  rw [measure_preimage_add_right volume (-c)]
  exact volume_preimage_scal i0 ha hb (ball 0 1)

/-- **Cap lower bound with the sharp exponent `d - 1`**: for `0 < ρ ≤ 1` the cap of chordal radius
`ρ` has at least `(1/8) (ρ/4)^(d-1)` of the measure of the sphere. -/
theorem toSphere_cap_ge {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ = 1)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ENNReal.ofReal (1 / 8 * (ρ / 4) ^ (d - 1)) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        {x | dist (x : EuclideanSpace ℝ (Fin d)) y < ρ} := by
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨Q, hQ⟩ := exists_isometry_to_single i0 y hy
  have hC : MeasurableSet
      {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        dist (x : EuclideanSpace ℝ (Fin d)) y < ρ} :=
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).measurableSet
  have hA : MeasurableSet
      ((fun v => v - (5 / 8 : ℝ) • EuclideanSpace.single i0 1) ⁻¹'
        (scal i0 8 (4 / ρ) ⁻¹' (ball 0 1 : Set (EuclideanSpace ℝ (Fin d))))) :=
    (measurableSet_ball.preimage
      (scal i0 8 (4 / ρ)).continuous_of_finiteDimensional.measurable).preimage
        (continuous_id.sub continuous_const).measurable
  have hvol := volume_ellipsoid i0 ((5 / 8 : ℝ) • EuclideanSpace.single i0 1)
    (by norm_num : (0 : ℝ) < 8) (by positivity : (0 : ℝ) < 4 / ρ)
  rw [Measure.toSphere_apply' _ hC, Measure.toSphere_apply_univ]
  calc
    _ = (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
        (ENNReal.ofReal (1 / 8 * (ρ / 4) ^ (d - 1)) * volume
          (ball 0 1 : Set (EuclideanSpace ℝ (Fin d)))) := by ac_rfl
    _ = (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
        volume (Q ⁻¹' ((fun v => v - (5 / 8 : ℝ) • EuclideanSpace.single i0 1) ⁻¹'
          (scal i0 8 (4 / ρ) ⁻¹' ball 0 1))) := by
      rw [Q.measurePreserving.measure_preimage hA.nullMeasurableSet]
      simpa only [inv_div, one_div] using congrArg
        (fun t : ℝ≥0∞ => (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * t)
        hvol.symm
    _ ≤ _ :=
      mul_le_mul_right (measure_mono (ellipsoid_subset_cone i0 y hy Q hQ hρ0 hρ1)) _


/-- The simplex lies in its circumball. -/
theorem hull_subset_circumball {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) :
    convexHull ℝ (Set.range v) ⊆
      closedBall (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumcenter
        (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius := by
  apply convexHull_min _ (convex_closedBall _ _)
  rintro _ ⟨i, rfl⟩
  apply mem_closedBall.mpr
  exact le_of_eq (Affine.Simplex.dist_circumcenter_eq_circumradius
    (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d) i)

/-- A closed ball of radius `s ≥ 0` inside a closed ball of radius `R` has `s ≤ R`. -/
theorem radius_le_of_closedBall_subset {d : ℕ} (hd : 1 ≤ d) {x O : EuclideanSpace ℝ (Fin d)}
    {s R : ℝ} (hs : 0 ≤ s) (h : closedBall x s ⊆ closedBall O R) : s ≤ R := by
  let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ s
  have hu : ‖u‖ = s := by
    simp [u, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hs]
  have hp : dist (x + u) O ≤ R := by
    apply h
    simpa [mem_closedBall, dist_eq_norm, hu] using le_refl s
  have hq : dist (x - u) O ≤ R := by
    apply h
    simpa [mem_closedBall, dist_eq_norm, hu] using le_refl s
  have hpq : dist (x + u) (x - u) = 2 * s := by
    rw [dist_eq_norm]
    have he : x + u - (x - u) = (2 : ℝ) • u := by
      rw [two_smul]
      abel
    rw [he, norm_smul, hu]
    norm_num
  have ht := dist_triangle (x + u) O (x - u)
  rw [hpq, dist_comm O (x - u)] at ht
  linarith

/-- The circumradius of a `d`-simplex, `d ≥ 1`, is positive. -/
theorem circumradius_pos' {d : ℕ} (hd : 1 ≤ d) (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) :
    0 < (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius := by
  obtain ⟨n, rfl⟩ : ∃ n, d = n + 1 := ⟨d - 1, by omega⟩
  exact Affine.Simplex.circumradius_pos _

/-- The surface measure of the whole sphere is positive and finite. -/
theorem toSphere_univ_pos {d : ℕ} (hd : 1 ≤ d) :
    0 < ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal := by
  rw [Measure.toSphere_apply_univ, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  apply mul_pos
  · exact_mod_cast (show 0 < d by omega)
  · exact ENNReal.toReal_pos
      (ne_of_gt (measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin d)) one_pos))
      measure_ball_ne_top

/-- Key step: a ball of radius `s > 0` inside the simplex gives the lower bound at every vertex. -/
theorem solidAngle_ge_of_ball {d : ℕ} (hd : 1 ≤ d) (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i : Fin (d + 1)) {x : EuclideanSpace ℝ (Fin d)} {s : ℝ}
    (hs : 0 < s) (hball : closedBall x s ⊆ convexHull ℝ (Set.range v)) :
    1 / 8 * (s / (8 * (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius))
        ^ (d - 1) * ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal ≤
      solidAngle v i := by
  classical
  let R := (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius
  let O := (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumcenter
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let D := {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    ∃ t : ℝ, 0 < t ∧ v i + t • (u : EuclideanSpace ℝ (Fin d)) ∈
      convexHull ℝ (Set.range v)}
  have hcircb : closedBall x s ⊆ closedBall O R :=
    hball.trans (hull_subset_circumball v hv)
  have hsR : s ≤ R := radius_le_of_closedBall_subset hd hs.le hcircb
  have hR : 0 < R := hs.trans_le hsR
  have hc0 : 0 ≤ 1 / 8 * (s / (8 * R)) ^ (d - 1) := by positivity
  change 1 / 8 * (s / (8 * R)) ^ (d - 1) * (μ univ).toReal ≤ (μ D).toReal
  by_cases hxi : x = v i
  · have hD : D = univ := by
      apply Set.eq_univ_of_forall
      intro u
      refine ⟨s, hs, hball ?_⟩
      rw [hxi, mem_closedBall, dist_eq_norm]
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
      have hu : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 :=
        mem_sphere_zero_iff_norm.mp u.property
      rw [hu, mul_one]
    have hratio : s / (8 * R) ≤ 1 := by
      apply (div_le_iff₀ (by positivity : 0 < 8 * R)).2
      linarith
    have hp : (s / (8 * R)) ^ (d - 1) ≤ 1 :=
      pow_le_one₀ (by positivity) hratio
    have hc1 : 1 / 8 * (s / (8 * R)) ^ (d - 1) ≤ 1 := by linarith
    rw [hD]
    exact mul_le_of_le_one_left ENNReal.toReal_nonneg hc1
  · let L := ‖x - v i‖
    have hL : 0 < L := norm_pos_iff.mpr (sub_ne_zero.mpr hxi)
    let a := L⁻¹ • (x - v i)
    have ha : ‖a‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL)]
      exact inv_mul_cancel₀ hL.ne'
    have hLa : L • a = x - v i := by
      dsimp [a]
      rw [smul_smul, mul_inv_cancel₀ hL.ne', one_smul]
    have hxO : dist x O ≤ R := hcircb (mem_closedBall_self hs.le)
    have hiO : dist (v i) O ≤ R :=
      hull_subset_circumball v hv (subset_convexHull ℝ (range v) (mem_range_self i))
    have hLle : L ≤ 2 * R := by
      calc
        L = dist x (v i) := (dist_eq_norm x (v i)).symm
        _ ≤ dist x O + dist O (v i) := dist_triangle x O (v i)
        _ ≤ 2 * R := by rw [dist_comm O]; linarith
    let ρ := s / (2 * R)
    have hρ0 : 0 < ρ := by dsimp [ρ]; positivity
    have hρ1 : ρ ≤ 1 := by
      dsimp [ρ]
      apply (div_le_iff₀ (by positivity : 0 < 2 * R)).2
      linarith
    have hcap : {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        dist (u : EuclideanSpace ℝ (Fin d)) a < ρ} ⊆ D := by
      intro u hu
      refine ⟨L, hL, hball ?_⟩
      have he : v i + L • (u : EuclideanSpace ℝ (Fin d)) - x =
          L • ((u : EuclideanSpace ℝ (Fin d)) - a) := by
        rw [smul_sub, hLa]
        abel
      rw [mem_closedBall, dist_eq_norm, he, norm_smul,
        Real.norm_eq_abs, abs_of_pos hL]
      calc
        L * ‖(u : EuclideanSpace ℝ (Fin d)) - a‖ ≤ L * ρ :=
          mul_le_mul_of_nonneg_left (le_of_lt hu) hL.le
        _ ≤ (2 * R) * ρ := mul_le_mul_of_nonneg_right hLle hρ0.le
        _ = s := by dsimp [ρ]; field_simp
    have hm : ENNReal.ofReal (1 / 8 * (s / (8 * R)) ^ (d - 1)) * μ univ ≤ μ D := by
      have hb := toSphere_cap_ge hd a ha hρ0 hρ1
      have he : ρ / 4 = s / (8 * R) := by dsimp [ρ]; ring
      rw [he] at hb
      exact hb.trans (measure_mono hcap)
    have ht := ENNReal.toReal_mono (measure_ne_top μ D) hm
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc0] using ht

/-- Passing to the inradius. -/
theorem solidAngle_ge {d : ℕ} (hd : 2 ≤ d) (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (i : Fin (d + 1)) :
    1 / 8 * (inradius v /
        (8 * (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius))
        ^ (d - 1) * ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal ≤
      solidAngle v i := by
  let S : Set ℝ := {s | ∃ c : EuclideanSpace ℝ (Fin d),
    closedBall c s ⊆ convexHull ℝ (Set.range v)}
  let R := (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius
  have hR : 0 < R := circumradius_pos' (by omega) v hv
  have hzero : (0 : ℝ) ∈ S := by
    refine ⟨v i, ?_⟩
    rw [closedBall_zero]
    exact singleton_subset_iff.mpr (subset_convexHull ℝ (Set.range v) (mem_range_self i))
  have hne : S.Nonempty := ⟨0, hzero⟩
  have hb : BddAbove S := by
    refine ⟨R, ?_⟩
    intro s hs
    obtain ⟨c, hc⟩ := hs
    by_cases hs0 : 0 ≤ s
    · exact radius_le_of_closedBall_subset (by omega) hs0
        (hc.trans (hull_subset_circumball v hv))
    · exact le_trans (le_of_not_ge hs0) hR.le
  have hr : 0 ≤ inradius v := le_csSup hb hzero
  let f : ℝ → ℝ := fun s => 1 / 8 * (s / (8 * R)) ^ (d - 1) *
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal
  change f (inradius v) ≤ solidAngle v i
  by_cases hr0 : inradius v = 0
  · have hexp : d - 1 ≠ 0 := by omega
    simp only [hr0, f, zero_div, zero_pow hexp, mul_zero, zero_mul]
    exact ENNReal.toReal_nonneg
  have hrpos : 0 < inradius v := lt_of_le_of_ne hr (Ne.symm hr0)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hcl : inradius v ∈ closure (Ioo 0 (inradius v)) := by
    rw [closure_Ioo (ne_of_lt hrpos)]
    exact ⟨hr, le_rfl⟩
  apply ContinuousWithinAt.closure_le hcl hf.continuousWithinAt continuousWithinAt_const
  intro s hs
  obtain ⟨s', hs', hss'⟩ := exists_lt_of_lt_csSup hne hs.2
  obtain ⟨c, hc⟩ := hs'
  exact solidAngle_ge_of_ball (by omega) v hv i hs.1
    ((closedBall_subset_closedBall hss'.le).trans hc)


/-! ### The upper bound `σ_min ≤ C √ρ` -/

/-- The simplex as a Mathlib `Affine.Simplex`. -/
def smp {d : ℕ} (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v) :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
  ⟨v, hv⟩

/-- The height of vertex `j`, as the signed distance of the vertex to the opposite face. -/
noncomputable def hgt {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (j : Fin (d + 1)) : ℝ :=
  (smp v hv).signedInfDist j (v j)

/-- U0: heights are positive. -/
theorem hgt_pos {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (j : Fin (d + 1)) : 0 < hgt v hv j := by
  change 0 < (smp v hv).signedInfDist j ((smp v hv).points j)
  rw [(smp v hv).signedInfDist_apply_self]
  simpa only [Affine.Simplex.height, Affine.Simplex.altitudeFoot, dist_eq_norm_vsub]
    using (smp v hv).height_pos j

/-- U1: every point is an affine combination of the vertices (the simplex spans `ℝ^d`). -/
theorem exists_affine_coords {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (x : EuclideanSpace ℝ (Fin d)) :
    ∃ w : Fin (d + 1) → ℝ, ∑ j, w j = 1 ∧ x = Finset.univ.affineCombination ℝ v w := by
  have hspan : affineSpan ℝ (Set.range v) = ⊤ :=
    hv.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr (by
      simp [finrank_euclideanSpace_fin])
  apply eq_affineCombination_of_mem_affineSpan_of_fintype
  rw [hspan]
  trivial

/-- U2: the signed distances are the barycentric coordinates times the heights. -/
theorem signedInfDist_eq {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (x : EuclideanSpace ℝ (Fin d)) :
    x = Finset.univ.affineCombination ℝ v (fun j => (smp v hv).signedInfDist j x / hgt v hv j) ∧
      ∑ j, (smp v hv).signedInfDist j x / hgt v hv j = 1 := by
  obtain ⟨w, hw, hx⟩ := exists_affine_coords v hv x
  have he : (fun j => (smp v hv).signedInfDist j x / hgt v hv j) = w := by
    funext j
    apply (div_eq_iff (ne_of_gt (hgt_pos v hv j))).2
    have h := (smp v hv).signedInfDist_affineCombination j hw
    rw [← (smp v hv).signedInfDist_apply_self j] at h
    change (smp v hv).signedInfDist j (Finset.univ.affineCombination ℝ v w) =
      w j * hgt v hv j at h
    rw [← hx] at h
    exact h
  rw [he]
  exact ⟨hx, hw⟩

/-- U3: the simplex is where all signed distances are nonnegative. -/
theorem mem_hull_iff {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ convexHull ℝ (Set.range v) ↔ ∀ j, 0 ≤ (smp v hv).signedInfDist j x := by
  classical
  constructor
  · intro hx j
    have hc : Convex ℝ {y : EuclideanSpace ℝ (Fin d) |
        0 ≤ (smp v hv).signedInfDist j y} :=
      Convex.affine_preimage ((smp v hv).signedInfDist j).toAffineMap (convex_Ici 0)
    apply convexHull_min (s := Set.range v) ?_ hc hx
    rintro _ ⟨i, rfl⟩
    change 0 ≤ (smp v hv).signedInfDist j (v i)
    by_cases hi : i = j
    · subst i
      exact (hgt_pos v hv j).le
    · have hz : (smp v hv).signedInfDist j (v i) = 0 :=
        (smp v hv).signedInfDist_apply_of_ne hi
      rw [hz]
  · intro hx
    obtain ⟨he, hw⟩ := signedInfDist_eq v hv x
    rw [he]
    exact affineCombination_mem_convexHull
      (fun j _ => div_nonneg (hx j) (hgt_pos v hv j).le) hw

/-- U4: signed distances are 1-Lipschitz. -/
theorem signedInfDist_sub_le {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (j : Fin (d + 1)) (x y : EuclideanSpace ℝ (Fin d)) :
    |(smp v hv).signedInfDist j x - (smp v hv).signedInfDist j y| ≤ ‖x - y‖ := by
  simp only [Affine.Simplex.signedInfDist, AffineSubspace.signedInfDist_def,
    signedDist_triangle_left]
  calc
    _ ≤ dist y x := abs_signedDist_le_dist _ y x
    _ = ‖x - y‖ := by rw [dist_comm, dist_eq_norm]

/-- U5: the insphere lies in the simplex. -/
theorem incenter_ball_subset {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) :
    closedBall (smp v hv).incenter (smp v hv).inradius ⊆ convexHull ℝ (Set.range v) := by
  intro x hx
  apply (mem_hull_iff v hv x).mpr
  intro j
  have hxnorm : ‖x - (smp v hv).incenter‖ ≤ (smp v hv).inradius := by
    simpa only [mem_closedBall, dist_eq_norm] using hx
  have hdist := signedInfDist_sub_le v hv j x (smp v hv).incenter
  rw [(smp v hv).signedInfDist_incenter j] at hdist
  have hlo := (abs_le.mp hdist).1
  linarith

/-- U6: Mathlib's inradius is at most ours. -/
theorem inradius_le {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) : (smp v hv).inradius ≤ inradius v := by
  have hd : 1 ≤ d := Nat.pos_of_ne_zero (NeZero.ne d)
  let S : Set ℝ := {s | ∃ c : EuclideanSpace ℝ (Fin d),
    closedBall c s ⊆ convexHull ℝ (Set.range v)}
  have hb : BddAbove S := by
    refine ⟨(smp v hv).circumradius, ?_⟩
    intro s hs
    obtain ⟨c, hc⟩ := hs
    by_cases hs0 : 0 ≤ s
    · exact radius_le_of_closedBall_subset hd hs0
        (hc.trans (hull_subset_circumball v hv))
    · exact le_trans (le_of_not_ge hs0) (circumradius_pos' hd v hv).le
  exact le_csSup hb ⟨(smp v hv).incenter, incenter_ball_subset v hv⟩

/-- U7: a vertex far from the incenter. -/
theorem exists_far_vertex {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) :
    ∃ k, (∀ j, ‖v j - (smp v hv).incenter‖ ≤ ‖v k - (smp v hv).incenter‖) ∧
      (smp v hv).circumradius * (smp v hv).inradius ≤ ‖v k - (smp v hv).incenter‖ ^ 2 := by
  classical
  let I := (smp v hv).incenter
  let O := (smp v hv).circumcenter
  let r := (smp v hv).inradius
  let R := (smp v hv).circumradius
  have hr : 0 < r := (smp v hv).inradius_pos
  have hb : closedBall I r ⊆ closedBall O R :=
    (incenter_ball_subset v hv).trans (hull_subset_circumball v hv)
  have hrR : r ≤ R := radius_le_of_closedBall_subset
    (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) hr.le hb
  have hcent : ‖I - O‖ + r ≤ R := by
    by_cases hz : ‖I - O‖ = 0
    · simpa only [hz, zero_add] using hrR
    · have ha : 0 < ‖I - O‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hp : I + (r / ‖I - O‖) • (I - O) ∈ closedBall I r := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_eq_abs, abs_of_pos (div_pos hr ha), div_mul_cancel₀ _ hz]
      have hq := hb hp
      rw [mem_closedBall, dist_eq_norm] at hq
      have he : I + (r / ‖I - O‖) • (I - O) - O =
          (1 + r / ‖I - O‖) • (I - O) := by
        rw [add_smul, one_smul]
        abel
      rw [he, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < 1 + r / ‖I - O‖),
        add_mul, one_mul, div_mul_cancel₀ _ hz] at hq
      exact hq
  let w : Fin (d + 1) → ℝ := fun j => r / hgt v hv j
  have hw : ∀ j, 0 ≤ w j := fun j => (div_pos hr (hgt_pos v hv j)).le
  have hcoords := signedInfDist_eq v hv I
  have hdist : ∀ j, (smp v hv).signedInfDist j I = r :=
    fun j => (smp v hv).signedInfDist_incenter j
  simp only [hdist] at hcoords
  have hw1 : ∑ j, w j = 1 := hcoords.2
  have hvec : ∑ j, w j • v j = I := by
    rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcoords
    exact hcoords.1.symm
  have hvecO : ∑ j, w j • (v j - O) = I - O := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul,
      hvec]
  have hcirc (j : Fin (d + 1)) : ‖v j - O‖ = R :=
    (smp v hv).dist_circumcenter_eq_circumradius j
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
    (fun j => ‖v j - I‖) Finset.univ_nonempty
  have hk' : ∀ j, ‖v j - I‖ ≤ ‖v k - I‖ := fun j => hk j (Finset.mem_univ j)
  refine ⟨k, hk', ?_⟩
  have hpoint (j : Fin (d + 1)) :
      w j * ‖v j - I‖ ^ 2 = w j * (R ^ 2 + ‖I - O‖ ^ 2) -
        2 * inner ℝ (w j • (v j - O)) (I - O) := by
    have he : v j - I = (v j - O) - (I - O) := by abel
    rw [he, norm_sub_sq_real, hcirc, real_inner_smul_left]
    ring
  have hvar : ∑ j, w j * ‖v j - I‖ ^ 2 = R ^ 2 - ‖I - O‖ ^ 2 := by
    simp_rw [hpoint]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul,
      ← Finset.mul_sum, ← sum_inner, hvecO, real_inner_self_eq_norm_sq]
    ring
  have hmax : ∑ j, w j * ‖v j - I‖ ^ 2 ≤ ‖v k - I‖ ^ 2 := by
    calc
      _ ≤ ∑ j, w j * ‖v k - I‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        apply mul_le_mul_of_nonneg_left _ (hw j)
        simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg _) (hk' j)
      _ = _ := by rw [← Finset.sum_mul, hw1, one_mul]
  have hcent2 : ‖I - O‖ ^ 2 ≤ (R - r) ^ 2 := by
    simpa only [pow_two] using mul_self_le_mul_self (norm_nonneg (I - O))
      (show ‖I - O‖ ≤ R - r by linarith)
  change R * r ≤ ‖v k - I‖ ^ 2
  rw [hvar] at hmax
  nlinarith [mul_nonneg hr.le (sub_nonneg.mpr hrR)]

namespace CodexW52629

theorem normals {d : ℕ} [NeZero d]
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (j : Fin (d + 1)) :
    ∃ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 ∧
      ∀ x y, (smp v hv).signedInfDist j x - (smp v hv).signedInfDist j y =
        inner ℝ (x - y) n := by
  let S := affineSpan ℝ ((smp v hv).points '' {j}ᶜ)
  let z := v j -ᵥ EuclideanGeometry.orthogonalProjection S (v j)
  have hz : z ≠ 0 := by
    have hp := hgt_pos v hv j
    have he : hgt v hv j = ‖z‖ := by
      exact AffineSubspace.signedInfDist_apply_self S (v j)
    rw [he] at hp
    exact norm_pos_iff.mp hp
  refine ⟨NormedSpace.normalize z, NormedSpace.norm_normalize hz, ?_⟩
  intro x y
  change ⟪NormedSpace.normalize z, x -ᵥ (Classical.ofNonempty : S)⟫ -
    ⟪NormedSpace.normalize z, y -ᵥ (Classical.ofNonempty : S)⟫ = _
  rw [← inner_sub_right, vsub_sub_vsub_cancel_right, real_inner_comm]
  rfl

theorem coords {d : ℕ} [NeZero d]
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (k : Fin (d + 1)) (x : EuclideanSpace ℝ (Fin d)) :
    x - v k = ∑ j ∈ Finset.univ.erase k,
      ((smp v hv).signedInfDist j x / hgt v hv j) • (v j - v k) := by
  classical
  obtain ⟨hx, hw⟩ := signedInfDist_eq v hv x
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw] at hx
  have he : x - v k = ∑ j, ((smp v hv).signedInfDist j x / hgt v hv j) •
      (v j - v k) := by
    rw [Finset.sum_congr rfl (fun j _ => smul_sub _ _ _), Finset.sum_sub_distrib,
      ← Finset.sum_smul, hw, one_smul, ← hx]
  rw [he]
  rw [Finset.sum_erase_eq_sub (Finset.mem_univ k)]
  simp

end CodexW52629

/-- U8: at the vertex farthest from the incenter, every direction into the simplex lies in a thin
slab `0 ≤ ⟪u, n⟫ ≤ d (r/L) ‖u‖` around a hyperplane through the vertex. -/
theorem cone_slab {d : ℕ} [NeZero d] (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) (k : Fin (d + 1))
    (hk : ∀ j, ‖v j - (smp v hv).incenter‖ ≤ ‖v k - (smp v hv).incenter‖) :
    ∃ n : EuclideanSpace ℝ (Fin d), ‖n‖ = 1 ∧
      ∀ u : EuclideanSpace ℝ (Fin d), (∃ t : ℝ, 0 < t ∧ v k + t • u ∈ convexHull ℝ (Set.range v)) →
        0 ≤ inner ℝ u n ∧ inner ℝ u n ≤
          d * ((smp v hv).inradius / ‖v k - (smp v hv).incenter‖) * ‖u‖ := by
  classical
  choose n hn hD using CodexW52629.normals v hv
  let I := (smp v hv).incenter
  let r := (smp v hv).inradius
  let a := I - v k
  let L := ‖a‖
  let F := Finset.univ.erase k
  let C := fun j => inner ℝ (v j - v k) a / hgt v hv j
  have hr : 0 < r := (smp v hv).inradius_pos
  have hd : 0 < d := NeZero.pos d
  have hcard : F.card = d := by simp [F]
  have hF : F.Nonempty := Finset.card_pos.mp (by omega)
  have hzero (j : Fin (d + 1)) (hj : j ∈ F) :
      (smp v hv).signedInfDist j (v k) = 0 := by
    exact (smp v hv).signedInfDist_apply_of_ne
      (Ne.symm (Finset.mem_erase.mp hj).1)
  have ha (j : Fin (d + 1)) (hj : j ∈ F) : inner ℝ a (n j) = r := by
    have h := hD j I (v k)
    rw [hzero j hj] at h
    simpa [I, r, a, Affine.Simplex.signedInfDist_incenter] using h.symm
  have hL : 0 < L := by
    obtain ⟨j, hj⟩ := hF
    have h := ha j hj
    apply norm_pos_iff.mpr
    intro hz
    rw [hz, inner_zero_left] at h
    exact hr.ne' h.symm
  have hrev : ‖v k - I‖ = L := by
    exact norm_sub_rev _ _
  have hrepr (u : EuclideanSpace ℝ (Fin d)) :
      u = ∑ j ∈ F, (inner ℝ u (n j) / hgt v hv j) • (v j - v k) := by
    have h := CodexW52629.coords v hv k (v k + u)
    simp only [add_sub_cancel_left] at h
    conv_lhs => rw [h]
    apply Finset.sum_congr rfl
    intro j hj
    have he := hD j (v k + u) (v k)
    rw [hzero j hj, sub_zero, add_sub_cancel_left] at he
    rw [he]
  have hpair (u : EuclideanSpace ℝ (Fin d)) :
      inner ℝ u a = ∑ j ∈ F, inner ℝ u (n j) * C j := by
    conv_lhs => rw [hrepr u]
    rw [sum_inner]
    apply Finset.sum_congr rfl
    intro j hj
    rw [real_inner_smul_left]
    dsimp [C]
    ring
  have hsum : L ^ 2 = r * ∑ j ∈ F, C j := by
    have h := hpair a
    rw [real_inner_self_eq_norm_sq] at h
    change L ^ 2 = _ at h
    rw [h, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    rw [ha j hj]
  have hC (j : Fin (d + 1)) : 0 ≤ C j := by
    apply div_nonneg _ (hgt_pos v hv j).le
    have h := hk j
    change ‖v j - I‖ ≤ ‖v k - I‖ at h
    rw [hrev] at h
    have hs : ‖v j - I‖ ^ 2 ≤ L ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h 2
    have he : v j - I = (v j - v k) - a := by dsimp [a]; abel
    rw [he, norm_sub_sq_real] at hs
    change ‖v j - v k‖ ^ 2 - 2 * inner ℝ (v j - v k) a + L ^ 2 ≤ L ^ 2 at hs
    nlinarith only [hs, sq_nonneg ‖v j - v k‖]
  obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image F C hF
  have hbound : L ^ 2 ≤ (d : ℝ) * r * C j := by
    have hs : (∑ i ∈ F, C i) ≤ (d : ℝ) * C j := by
      calc
        _ ≤ ∑ i ∈ F, C j := Finset.sum_le_sum hmax
        _ = _ := by simp [hcard]
    rw [hsum]
    nlinarith only [mul_le_mul_of_nonneg_left hs hr.le]
  refine ⟨n j, hn j, ?_⟩
  intro u hu
  obtain ⟨t, ht, htu⟩ := hu
  have hnonneg (i : Fin (d + 1)) (hi : i ∈ F) : 0 ≤ inner ℝ u (n i) := by
    have hx := (mem_hull_iff v hv (v k + t • u)).mp htu i
    have he := hD i (v k + t • u) (v k)
    rw [hzero i hi, sub_zero, add_sub_cancel_left, real_inner_smul_left] at he
    rw [he] at hx
    exact nonneg_of_mul_nonneg_right hx ht
  refine ⟨hnonneg j hj, ?_⟩
  have hterm : inner ℝ u (n j) * C j ≤ inner ℝ u a := by
    rw [hpair]
    exact Finset.single_le_sum (fun i hi => mul_nonneg (hnonneg i hi) (hC i)) hj
  have hcs : inner ℝ u a ≤ ‖u‖ * L := real_inner_le_norm _ _
  have hdr : 0 ≤ (d : ℝ) * r := mul_nonneg (Nat.cast_nonneg _) hr.le
  have hprod : inner ℝ u (n j) * L ^ 2 ≤ (d : ℝ) * r * (‖u‖ * L) := by
    calc
      _ ≤ inner ℝ u (n j) * ((d : ℝ) * r * C j) :=
        mul_le_mul_of_nonneg_left hbound (hnonneg j hj)
      _ = (d : ℝ) * r * (inner ℝ u (n j) * C j) := by ring
      _ ≤ (d : ℝ) * r * (‖u‖ * L) :=
        mul_le_mul_of_nonneg_left (hterm.trans hcs) hdr
  change inner ℝ u (n j) ≤ (d : ℝ) * (r / ‖v k - I‖) * ‖u‖
  rw [hrev]
  apply (mul_le_mul_iff_left₀ hL).mp
  have he : (d : ℝ) * (r / L) * ‖u‖ * L = (d : ℝ) * r * ‖u‖ := by
    field_simp
  rw [he]
  apply (mul_le_mul_iff_left₀ hL).mp
  nlinarith only [hprod]


/-- U9: the surface measure of a slab of the sphere. -/
theorem toSphere_slab_le {d : ℕ} (hd : 1 ≤ d) (n : EuclideanSpace ℝ (Fin d)) (hn : ‖n‖ = 1)
    {w : ℝ} (hw : 0 ≤ w) :
    ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
      {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        0 ≤ inner ℝ (u : EuclideanSpace ℝ (Fin d)) n ∧
          inner ℝ (u : EuclideanSpace ℝ (Fin d)) n ≤ w}).toReal ≤ d * 2 ^ (d - 1) * w := by
  classical
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨Q, hQ⟩ := exists_isometry_to_single i0 n hn
  let S : Set (sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    {u | 0 ≤ inner ℝ (u : EuclideanSpace ℝ (Fin d)) n ∧
      inner ℝ (u : EuclideanSpace ℝ (Fin d)) n ≤ w}
  let a : Fin d → ℝ := fun i => if i = i0 then 0 else -1
  let b : Fin d → ℝ := fun i => if i = i0 then w else 1
  have hS : MeasurableSet S := by
    have hf : Continuous (fun u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 =>
        inner ℝ (u : EuclideanSpace ℝ (Fin d)) n) :=
      continuous_subtype_val.inner continuous_const
    exact ((isClosed_le continuous_const hf).inter
      (isClosed_le hf continuous_const)).measurableSet
  have hsub : Ioo (0 : ℝ) 1 • (Subtype.val '' S) ⊆
      (fun z : EuclideanSpace ℝ (Fin d) => WithLp.ofLp (Q z)) ⁻¹' Icc a b := by
    intro z hz
    obtain ⟨r, hr, x, hx, rfl⟩ := Set.mem_smul.mp hz
    obtain ⟨u, hu, rfl⟩ := hx
    have hu0 : 0 ≤ inner ℝ (u : EuclideanSpace ℝ (Fin d)) n := hu.1
    have huw : inner ℝ (u : EuclideanSpace ℝ (Fin d)) n ≤ w := hu.2
    have hun : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp u.property
    have hnorm : ‖Q (r • (u : EuclideanSpace ℝ (Fin d)))‖ ≤ 1 := by
      rw [Q.norm_map, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1, hun, mul_one]
      exact hr.2.le
    have hcoord : Q (r • (u : EuclideanSpace ℝ (Fin d))) i0 =
        r * inner ℝ (u : EuclideanSpace ℝ (Fin d)) n := by
      rw [isometry_apply_coord i0 n Q hQ, real_inner_smul_left]
    have haxis : 0 ≤ Q (r • (u : EuclideanSpace ℝ (Fin d))) i0 ∧
        Q (r • (u : EuclideanSpace ℝ (Fin d))) i0 ≤ w := by
      rw [hcoord]
      exact ⟨mul_nonneg hr.1.le hu0,
        (mul_le_mul_of_nonneg_left huw hr.1.le).trans
          (mul_le_of_le_one_left hw hr.2.le)⟩
    have hcoords (i : Fin d) :
        -1 ≤ Q (r • (u : EuclideanSpace ℝ (Fin d))) i ∧
          Q (r • (u : EuclideanSpace ℝ (Fin d))) i ≤ 1 := by
      apply abs_le.mp
      exact (PiLp.norm_apply_le _ i).trans hnorm
    change a ≤ WithLp.ofLp (Q (r • (u : EuclideanSpace ℝ (Fin d)))) ∧
      WithLp.ofLp (Q (r • (u : EuclideanSpace ℝ (Fin d)))) ≤ b
    constructor
    · intro i
      by_cases hi : i = i0
      · subst i
        simpa [a] using haxis.1
      · simpa [a, hi] using (hcoords i).1
    · intro i
      by_cases hi : i = i0
      · subst i
        simpa [b] using haxis.2
      · simpa [b, hi] using (hcoords i).2
  have hvol : volume (Ioo (0 : ℝ) 1 • (Subtype.val '' S)) ≤ volume (Icc a b) := by
    have hp := (PiLp.volume_preserving_ofLp (Fin d)).comp Q.measurePreserving
    exact (measure_mono hsub).trans_eq
      (hp.measure_preimage measurableSet_Icc.nullMeasurableSet)
  have hab : a ≤ b := by
    intro i
    by_cases hi : i = i0
    · simpa [a, b, hi] using hw
    · simp [a, b, hi]
  have hbox : (volume (Icc a b)).toReal = w * 2 ^ (d - 1) := by
    rw [Real.volume_Icc_pi_toReal hab]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i0)]
    simp only [a, b, if_pos rfl, sub_zero]
    congr 1
    calc
      ∏ i ∈ Finset.univ.erase i0,
          ((if i = i0 then w else 1) - (if i = i0 then 0 else -1)) =
          ∏ i ∈ Finset.univ.erase i0, (2 : ℝ) := by
        apply Finset.prod_congr rfl
        intro i hi
        norm_num [(Finset.mem_erase.mp hi).1]
      _ = 2 ^ (d - 1) := by simp
  have hreal : (volume (Ioo (0 : ℝ) 1 • (Subtype.val '' S))).toReal ≤
      w * 2 ^ (d - 1) := by
    rw [← hbox]
    exact ENNReal.toReal_mono isCompact_Icc.measure_ne_top hvol
  change ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere S).toReal ≤ _
  rw [Measure.toSphere_apply' _ hS, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_natCast]
  calc
    (d : ℝ) * (volume (Ioo (0 : ℝ) 1 • (Subtype.val '' S))).toReal ≤
        d * (w * 2 ^ (d - 1)) := mul_le_mul_of_nonneg_left hreal (Nat.cast_nonneg d)
    _ = d * 2 ^ (d - 1) * w := by ring

/-- U10: the upper bound. -/
theorem minSolidAngle_le {d : ℕ} (hd : 2 ≤ d) (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) :
    minSolidAngle v ≤ (d * 2 ^ (d - 1) * d) * Real.sqrt (inradius v /
      (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) := by
  haveI : NeZero d := ⟨by omega⟩
  let r := (smp v hv).inradius
  let R := (smp v hv).circumradius
  have hr : 0 < r := (smp v hv).inradius_pos
  have hR : 0 < R := circumradius_pos' (by omega) v hv
  obtain ⟨k, hk, hfar⟩ := exists_far_vertex v hv
  let L := ‖v k - (smp v hv).incenter‖
  have hfar' : R * r ≤ L ^ 2 := hfar
  have hL0 : 0 ≤ L := norm_nonneg _
  have hL : 0 < L := by
    have hprod : 0 < R * r := mul_pos hR hr
    nlinarith
  have hsq : (r / L) ^ 2 ≤ r / R := by
    rw [div_pow]
    apply (div_le_div_iff₀ (sq_pos_of_pos hL) hR).2
    nlinarith only [mul_le_mul_of_nonneg_left hfar' hr.le]
  have hroot : r / L ≤ Real.sqrt (inradius v / R) :=
    (Real.le_sqrt_of_sq_le hsq).trans
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (inradius_le v hv) hR.le))
  obtain ⟨n, hn, hcone⟩ := cone_slab v hv k hk
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let D := {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    ∃ t : ℝ, 0 < t ∧ v k + t • (u : EuclideanSpace ℝ (Fin d)) ∈
      convexHull ℝ (Set.range v)}
  let S := {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    0 ≤ inner ℝ (u : EuclideanSpace ℝ (Fin d)) n ∧
      inner ℝ (u : EuclideanSpace ℝ (Fin d)) n ≤ (d : ℝ) * (r / L)}
  have hsub : D ⊆ S := by
    intro u hu
    have hc := hcone (u : EuclideanSpace ℝ (Fin d)) hu
    have hu1 : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp u.property
    simpa only [S, Set.mem_ofPred_eq, r, L, hu1, mul_one] using hc
  have hangle : solidAngle v k ≤ (d : ℝ) * 2 ^ (d - 1) * ((d : ℝ) * (r / L)) := by
    calc
      solidAngle v k = (μ D).toReal := rfl
      _ ≤ (μ S).toReal := ENNReal.toReal_mono (measure_ne_top μ S) (measure_mono hsub)
      _ ≤ _ := toSphere_slab_le (by omega) n hn (by positivity)
  have hb : BddBelow (Set.range (solidAngle v)) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ENNReal.toReal_nonneg
  calc
    minSolidAngle v ≤ solidAngle v k := ciInf_le hb k
    _ ≤ (d : ℝ) * 2 ^ (d - 1) * ((d : ℝ) * (r / L)) := hangle
    _ = ((d : ℝ) * 2 ^ (d - 1) * d) * (r / L) := by ring
    _ ≤ ((d : ℝ) * 2 ^ (d - 1) * d) * Real.sqrt (inradius v / R) :=
      mul_le_mul_of_nonneg_left hroot (by positivity)


/-- **Minimum solid angle of a simplex** (mo-89807): `c_d (r/R)^(d−1) ≤ σ_min ≤ C_d √(r/R)` in every
dimension `d ≥ 2`. -/
theorem minSolidAngle_bounds : ∀ d : ℕ, 2 ≤ d → ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v),
      c * (inradius v /
          (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) ^ (d - 1) ≤
        minSolidAngle v ∧
      minSolidAngle v ≤ C * Real.sqrt (inradius v /
          (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) := by
  intro d hd
  refine ⟨1 / 8 * (1 / 8) ^ (d - 1) *
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal,
    d * 2 ^ (d - 1) * d, ?_, by positivity, ?_⟩
  · have := toSphere_univ_pos (d := d) (by omega)
    positivity
  · intro v hv
    refine ⟨?_, minSolidAngle_le hd v hv⟩
    refine le_ciInf (fun i => ?_)
    have h := solidAngle_ge hd v hv i
    calc 1 / 8 * (1 / 8) ^ (d - 1) *
          ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal *
          (inradius v / (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius)
            ^ (d - 1)
        = 1 / 8 * (inradius v /
            (8 * (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius))
            ^ (d - 1) * ((volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ).toReal := by
          rw [mul_comm 8, ← div_div, div_pow, div_pow, div_pow]
          ring
      _ ≤ solidAngle v i := h


/-! ### Sharpness of the exponents `d − 1` and `1/2`

The corner pyramids `cpyr d h` (vertices `e_j` for `j < d − 1`, the origin, and the apex
`(1/(2(d−1)), …, 1/(2(d−1)), h)`) show that neither exponent of `minSolidAngle_bounds` can be improved:
tall pyramids (`h → ∞`) have `ρ ≳ 1/h` and an apex solid angle `≲ h^(−(d−1))` (`lower_exponent_sharp`), flat ones
(`h → 0`) have `ρ ≲ h²` and every vertex solid angle `≳ h` (`upper_exponent_sharp`). The cap upper bound with the sharp
exponent (`toSphere_cap_le`, `cone_subset`, `cone_point_bounds`) comes first. -/

theorem cone_point_bounds {d : ℕ} (y x : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ = 1)
    (hx : ‖x‖ = 1) {ρ r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hxy : dist x y < ρ) :
    ⟪r • x, y⟫ ^ 2 < 1 ∧ ‖r • x‖ ^ 2 - ⟪r • x, y⟫ ^ 2 < ρ ^ 2 := by
  have hab : |⟪x, y⟫| ≤ 1 := by
    simpa [hx, hy] using abs_real_inner_le_norm x y
  have ha := abs_le.mp hab
  have ha2 : ⟪x, y⟫ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha.2)
      (show 0 ≤ 1 + ⟪x, y⟫ by linarith)]
  have hr2 : r ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hr1) (show 0 < 1 + r by linarith)]
  have hnr : ‖r • x‖ = r := by
    simp [norm_smul, hx, Real.norm_eq_abs, abs_of_pos hr0]
  have hd : dist x y ^ 2 < ρ ^ 2 := by
    have hn : 0 ≤ dist x y := dist_nonneg
    nlinarith [mul_pos (sub_pos.mpr hxy) (show 0 < ρ + dist x y by linarith)]
  have he : dist x y ^ 2 = 2 - 2 * ⟪x, y⟫ := by
    rw [dist_eq_norm, norm_sub_sq_real, hx, hy]
    ring
  rw [real_inner_smul_left, hnr]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left ha2 (sq_nonneg r)]
  · have hs := mul_nonneg (sub_nonneg.mpr hr2.le) (sub_nonneg.mpr ha2)
    nlinarith [sq_nonneg (1 - ⟪x, y⟫)]

/-- The cone `Ioo 0 1 • cap` over the cap of chordal radius `ρ` around the unit vector `y` lies,
after the isometry `Q` (with `Q y = e_{i0}`), in the ellipsoid with semi-axes `√2` (along
`e_{i0}`) and `√2 ρ` (across). -/
theorem cone_subset {d : ℕ} (i0 : Fin d) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ = 1)
    (Q : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d))
    (hQ : Q y = EuclideanSpace.single i0 1) {ρ : ℝ} (hρ : 0 < ρ) :
    Ioo (0 : ℝ) 1 • ((↑) '' {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        dist (x : EuclideanSpace ℝ (Fin d)) y < ρ}) ⊆
      Q ⁻¹' (scal i0 (1 / √2) (1 / (√2 * ρ)) ⁻¹' ball 0 1) := by
  intro z hz
  rcases Set.mem_smul.mp hz with ⟨r, hr, x, hx, rfl⟩
  rcases hx with ⟨x, hx, rfl⟩
  have hxn : ‖(x : EuclideanSpace ℝ (Fin d))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp x.property
  obtain ⟨hax, hperp⟩ := cone_point_bounds y x hy hxn hr.1 hr.2 hx
  change ‖scal i0 (1 / √2) (1 / (√2 * ρ)) (Q (r • (x : EuclideanSpace ℝ (Fin d)))) - 0‖ < 1
  rw [sub_zero]
  have ha : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hb : (1 / (√2 * ρ) : ℝ) ^ 2 = 1 / (2 * ρ ^ 2) := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hp : 0 < 2 * ρ ^ 2 := by positivity
  have hax' := mul_lt_mul_of_pos_left hax (by norm_num : (0 : ℝ) < 1 / 2)
  have hperp' := mul_lt_mul_of_pos_left hperp (one_div_pos.mpr hp)
  have hc : (1 / (2 * ρ ^ 2)) * ρ ^ 2 = (1 / 2 : ℝ) := by
    field_simp
  have hs : ‖scal i0 (1 / √2) (1 / (√2 * ρ))
      (Q (r • (x : EuclideanSpace ℝ (Fin d))))‖ ^ 2 < 1 := by
    rw [norm_scal_sq, isometry_apply_coord i0 y Q hQ, Q.norm_map, ha, hb]
    rw [hc] at hperp'
    linarith
  nlinarith [norm_nonneg (scal i0 (1 / √2) (1 / (√2 * ρ))
    (Q (r • (x : EuclideanSpace ℝ (Fin d)))))]

/-- **Cap bound.** The surface measure of the cap of chordal radius `ρ` around a unit vector is at
most `√2 (√2 ρ)^(d-1)` times the measure of the whole sphere. -/
theorem toSphere_cap_le {d : ℕ} (hd : 1 ≤ d) (y : EuclideanSpace ℝ (Fin d)) (hy : ‖y‖ = 1)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
        {x | dist (x : EuclideanSpace ℝ (Fin d)) y < ρ} ≤
      ENNReal.ofReal (√2 * (√2 * ρ) ^ (d - 1)) *
        (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere univ := by
  let i0 : Fin d := ⟨0, hd⟩
  obtain ⟨Q, hQ⟩ := exists_isometry_to_single i0 y hy
  have hC : MeasurableSet
      {x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        dist (x : EuclideanSpace ℝ (Fin d)) y < ρ} :=
    (isOpen_lt (continuous_subtype_val.dist continuous_const) continuous_const).measurableSet
  have hA : MeasurableSet
      (scal i0 (1 / √2) (1 / (√2 * ρ)) ⁻¹'
        (ball 0 1 : Set (EuclideanSpace ℝ (Fin d)))) :=
    measurableSet_ball.preimage
      (scal i0 (1 / √2) (1 / (√2 * ρ))).continuous_of_finiteDimensional.measurable
  have ha : 0 < (1 : ℝ) / √2 := by positivity
  have hb : 0 < (1 : ℝ) / (√2 * ρ) := by positivity
  have hvol := volume_preimage_scal i0 ha hb
    (ball 0 1 : Set (EuclideanSpace ℝ (Fin d)))
  simp only [one_div, inv_inv] at hvol
  rw [Measure.toSphere_apply' _ hC, Measure.toSphere_apply_univ]
  calc
    _ ≤ (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
        volume (Q ⁻¹' (scal i0 (1 / √2) (1 / (√2 * ρ)) ⁻¹' ball 0 1)) :=
      mul_le_mul_right (measure_mono (cone_subset i0 y hy Q hQ hρ)) _
    _ = (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) *
        (ENNReal.ofReal (√2 * (√2 * ρ) ^ (d - 1)) * volume
          (ball 0 1 : Set (EuclideanSpace ℝ (Fin d)))) := by
      rw [Q.measurePreserving.measure_preimage hA.nullMeasurableSet]
      simpa only [one_div] using congrArg
        (fun t : ℝ≥0∞ => (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ≥0∞) * t) hvol
    _ = _ := by ac_rfl


/-- The corner pyramid of height `h`. -/
noncomputable def cpyr (d : ℕ) (h : ℝ) (i : Fin (d + 1)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun j : Fin d =>
    if (i : ℕ) = d then (if (j : ℕ) + 1 = d then h else 1 / (2 * ((d : ℝ) - 1)))
    else if (i : ℕ) = (j : ℕ) ∧ (j : ℕ) + 1 < d then 1 else 0)

/-- Q1: the corner pyramid is a simplex. -/
theorem cpyr_ai {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : h ≠ 0) : AffineIndependent ℝ (cpyr d h) := by
  classical
  rw [affineIndependent_iff_of_fintype]
  intro w hw hv
  have hv' : ∑ i, w i • cpyr d h i = 0 := by
    simpa only [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ w
      (cpyr d h) hw 0, Finset.weightedVSubOfPoint_apply, vsub_eq_sub, sub_zero] using hv
  have hc (j : Fin d) : ∑ i, w i * cpyr d h i j = 0 := by
    have he := congrArg (fun x : EuclideanSpace ℝ (Fin d) => x j) hv'
    change (WithLp.ofLp (∑ i, w i • cpyr d h i)) j = 0 at he
    simpa only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul,
      Pi.smul_apply, smul_eq_mul] using he
  let a : Fin (d + 1) := Fin.last d
  let z : Fin (d + 1) := ⟨d - 1, by omega⟩
  let k : Fin d := ⟨d - 1, by omega⟩
  have ha : w a = 0 := by
    have hk := hc k
    have he : (∑ i, w i * cpyr d h i k) = w a * h := by
      rw [Finset.sum_eq_single a]
      · simp [cpyr, a, k, show d - 1 + 1 = d by omega]
      · intro i hi hia
        have hi' : (i : ℕ) ≠ d := by
          intro heq
          apply hia
          apply Fin.ext
          exact heq
        simp [cpyr, hi', k, show ¬ d - 1 + 1 < d by omega]
      · simp
    rw [he] at hk
    exact (mul_eq_zero.mp hk).resolve_right hh
  have hb (i : Fin (d + 1)) (hi : (i : ℕ) + 1 < d) : w i = 0 := by
    let j : Fin d := ⟨i, by omega⟩
    have hj := hc j
    have he : (∑ l, w l * cpyr d h l j) = w i := by
      rw [Finset.sum_eq_single i]
      · simp [cpyr, j, hi, show (i : ℕ) ≠ d by omega]
      · intro l hl hli
        by_cases hla : l = a
        · simp [hla, ha]
        · have hl' : (l : ℕ) ≠ d := by
            intro heq
            apply hla
            apply Fin.ext
            exact heq
          have hli' : (l : ℕ) ≠ (i : ℕ) := fun e => hli (Fin.ext e)
          simp [cpyr, hl', hli', j]
      · simp
    rwa [he] at hj
  have hz : w z = 0 := by
    have he : (∑ i, w i) = w z := by
      apply Finset.sum_eq_single z
      · intro i hi hiz
        by_cases hia : i = a
        · simpa [hia] using ha
        · apply hb
          have hi' : (i : ℕ) ≠ d := fun e => hia (Fin.ext e)
          have hiz' : (i : ℕ) ≠ d - 1 := fun e => hiz (Fin.ext e)
          have hil := i.isLt
          omega
      · simp
    rwa [he] at hw
  intro i
  by_cases hia : i = a
  · simpa [hia] using ha
  by_cases hiz : i = z
  · simpa [hiz] using hz
  apply hb
  have hi' : (i : ℕ) ≠ d := fun e => hia (Fin.ext e)
  have hiz' : (i : ℕ) ≠ d - 1 := fun e => hiz (Fin.ext e)
  have hil := i.isLt
  omega

namespace CodexW88743

theorem sum_const_off {d : ℕ} (k : Fin d) (f : Fin d → ℝ) (a : ℝ)
    (hf : ∀ j, j ≠ k → f j = a) :
    ∑ j, f j = ((d - 1 : ℕ) : ℝ) * a + f k := by
  classical
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ k)]
  congr 1
  calc
    ∑ j ∈ Finset.univ.erase k, f j = ∑ j ∈ Finset.univ.erase k, a := by
      apply Finset.sum_congr rfl
      intro j hj
      exact hf j (Finset.mem_erase.mp hj).1
    _ = _ := by simp

theorem origin {d : ℕ} (hd : 2 ≤ d) (h : ℝ) :
    cpyr d h ⟨d - 1, by omega⟩ = 0 := by
  ext j
  have hne : d - 1 ≠ d := by omega
  have hno : ¬ (d - 1 = j.val ∧ j.val + 1 < d) := by omega
  simp [cpyr, hne, hno]

theorem base {d : ℕ} (h : ℝ) (j : Fin d) (hj : j.val + 1 < d) :
    cpyr d h j.castSucc = EuclideanSpace.single j 1 := by
  ext k
  have hne : j.val ≠ d := by omega
  by_cases hk : k = j
  · subst k
    simp [cpyr, hne, hj]
  · have hval : j.val ≠ k.val := by
      intro he
      exact hk (Fin.ext he.symm)
    simp [cpyr, hne, hval, hk]

end CodexW88743

/-- Q2: tall pyramids have circumradius at most `h`. -/
theorem cpyr_R_le {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh0 : 0 < h) (hh : (d : ℝ) ≤ h) :
    (⟨cpyr d h, cpyr_ai hd hh0.ne'⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius ≤ h := by
  classical
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨cpyr d h, cpyr_ai hd hh0.ne'⟩
  let O := s.circumcenter
  let R := s.circumradius
  let k : Fin d := ⟨d - 1, by omega⟩
  let m : ℝ := (d : ℝ) - 1
  let q : ℝ := 1 / (2 * m)
  let z : ℝ := O k
  have hdreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hm : 1 ≤ m := by dsimp [m]; linarith only [hdreal]
  have hcast : ((d - 1 : ℕ) : ℝ) = m := by
    dsimp [m]
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hdist (i : Fin (d + 1)) : ‖O - cpyr d h i‖ = R := by
    exact (s.dist_circumcenter_eq_circumradius' i : dist O (cpyr d h i) = R)
  have hnorm : ‖O‖ = R := by
    have he := hdist ⟨d - 1, by omega⟩
    rw [CodexW88743.origin hd h, sub_zero] at he
    exact he
  have hcoord (j : Fin d) (hj : j ≠ k) : O j = 1 / 2 := by
    have hj' : j.val + 1 < d := by
      have hjval : j.val ≠ d - 1 := by
        intro he
        exact hj (Fin.ext he)
      omega
    have he := hdist j.castSucc
    rw [CodexW88743.base h j hj'] at he
    have he2 := congrArg (fun x : ℝ => x ^ 2) he
    rw [norm_sub_sq_real, hnorm] at he2
    simp only [PiLp.norm_single, Real.norm_eq_abs, abs_one, one_pow,
      EuclideanSpace.inner_single_right, conj_trivial, one_mul] at he2
    linarith
  have hnormsq : R ^ 2 = m / 4 + z ^ 2 := by
    rw [← hnorm, EuclideanSpace.real_norm_sq_eq]
    rw [CodexW88743.sum_const_off k (fun j => O j ^ 2) ((1 / 2 : ℝ) ^ 2)
      (fun j hj => by rw [hcoord j hj])]
    rw [hcast]
    dsimp [z]
    ring
  have hapex (j : Fin d) :
      cpyr d h (Fin.last d) j = if j = k then h else q := by
    have hj : j.val + 1 = d ↔ j = k := by
      constructor
      · intro he
        apply Fin.ext
        dsimp [k]
        omega
      · intro he
        subst j
        dsimp [k]
        omega
    simp [cpyr, hj, q, m]
  have hapexsq : R ^ 2 = m * (1 / 2 - q) ^ 2 + (z - h) ^ 2 := by
    rw [← hdist (Fin.last d), EuclideanSpace.real_norm_sq_eq]
    rw [CodexW88743.sum_const_off k
      (fun j => ((O - cpyr d h (Fin.last d)) j) ^ 2) ((1 / 2 - q) ^ 2)
      (fun j hj => by simp [hapex, hcoord j hj, hj])]
    rw [hcast]
    simp [hapex, z]
  have hmp : 0 < m := by linarith
  have hq0 : 0 < q := by dsimp [q]; positivity
  have hmq : m * q = 1 / 2 := by
    dsimp [q]
    field_simp
  have hqle : q ≤ 1 / 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) hq0.le]
  have hmqq : m * q ^ 2 = q / 2 := by
    calc
      m * q ^ 2 = (m * q) * q := by ring
      _ = q / 2 := by rw [hmq]; ring
  have heq : 2 * z * h = h ^ 2 + q / 2 - 1 / 2 := by
    nlinarith only [hnormsq, hapexsq, hmqq, hmq]
  have hh2 : 2 ≤ h := le_trans (by exact_mod_cast hd) hh
  have hz0 : 0 ≤ z := by
    have he : 0 ≤ z * h := by
      nlinarith only [heq, hh2, hq0, sq_nonneg (h - 1)]
    exact nonneg_of_mul_nonneg_left he hh0
  have hzle : z ≤ h / 2 := by
    apply (mul_le_mul_iff_right₀ hh0).mp
    nlinarith only [heq, hqle]
  have hzz : z ^ 2 ≤ h ^ 2 / 4 := by
    nlinarith only [pow_le_pow_left₀ hz0 hzle 2]
  have hmle : m ≤ h := by dsimp [m]; linarith
  change R ≤ h
  nlinarith only [hnormsq, hzz, hmle, hh2, sq_nonneg (h - 1)]


namespace CodexW52214

theorem origin {d : ℕ} (hd : 2 ≤ d) (h : ℝ) :
    cpyr d h ⟨d - 1, by omega⟩ = 0 := by
  ext j
  have hne : d - 1 ≠ d := by omega
  have hj : ¬ (d - 1 = (j : ℕ) ∧ (j : ℕ) + 1 < d) := by omega
  simp [cpyr, hne, hj]

theorem basis {d : ℕ} (h : ℝ) (j : Fin d) (hj : (j : ℕ) + 1 < d) :
    cpyr d h j.castSucc = EuclideanSpace.single j 1 := by
  ext k
  have hne : (j : ℕ) ≠ d := by omega
  by_cases he : j = k
  · subst k
    simp [cpyr, hne, hj, PiLp.single_apply]
  · have hne' : (j : ℕ) ≠ (k : ℕ) := fun hh => he (Fin.ext hh)
    simp [cpyr, hne, hne', he, PiLp.single_apply]

theorem apex {d : ℕ} (hd : 2 ≤ d) (h : ℝ) (j : Fin d) :
    cpyr d h (Fin.last d) j =
      if j = (⟨d - 1, by omega⟩ : Fin d) then h else 1 / (2 * ((d : ℝ) - 1)) := by
  have he : (j : ℕ) + 1 = d ↔ j = (⟨d - 1, by omega⟩ : Fin d) := by
    constructor
    · intro hj
      apply Fin.ext
      simp only [Fin.val_mk]
      omega
    · intro hj
      have := congrArg Fin.val hj
      simp only [Fin.val_mk] at this
      omega
  simp [cpyr, he]

end CodexW52214

/-- Q3: flat pyramids have circumradius at least `c / h`. -/
theorem cpyr_R_ge {d : ℕ} (hd : 2 ≤ d) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, ∀ hh : 0 < h, h ≤ h₀ →
      c / h ≤ (⟨cpyr d h, cpyr_ai hd hh.ne'⟩ :
        Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius := by
  classical
  refine ⟨1 / 16, 1 / 4, by norm_num, by norm_num, ?_⟩
  intro h hh hhsmall
  let S : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨cpyr d h, cpyr_ai hd hh.ne'⟩
  let O := S.circumcenter
  let R := S.circumradius
  let k : Fin d := ⟨d - 1, by omega⟩
  let q : ℝ := 1 / (2 * ((d : ℝ) - 1))
  have hdreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hdpos : 0 < (d : ℝ) - 1 := by linarith
  have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ d)]
    norm_num
  have hq : ((d : ℝ) - 1) * q = 1 / 2 := by
    dsimp [q]
    field_simp
    <;> ring
  have hqpos : 0 < q := by dsimp [q]; positivity
  have hqle : q ≤ 1 / 2 := by
    dsimp [q]
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).2
    nlinarith
  have hcirc (i : Fin (d + 1)) : ‖cpyr d h i - O‖ = R :=
    S.dist_circumcenter_eq_circumradius i
  have hnorm : ‖O‖ = R := by
    have hc := hcirc ⟨d - 1, by omega⟩
    rw [CodexW52214.origin hd h, zero_sub, norm_neg] at hc
    exact hc
  have hbase (j : Fin d) (hj : j ≠ k) : O j = 1 / 2 := by
    have hjlt : (j : ℕ) + 1 < d := by
      have hjval : (j : ℕ) ≠ d - 1 := by
        intro he
        apply hj
        apply Fin.ext
        exact he
      omega
    have hc := hcirc j.castSucc
    rw [CodexW52214.basis h j hjlt] at hc
    have hs := congrArg (fun x : ℝ => x ^ 2) hc
    rw [norm_sub_sq_real, EuclideanSpace.inner_single_left, hnorm] at hs
    norm_num [PiLp.norm_single] at hs
    linarith
  have hAnorm : ‖cpyr d h (Fin.last d)‖ ^ 2 =
      h ^ 2 + ((d : ℝ) - 1) * q ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hsum : (∑ j ∈ Finset.univ.erase k, (cpyr d h (Fin.last d) j) ^ 2) =
        ((d : ℝ) - 1) * q ^ 2 := by
      calc
        _ = ∑ j ∈ Finset.univ.erase k, q ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          rw [CodexW52214.apex hd h j]
          change (if j = k then h else q) ^ 2 = q ^ 2
          rw [if_neg (Finset.mem_erase.mp hj).1]
        _ = _ := by simp [hcast]
    rw [hsum, CodexW52214.apex hd h k]
    simp [k]
  have hAinner : inner ℝ (cpyr d h (Fin.last d)) O = h * O k + 1 / 4 := by
    rw [PiLp.inner_apply,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    have hsum : (∑ j ∈ Finset.univ.erase k,
        inner ℝ (cpyr d h (Fin.last d) j) (O j)) = 1 / 4 := by
      calc
        _ = ∑ j ∈ Finset.univ.erase k, q * (1 / 2) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hne := (Finset.mem_erase.mp hj).1
          rw [hbase j hne, CodexW52214.apex hd h j]
          simp [k] at hne
          simp [Real.inner_apply, hne, q, mul_comm]
        _ = ((d : ℝ) - 1) * (q * (1 / 2)) := by simp [hcast]
        _ = 1 / 4 := by nlinarith [hq]
    rw [hsum, CodexW52214.apex hd h k]
    simp [k, Real.inner_apply, mul_comm]
  have heq : h ^ 2 + ((d : ℝ) - 1) * q ^ 2 - 2 * (h * O k + 1 / 4) = 0 := by
    have hs := congrArg (fun x : ℝ => x ^ 2) (hcirc (Fin.last d))
    rw [norm_sub_sq_real, hAnorm, hAinner, hnorm] at hs
    linarith
  have hqbound : ((d : ℝ) - 1) * q ^ 2 ≤ 1 / 4 := by
    calc
      _ = (((d : ℝ) - 1) * q) * q := by ring
      _ = (1 / 2) * q := by rw [hq]
      _ ≤ 1 / 4 := by linarith
  have hheight : h ^ 2 ≤ 1 / 16 := by nlinarith
  have hcoord : -O k ≤ R := by
    calc
      -O k ≤ |O k| := neg_le_abs _
      _ ≤ ‖O‖ := PiLp.norm_apply_le O k
      _ = R := hnorm
  change (1 / 16 : ℝ) / h ≤ R
  apply (div_le_iff₀ hh).2
  nlinarith [mul_le_mul_of_nonneg_right hcoord hh.le]

namespace CodexW74343

theorem base_mem {d : ℕ} (hd : 2 ≤ d) (h : ℝ) :
    cpyr d 0 (Fin.last d) ∈ convexHull ℝ (Set.range (cpyr d h)) := by
  classical
  let v : Fin (d - 1) → EuclideanSpace ℝ (Fin d) :=
    fun i => cpyr d h ⟨i.val, by omega⟩
  let b : EuclideanSpace ℝ (Fin d) := ∑ i : Fin (d - 1), ((d - 1 : ℕ) : ℝ)⁻¹ • v i
  have hn : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
  have hb : b ∈ convexHull ℝ (Set.range (cpyr d h)) := by
    apply (convex_convexHull ℝ _).sum_mem
    · intro i hi
      positivity
    · simp [ne_of_gt hn]
    · intro i hi
      exact subset_convexHull ℝ _ (Set.mem_range_self _)
  have hz : (0 : EuclideanSpace ℝ (Fin d)) ∈ convexHull ℝ (Set.range (cpyr d h)) := by
    have he : cpyr d h ⟨d - 1, by omega⟩ = 0 := by
      ext j
      have hd1 : d - 1 ≠ d := by omega
      have hj1 : ¬ (d - 1 = j.val ∧ j.val + 1 < d) := by omega
      simp [cpyr, hd1, hj1]
    rw [← he]
    exact subset_convexHull ℝ _ (Set.mem_range_self _)
  have he : cpyr d 0 (Fin.last d) = (1 / 2 : ℝ) • b + (1 / 2 : ℝ) • 0 := by
    ext j
    have hj : j.val < d := j.isLt
    simp only [cpyr, Fin.val_last, ↓reduceIte, PiLp.toLp_apply,
      PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul, mul_zero, add_zero]
    by_cases hjlast : j.val + 1 = d
    · rw [if_pos hjlast]
      have hbzero : b j = 0 := by
        dsimp [b]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        apply Finset.sum_eq_zero
        intro i hi
        have hi1 : i.val ≠ d := by omega
        have hi2 : ¬ (i.val = j.val ∧ j.val + 1 < d) := by omega
        simp [v, cpyr, hi1, hi2]
      rw [hbzero, mul_zero]
    · rw [if_neg hjlast]
      let k : Fin (d - 1) := ⟨j.val, by omega⟩
      have hbcoord : b j = ((d - 1 : ℕ) : ℝ)⁻¹ := by
        dsimp [b]
        rw [WithLp.ofLp_sum, Finset.sum_apply]
        rw [Finset.sum_eq_single k]
        · have hk1 : k.val ≠ d := by dsimp [k]; omega
          have hj1 : j.val + 1 < d := by omega
          simp [v, cpyr, hk1, k, hj1]
        · intro i hi hik
          have hi1 : i.val ≠ d := by omega
          have hi2 : i.val ≠ j.val := by
            intro heq
            apply hik
            exact Fin.ext heq
          simp [v, cpyr, hi1, hi2]
        · simp
      rw [hbcoord, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
      simp [one_div, mul_inv_rev, mul_comm]
  rw [he]
  exact (convex_convexHull ℝ _) hb hz (by norm_num) (by norm_num) (by norm_num)

theorem hull_mono {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 1 ≤ h) :
    convexHull ℝ (Set.range (cpyr d 1)) ⊆ convexHull ℝ (Set.range (cpyr d h)) := by
  classical
  apply convexHull_min _ (convex_convexHull ℝ _)
  rintro _ ⟨i, rfl⟩
  by_cases hi : i.val = d
  · have hp : 0 < h := by linarith
    have he : cpyr d 1 i = (1 - h⁻¹) • cpyr d 0 (Fin.last d) +
        h⁻¹ • cpyr d h (Fin.last d) := by
      ext j
      simp only [cpyr, hi, Fin.val_last, ↓reduceIte, PiLp.toLp_apply,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      split_ifs <;> field_simp <;> ring
    rw [he]
    apply (convex_convexHull ℝ _) (CodexW74343.base_mem hd h)
      (subset_convexHull ℝ _ (Set.mem_range_self (Fin.last d)))
    · exact sub_nonneg.mpr ((inv_le_one₀ hp).mpr hh)
    · positivity
    · ring
  · have he : cpyr d 1 i = cpyr d h i := by
      ext j
      simp [cpyr, hi]
    rw [he]
    exact subset_convexHull ℝ _ (Set.mem_range_self i)

end CodexW74343

/-- Q4: tall pyramids contain a ball of fixed radius. -/
theorem cpyr_inradius_ge {d : ℕ} (hd : 2 ≤ d) :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ h : ℝ, 1 ≤ h → r₀ ≤ inradius (cpyr d h) := by
  haveI : NeZero d := ⟨by omega⟩
  let v := cpyr d 1
  have hv : AffineIndependent ℝ v := cpyr_ai hd (by norm_num)
  refine ⟨(smp v hv).inradius, (smp v hv).inradius_pos, ?_⟩
  intro h hh
  have hh0 : 0 < h := by linarith
  have hw := cpyr_ai hd hh0.ne'
  have hb : BddAbove {s : ℝ | ∃ c : EuclideanSpace ℝ (Fin d),
      closedBall c s ⊆ convexHull ℝ (Set.range (cpyr d h))} := by
    refine ⟨(smp (cpyr d h) hw).circumradius, ?_⟩
    rintro s ⟨c, hc⟩
    by_cases hs : 0 ≤ s
    · exact radius_le_of_closedBall_subset (by omega) hs
        (hc.trans (hull_subset_circumball _ hw))
    · exact (le_of_not_ge hs).trans (circumradius_pos' (by omega) _ hw).le
  exact le_csSup hb ⟨(smp v hv).incenter,
    (incenter_ball_subset v hv).trans (CodexW74343.hull_mono hd hh)⟩

/-- Q5: the inradius is at most the height. -/
theorem cpyr_inradius_le {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) :
    inradius (cpyr d h) ≤ h := by
  classical
  let j : Fin d := ⟨d - 1, by omega⟩
  have hj : (j : ℕ) + 1 = d := by dsimp [j]; omega
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x j ∧ x j ≤ h} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ a * x j + b * y j ∧ a * x j + b * y j ≤ h
    constructor
    · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · calc
        a * x j + b * y j ≤ a * h + b * h :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
            (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = h := by rw [← add_mul, hab, one_mul]
  have hslab : convexHull ℝ (Set.range (cpyr d h)) ⊆
      {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x j ∧ x j ≤ h} := by
    apply convexHull_min _ hconv
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) = d
    · simp [cpyr, hi, hj, hh.le]
    · simp [cpyr, hi, hj, hh.le]
  unfold inradius
  apply csSup_le
  · refine ⟨0, cpyr d h (Fin.last d), ?_⟩
    rw [closedBall_zero]
    exact singleton_subset_iff.mpr
      (subset_convexHull ℝ _ (mem_range_self (Fin.last d)))
  · rintro s ⟨c, hc⟩
    by_cases hs : 0 ≤ s
    · let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j s
      have hu : ‖u‖ = s := by
        simp [u, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hs]
      have hp : c + u ∈ closedBall c s := by
        simpa [mem_closedBall, dist_eq_norm, hu] using le_refl s
      have hm : c - u ∈ closedBall c s := by
        simpa [mem_closedBall, dist_eq_norm, hu] using le_refl s
      have hp' := (hslab (hc hp)).2
      have hm' := (hslab (hc hm)).1
      change c j + u j ≤ h at hp'
      change 0 ≤ c j - u j at hm'
      have huj : u j = s := by simp [u, PiLp.single_apply]
      rw [huj] at hp' hm'
      linarith
    · exact (le_of_not_ge hs).trans hh.le

namespace CodexW24750

theorem convex_cone {d : ℕ} (A e : EuclideanSpace ℝ (Fin d))
    (k : Fin d) (K : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin d) |
      ‖x - A - (x k - A k) • e‖ ≤ K * (A k - x k)} := by
  intro x hx y hy a b ha hb hab
  change ‖(a • x + b • y) - A - ((a • x + b • y) k - A k) • e‖ ≤
    K * (A k - (a • x + b • y) k)
  have he : (a • x + b • y) - A - ((a • x + b • y) k - A k) • e =
      a • (x - A - (x k - A k) • e) +
      b • (y - A - (y k - A k) • e) := by
    have hb' : b = 1 - a := by linarith
    rw [hb']
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    module
  rw [he]
  calc
    _ ≤ ‖a • (x - A - (x k - A k) • e)‖ +
        ‖b • (y - A - (y k - A k) • e)‖ := norm_add_le _ _
    _ = a * ‖x - A - (x k - A k) • e‖ +
        b * ‖y - A - (y k - A k) • e‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (K * (A k - x k)) + b * (K * (A k - y k)) :=
      add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = _ := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      rw [show b = 1 - a by linarith]
      ring

theorem cpyr_coord {d : ℕ} (hd : 2 ≤ d) (h : ℝ) (i : Fin (d + 1)) :
    cpyr d h i ⟨d - 1, by omega⟩ = if i = Fin.last d then h else 0 := by
  have hi : (i : ℕ) = d ↔ i = Fin.last d := by
    constructor
    · intro hi; exact Fin.ext hi
    · intro hi; subst i; rfl
  simp [cpyr, hi, show d - 1 + 1 = d by omega, lt_irrefl]

theorem cpyr_shift {d : ℕ} (hd : 2 ≤ d) (h : ℝ) (i : Fin (d + 1)) :
    cpyr d h i = cpyr d 0 i +
      (if i = Fin.last d then h else 0) •
        EuclideanSpace.single (⟨d - 1, by omega⟩ : Fin d) 1 := by
  ext j
  have hi : (i : ℕ) = d ↔ i = Fin.last d := by
    constructor
    · intro hi; exact Fin.ext hi
    · intro hi; subst i; rfl
  have hj : (j : ℕ) + 1 = d ↔ j = (⟨d - 1, by omega⟩ : Fin d) := by
    constructor
    · intro hj; apply Fin.ext; simp only [Fin.val_mk]; omega
    · intro hj; subst j; simp; omega
  simp only [cpyr, PiLp.toLp_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul, PiLp.single_apply, hi, hj]
  split_ifs <;> simp_all

theorem direction_bound {d : ℕ} (u e : EuclideanSpace ℝ (Fin d))
    (k : Fin d) (hu : ‖u‖ = 1) (he : ‖e‖ = 1)
    {K : ℝ} (hK : 0 < K) (hb : ‖u - u k • e‖ ≤ K * (-u k)) :
    dist u (-e) < 3 * K := by
  have hn : 0 ≤ -u k := by nlinarith [norm_nonneg (u - u k • e)]
  have hc : |u k| ≤ 1 := by simpa [Real.norm_eq_abs, hu] using PiLp.norm_apply_le u k
  have hc' : -u k ≤ 1 := (neg_le_abs (u k)).trans hc
  have hb' : ‖u - u k • e‖ ≤ K := by nlinarith
  have he' : ‖u k • e‖ = -u k := by
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, abs_of_nonpos (by linarith)]
  have hd := norm_sub_norm_le u (u k • e)
  rw [hu, he'] at hd
  have hs : ‖u k • e + e‖ ≤ K := by
    rw [show u k • e + e = (u k + 1) • e by module,
      norm_smul, Real.norm_eq_abs, he, mul_one,
      abs_of_nonneg (by linarith : 0 ≤ u k + 1)]
    linarith
  have ht : dist u (-e) ≤ 2 * K := by
    rw [dist_eq_norm, sub_neg_eq_add]
    calc
      ‖u + e‖ = ‖(u - u k • e) + (u k • e + e)‖ := by congr 1; abel
      _ ≤ ‖u - u k • e‖ + ‖u k • e + e‖ := norm_add_le _ _
      _ ≤ 2 * K := by linarith
  linarith

end CodexW24750

set_option maxHeartbeats 1000000 in
/-- Q6: the apex of a tall pyramid has solid angle `≲ h^(−(d−1))`. -/
theorem cpyr_apex_le {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ h : ℝ, (d : ℝ) ≤ h → solidAngle (cpyr d h) (Fin.last d) ≤ C / h ^ (d - 1) := by
  classical
  let k : Fin d := ⟨d - 1, by omega⟩
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k 1
  let B : ℝ := 1 + ∑ i : Fin (d + 1), ‖cpyr d 0 i - cpyr d 0 (Fin.last d)‖
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have he : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  refine ⟨(Real.sqrt 2 * (Real.sqrt 2 * (3 * B)) ^ (d - 1)) * (μ univ).toReal, ?_⟩
  intro h hh
  have hh0 : 0 < h := lt_of_lt_of_le (by exact_mod_cast (show 0 < d by omega)) hh
  have hK : 0 < B / h := div_pos hB hh0
  let A := cpyr d h (Fin.last d)
  have hAk : A k = h := by
    simpa [A, k] using CodexW24750.cpyr_coord hd h (Fin.last d)
  have hv : range (cpyr d h) ⊆ {x : EuclideanSpace ℝ (Fin d) |
      ‖x - A - (x k - A k) • e‖ ≤ (B / h) * (A k - x k)} := by
    rintro x ⟨i, rfl⟩
    change ‖cpyr d h i - A - (cpyr d h i k - A k) • e‖ ≤
      (B / h) * (A k - cpyr d h i k)
    by_cases hi : i = Fin.last d
    · subst i
      simp [A]
    · have hik : cpyr d h i k = 0 := by
        simpa [k, hi] using CodexW24750.cpyr_coord hd h i
      have his : cpyr d h i = cpyr d 0 i := by
        simpa [hi] using CodexW24750.cpyr_shift hd h i
      have hAs : A = cpyr d 0 (Fin.last d) + h • e := by
        simpa [A, e, k] using CodexW24750.cpyr_shift hd h (Fin.last d)
      rw [hik, hAk, his, hAs]
      have hvect : cpyr d 0 i - (cpyr d 0 (Fin.last d) + h • e) - (0 - h) • e =
          cpyr d 0 i - cpyr d 0 (Fin.last d) := by module
      rw [hvect, sub_zero, div_mul_cancel₀ _ hh0.ne']
      have hiB := Finset.single_le_sum
        (fun j (_ : j ∈ (Finset.univ : Finset (Fin (d + 1)))) =>
          norm_nonneg (cpyr d 0 j - cpyr d 0 (Fin.last d))) (Finset.mem_univ i)
      dsimp [B]
      linarith only [hiB]
  have hHull := convexHull_min hv (CodexW24750.convex_cone A e k (B / h))
  have hsub : {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ∃ t : ℝ, 0 < t ∧ A + t • (u : EuclideanSpace ℝ (Fin d)) ∈
        convexHull ℝ (range (cpyr d h))} ⊆
      {u | dist (u : EuclideanSpace ℝ (Fin d)) (-e) < 3 * (B / h)} := by
    rintro u ⟨t, ht, hx⟩
    have hb := hHull hx
    change ‖A + t • (u : EuclideanSpace ℝ (Fin d)) - A -
      ((A + t • (u : EuclideanSpace ℝ (Fin d))) k - A k) • e‖ ≤
      (B / h) * (A k - (A + t • (u : EuclideanSpace ℝ (Fin d))) k) at hb
    have heq : A + t • (u : EuclideanSpace ℝ (Fin d)) - A -
        ((A + t • (u : EuclideanSpace ℝ (Fin d))) k - A k) • e =
        t • ((u : EuclideanSpace ℝ (Fin d)) - (u : EuclideanSpace ℝ (Fin d)) k • e) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      module
    rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at hb
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hb
    have hb' : ‖(u : EuclideanSpace ℝ (Fin d)) - (u : EuclideanSpace ℝ (Fin d)) k • e‖ ≤
        (B / h) * (-(u : EuclideanSpace ℝ (Fin d)) k) := by
      apply (mul_le_mul_iff_right₀ ht).mp
      nlinarith only [hb]
    have hun : ‖(u : EuclideanSpace ℝ (Fin d))‖ = 1 :=
      mem_sphere_zero_iff_norm.mp u.property
    exact CodexW24750.direction_bound (u : EuclideanSpace ℝ (Fin d)) e k hun he hK hb'
  have hρ : 0 < 3 * (B / h) := mul_pos (by norm_num) hK
  have hen : ‖-e‖ = 1 := by rw [norm_neg, he]
  have hcap := toSphere_cap_le (show 1 ≤ d by omega) (-e) hen hρ
  have hm := (measure_mono hsub).trans hcap
  have hr := ENNReal.toReal_mono (by finiteness) hm
  have hcoef : 0 ≤ Real.sqrt 2 * (Real.sqrt 2 * (3 * (B / h))) ^ (d - 1) :=
    mul_nonneg (Real.sqrt_nonneg _) (pow_nonneg
      (mul_nonneg (Real.sqrt_nonneg _) hρ.le) _)
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hcoef] at hr
  change solidAngle (cpyr d h) (Fin.last d) ≤ _ at hr
  calc
    solidAngle (cpyr d h) (Fin.last d) ≤
        (Real.sqrt 2 * (Real.sqrt 2 * (3 * (B / h))) ^ (d - 1)) * (μ univ).toReal := hr
    _ = _ := by
      rw [show Real.sqrt 2 * (3 * (B / h)) = (Real.sqrt 2 * (3 * B)) / h by ring,
        div_pow]
      ring


namespace CodexW39650

theorem flatten_vertex {d : ℕ} (hd : 2 ≤ d) (h : ℝ) (i : Fin (d + 1)) :
    scal (⟨d - 1, by omega⟩ : Fin d) h 1 (cpyr d 1 i) = cpyr d h i := by
  ext j
  rw [scal_apply]
  have hj : (j = (⟨d - 1, by omega⟩ : Fin d)) ↔ (j : ℕ) + 1 = d := by
    constructor
    · intro he
      have := congrArg Fin.val he
      simp only at this
      omega
    · intro he
      apply Fin.ext
      simp only
      omega
  change (if j = (⟨d - 1, by omega⟩ : Fin d) then h else 1) *
    (if (i : ℕ) = d then (if (j : ℕ) + 1 = d then 1 else 1 / (2 * ((d : ℝ) - 1)))
      else if (i : ℕ) = (j : ℕ) ∧ (j : ℕ) + 1 < d then 1 else 0) =
    (if (i : ℕ) = d then (if (j : ℕ) + 1 = d then h else 1 / (2 * ((d : ℝ) - 1)))
      else if (i : ℕ) = (j : ℕ) ∧ (j : ℕ) + 1 < d then 1 else 0)
  by_cases hi : (i : ℕ) = d
  · simp only [hi, if_true]
    by_cases hk : (j : ℕ) + 1 = d
    · simp only [if_pos hk, if_pos (hj.mpr hk), mul_one]
    · simp [hk, mt hj.mp hk]
  · simp only [hi, if_false]
    by_cases hk : (j : ℕ) + 1 = d
    · have hn : ¬ (j : ℕ) + 1 < d := by omega
      simp [hn]
    · simp [mt hj.mp hk]

theorem flatten_norm {d : ℕ} (k : Fin d) {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (x : EuclideanSpace ℝ (Fin d)) : ‖scal k h 1 x‖ ≤ ‖x‖ := by
  have he := norm_scal_sq k h 1 x
  have hs : h ^ 2 ≤ 1 := by nlinarith
  have ht := mul_le_mul_of_nonneg_right hs (sq_nonneg (x k))
  have hn := norm_nonneg (scal k h 1 x)
  have hx := norm_nonneg x
  nlinarith

theorem scaled_flatten {d : ℕ} (k : Fin d) (r h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    scal k (r * h) r x = r • scal k h 1 x := by
  ext j
  simp only [scal_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem cone_volume {d : ℕ} [NeZero d]
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (i : Fin (d + 1))
    (A : Set (EuclideanSpace ℝ (Fin d)))
    (hA : ∀ x ∈ A, ‖x‖ < 1)
    (hcone : ∀ x ∈ A, x ≠ 0 → ∃ t : ℝ, 0 < t ∧
      v i + t • x ∈ convexHull ℝ (range v)) :
    (d : ℝ) * (volume A).toReal ≤ solidAngle v i := by
  let μ := (volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere
  let D := {u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
    ∃ t : ℝ, 0 < t ∧ v i + t • (u : EuclideanSpace ℝ (Fin d)) ∈
      convexHull ℝ (range v)}
  have hsub : A \ {0} ⊆ Ioo (0 : ℝ) 1 • (Subtype.val '' toMeasurable μ D) := by
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx.2
    have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx0
    have hu : ‖‖x‖⁻¹ • x‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
    let u : sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr hu⟩
    have huD : u ∈ D := by
      obtain ⟨t, ht, hxH⟩ := hcone x hx.1 hx0
      refine ⟨t * ‖x‖, mul_pos ht hn, ?_⟩
      change v i + (t * ‖x‖) • (‖x‖⁻¹ • x) ∈ _
      simpa only [smul_smul, mul_assoc, mul_inv_cancel₀ hn.ne', mul_one] using hxH
    apply Set.mem_smul.mpr
    refine ⟨‖x‖, ⟨hn, hA x hx.1⟩, u, ?_, ?_⟩
    · exact ⟨u, subset_toMeasurable μ D huD, rfl⟩
    · change ‖x‖ • (‖x‖⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
  have hvol : volume A ≤ volume (Ioo (0 : ℝ) 1 •
      (Subtype.val '' toMeasurable μ D)) := by
    have hm := measure_mono (μ := volume) hsub
    rwa [measure_sdiff_null (measure_singleton (0 : EuclideanSpace ℝ (Fin d)))] at hm
  have hbound : (d : ℝ≥0∞) * volume A ≤ μ D := by
    calc
      _ ≤ (d : ℝ≥0∞) * volume (Ioo (0 : ℝ) 1 •
          (Subtype.val '' toMeasurable μ D)) := mul_le_mul_right hvol _
      _ = μ (toMeasurable μ D) := by
        rw [Measure.toSphere_apply' _ (measurableSet_toMeasurable μ D),
          finrank_euclideanSpace_fin]
      _ = μ D := measure_toMeasurable D
  have hb := ENNReal.toReal_mono (measure_ne_top μ D) hbound
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast, μ, D, solidAngle] using hb

end CodexW39650

/-- Q7: every vertex of a flat pyramid has solid angle `≳ h`. -/
theorem cpyr_flat_ge {d : ℕ} (hd : 2 ≤ d) :
    ∃ c h₀ : ℝ, 0 < c ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ i, c * h ≤ solidAngle (cpyr d h) i := by
  classical
  haveI : NeZero d := ⟨by omega⟩
  let v := cpyr d 1
  have hv : AffineIndependent ℝ v := cpyr_ai hd one_ne_zero
  let c := (smp v hv).incenter
  let s := (smp v hv).inradius
  have hs : 0 < s := (smp v hv).inradius_pos
  let M : ℝ := s + ∑ j, ‖c - v j‖ + 1
  have hsum : 0 ≤ ∑ j, ‖c - v j‖ := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  have hM : 0 < M := by dsimp [M]; linarith
  let r := M⁻¹
  have hr : 0 < r := inv_pos.mpr hM
  have hrM : r * M = 1 := inv_mul_cancel₀ hM.ne'
  have hBpos : 0 < (volume (ball c s)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (measure_ball_pos volume c hs)) measure_ball_ne_top
  refine ⟨(d : ℝ) * (r * r ^ (d - 1)) * (volume (ball c s)).toReal, 1,
    mul_pos (mul_pos (by exact_mod_cast (show 0 < d by omega))
      (mul_pos hr (pow_pos hr _))) hBpos, one_pos, ?_⟩
  intro h hh hh1 i
  let k : Fin d := ⟨d - 1, by omega⟩
  let T := scal k h 1
  let B : Set (EuclideanSpace ℝ (Fin d)) := (fun z => z + v i) ⁻¹' ball c s
  let A := scal k (r * h) r '' B
  have hnorm : ∀ z ∈ B, r * ‖z‖ < 1 := by
    intro z hz
    have hz' : ‖z + v i - c‖ < s := by
      simpa only [B, mem_preimage, mem_ball, dist_eq_norm] using hz
    have hn : ‖z‖ ≤ ‖z + v i - c‖ + ‖c - v i‖ := by
      convert norm_add_le (z + v i - c) (c - v i) using 1 <;> abel
    have hi : ‖c - v i‖ ≤ ∑ j, ‖c - v j‖ :=
      Finset.single_le_sum (fun j _ => norm_nonneg (c - v j)) (Finset.mem_univ i)
    have hzM : ‖z‖ < M := by dsimp [M]; linarith
    calc
      r * ‖z‖ < r * M := mul_lt_mul_of_pos_left hzM hr
      _ = 1 := hrM
  have hA : ∀ y ∈ A, ‖y‖ < 1 := by
    rintro y ⟨z, hz, rfl⟩
    rw [CodexW39650.scaled_flatten, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    exact (mul_le_mul_of_nonneg_left
      (CodexW39650.flatten_norm k hh hh1 z) hr.le).trans_lt (hnorm z hz)
  have himage : T '' convexHull ℝ (range v) = convexHull ℝ (range (cpyr d h)) := by
    rw [LinearMap.image_convexHull, ← Set.range_comp]
    congr 2
    funext j
    exact CodexW39650.flatten_vertex hd h j
  have hcone : ∀ y ∈ A, y ≠ 0 → ∃ t : ℝ, 0 < t ∧
      cpyr d h i + t • y ∈ convexHull ℝ (range (cpyr d h)) := by
    rintro y ⟨z, hz, rfl⟩ hy
    refine ⟨r⁻¹, inv_pos.mpr hr, ?_⟩
    have hzH : z + v i ∈ convexHull ℝ (range v) :=
      incenter_ball_subset v hv (ball_subset_closedBall hz)
    have ht : T (z + v i) ∈ convexHull ℝ (range (cpyr d h)) := by
      rw [← himage]
      exact mem_image_of_mem T hzH
    have he : cpyr d h i + r⁻¹ • scal k (r * h) r z = T (z + v i) := by
      rw [CodexW39650.scaled_flatten, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
      rw [map_add]
      change cpyr d h i + scal k h 1 z = scal k h 1 z + scal k h 1 (cpyr d 1 i)
      rw [CodexW39650.flatten_vertex hd h i, add_comm]
    rwa [he]
  have hvol : (volume A).toReal = (r * h * r ^ (d - 1)) *
      (volume (ball c s)).toReal := by
    change (volume (scal k (r * h) r '' B)).toReal = _
    rw [Measure.addHaar_image_linearMap, det_scal, abs_of_pos (by positivity :
      0 < r * h * r ^ (d - 1)), ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    congr 1
    exact congrArg ENNReal.toReal (measure_preimage_add_right volume (v i) (ball c s))
  have hb := CodexW39650.cone_volume (cpyr d h) i A hA hcone
  rw [hvol] at hb
  convert hb using 1 <;> ring

/-- **The exponent `d − 1` of the lower bound cannot be lowered.** -/
theorem lower_exponent_sharp {d : ℕ} (hd : 2 ≤ d) (α : ℝ) (hα : α < (d : ℝ) - 1) :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v),
      c * (inradius v / (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) ^ α ≤
        minSolidAngle v := by
  classical
  rintro ⟨c, hc, hbound⟩
  obtain ⟨r₀, hr₀, hr⟩ := cpyr_inradius_ge hd
  obtain ⟨C, hC⟩ := cpyr_apex_le hd
  let b : ℝ := max α 0
  have hb0 : 0 ≤ b := le_max_right _ _
  have hαb : α ≤ b := le_max_left _ _
  have hdpos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have hb : b < (d : ℝ) - 1 := max_lt hα hdpos
  have hn : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlim : Filter.Tendsto (fun h : ℝ => C * h ^ (b - ((d - 1 : ℕ) : ℝ)))
      Filter.atTop (nhds 0) := by
    have hp : 0 < ((d - 1 : ℕ) : ℝ) - b := by rw [hn]; linarith
    have ht := (tendsto_rpow_neg_atTop hp).const_mul C
    simpa only [neg_sub, mul_zero] using ht
  have hevent : ∀ᶠ h : ℝ in Filter.atTop,
      c * r₀ ^ b ≤ C * h ^ (b - ((d - 1 : ℕ) : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop (d : ℝ),
      Filter.eventually_ge_atTop (1 : ℝ)] with h hhd hh1
    have hh : 0 < h := lt_of_lt_of_le zero_lt_one hh1
    let v := cpyr d h
    have hv : AffineIndependent ℝ v := cpyr_ai hd hh.ne'
    let R := (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius
    have hR : 0 < R := circumradius_pos' (by omega) v hv
    have hRh : R ≤ h := cpyr_R_le hd hh hhd
    have hrr : r₀ ≤ inradius v := hr h hh1
    have hrpos : 0 < inradius v := hr₀.trans_le hrr
    have hrR : inradius v ≤ R := by
      apply csSup_le
      · refine ⟨0, v 0, ?_⟩
        rw [closedBall_zero]
        exact singleton_subset_iff.mpr
          (subset_convexHull ℝ (Set.range v) (mem_range_self 0))
      · rintro s ⟨x, hx⟩
        by_cases hs : 0 ≤ s
        · exact radius_le_of_closedBall_subset (by omega) hs
            (hx.trans (hull_subset_circumball v hv))
        · exact (le_of_not_ge hs).trans hR.le
    have hratio : r₀ / h ≤ inradius v / R := by
      calc
        r₀ / h ≤ r₀ / R := div_le_div_of_nonneg_left hr₀.le hR hRh
        _ ≤ inradius v / R := div_le_div_of_nonneg_right hrr hR.le
    have hratio0 : 0 < inradius v / R := div_pos hrpos hR
    have hratio1 : inradius v / R ≤ 1 := (div_le_one hR).mpr hrR
    have hpower : (r₀ / h) ^ b ≤ (inradius v / R) ^ α :=
      (Real.rpow_le_rpow (div_pos hr₀ hh).le hratio hb0).trans
        (Real.rpow_le_rpow_of_exponent_ge hratio0 hratio1 hαb)
    have hmin : minSolidAngle v ≤ solidAngle v (Fin.last d) := by
      apply ciInf_le
      refine ⟨0, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact ENNReal.toReal_nonneg
    have hineq : c * (r₀ / h) ^ b ≤ C / h ^ (d - 1) :=
      (mul_le_mul_of_nonneg_left hpower hc.le).trans
        ((hbound v hv).trans (hmin.trans (hC h hhd)))
    rw [Real.div_rpow hr₀.le hh.le] at hineq
    have hmul := mul_le_mul_of_nonneg_right hineq (Real.rpow_pos_of_pos hh b).le
    have hleft : c * (r₀ ^ b / h ^ b) * h ^ b = c * r₀ ^ b := by
      field_simp
    rw [hleft] at hmul
    calc
      c * r₀ ^ b ≤ C / h ^ (d - 1) * h ^ b := hmul
      _ = C * h ^ (b - ((d - 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_sub hh, Real.rpow_natCast]
        ring
  have hzero : c * r₀ ^ b ≤ 0 := ge_of_tendsto hlim hevent
  exact (mul_pos hc (Real.rpow_pos_of_pos hr₀ b)).not_ge hzero

namespace CodexW39454

theorem inradius_nonneg {d : ℕ} (hd : 1 ≤ d)
    (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d))
    (hv : AffineIndependent ℝ v) : 0 ≤ inradius v := by
  let S : Set ℝ := {s | ∃ c : EuclideanSpace ℝ (Fin d),
    closedBall c s ⊆ convexHull ℝ (Set.range v)}
  have hb : BddAbove S := by
    refine ⟨(⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius, ?_⟩
    rintro s ⟨c, hc⟩
    by_cases hs : 0 ≤ s
    · exact radius_le_of_closedBall_subset hd hs
        (hc.trans (hull_subset_circumball v hv))
    · exact (le_of_not_ge hs).trans (circumradius_pos' hd v hv).le
  apply le_csSup hb
  refine ⟨v 0, ?_⟩
  rw [closedBall_zero]
  exact singleton_subset_iff.mpr
    (subset_convexHull ℝ (Set.range v) (mem_range_self 0))

end CodexW39454

/-- **The exponent `1/2` of the upper bound cannot be raised.** -/
theorem upper_exponent_sharp {d : ℕ} (hd : 2 ≤ d) (β : ℝ) (hβ : 1 / 2 < β) :
    ¬ ∃ C : ℝ, ∀ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v),
      minSolidAngle v ≤
        C * (inradius v / (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) ^ β := by
  rintro ⟨C, hC⟩
  obtain ⟨c, h₁, hc, hh₁, hflat⟩ := cpyr_flat_ge hd
  obtain ⟨a, h₂, ha, hh₂, hrad⟩ := cpyr_R_ge hd
  have hβ0 : 0 ≤ β := by linarith
  have hγ : 0 < 2 * β - 1 := by linarith
  have hH : 0 < min h₁ h₂ := lt_min hh₁ hh₂
  have hbound : ∀ h ∈ Ioo (0 : ℝ) (min h₁ h₂),
      c ≤ C / a ^ β * h ^ (2 * β - 1) := by
    intro h hh
    have hh0 := hh.1
    have hv := cpyr_ai hd hh0.ne'
    let R := (⟨cpyr d h, hv⟩ :
      Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius
    have hR : 0 < R := circumradius_pos' (by omega) (cpyr d h) hv
    have hr : 0 ≤ inradius (cpyr d h) :=
      CodexW39454.inradius_nonneg (by omega) (cpyr d h) hv
    have hRa : a / h ≤ R := hrad h hh0 (hh.2.le.trans (min_le_right _ _))
    have hρ0 : 0 ≤ inradius (cpyr d h) / R := div_nonneg hr hR.le
    have hρ : inradius (cpyr d h) / R ≤ h ^ 2 / a := by
      calc
        _ ≤ h / R := div_le_div_of_nonneg_right (cpyr_inradius_le hd hh0) hR.le
        _ ≤ h / (a / h) := div_le_div_of_nonneg_left hh0.le (div_pos ha hh0) hRa
        _ = h ^ 2 / a := by field_simp
    have hlo : c * h ≤ minSolidAngle (cpyr d h) :=
      le_ciInf (hflat h hh0 (hh.2.le.trans (min_le_left _ _)))
    have hup : minSolidAngle (cpyr d h) ≤ C * (inradius (cpyr d h) / R) ^ β :=
      hC (cpyr d h) hv
    have hC0 : 0 ≤ C := by
      by_contra hn
      have hprod := mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hn)
        (Real.rpow_nonneg hρ0 β)
      have hpos := mul_pos hc hh0
      linarith
    have hpow : (h ^ 2 / a) ^ β = h ^ (2 * β - 1) * h / a ^ β := by
      rw [Real.div_rpow (sq_nonneg h) ha.le, ← Real.rpow_natCast_mul hh0.le 2 β]
      rw [Real.rpow_sub_one hh0.ne']
      simp [hh0.ne']
    have hupper : c * h ≤ (C / a ^ β * h ^ (2 * β - 1)) * h := by
      calc
        _ ≤ C * (inradius (cpyr d h) / R) ^ β := hlo.trans hup
        _ ≤ C * (h ^ 2 / a) ^ β :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hρ0 hρ hβ0) hC0
        _ = _ := by rw [hpow]; ring
    exact (mul_le_mul_iff_left₀ hh0).mp hupper
  have hcl : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) (min h₁ h₂)) := by
    rw [closure_Ioo hH.ne]
    exact ⟨le_rfl, hH.le⟩
  have hf : Continuous (fun h : ℝ => C / a ^ β * h ^ (2 * β - 1)) :=
    continuous_const.mul (Real.continuous_rpow_const hγ.le)
  have hz : c ≤ C / a ^ β * (0 : ℝ) ^ (2 * β - 1) :=
    ContinuousWithinAt.closure_le hcl continuousWithinAt_const hf.continuousWithinAt hbound
  rw [Real.zero_rpow hγ.ne', mul_zero] at hz
  exact (not_le_of_gt hc) hz

/-- Q8: every corner pyramid has inradius at most `1/2` (its first coordinate ranges over `[0, 1]`). -/
theorem cpyr_inradius_le_half {d : ℕ} (hd : 2 ≤ d) (h : ℝ) : inradius (cpyr d h) ≤ 1 / 2 := by
  classical
  let j : Fin d := ⟨0, by omega⟩
  have hdreal : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < 2 * ((d : ℝ) - 1) := by linarith
  have hq0 : 0 ≤ 1 / (2 * ((d : ℝ) - 1)) := by positivity
  have hq1 : 1 / (2 * ((d : ℝ) - 1)) ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    linarith
  have hconv : Convex ℝ {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x j ∧ x j ≤ 1} := by
    intro x hx y hy a b ha hb hab
    change 0 ≤ a * x j + b * y j ∧ a * x j + b * y j ≤ 1
    constructor
    · exact add_nonneg (mul_nonneg ha hx.1) (mul_nonneg hb hy.1)
    · calc
        a * x j + b * y j ≤ a * 1 + b * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2 ha)
            (mul_le_mul_of_nonneg_left hy.2 hb)
        _ = 1 := by simpa using hab
  have hslab : convexHull ℝ (Set.range (cpyr d h)) ⊆
      {x : EuclideanSpace ℝ (Fin d) | 0 ≤ x j ∧ x j ≤ 1} := by
    apply convexHull_min _ hconv
    rintro _ ⟨i, rfl⟩
    by_cases hi : (i : ℕ) = d
    · have hv : cpyr d h i j = 1 / (2 * ((d : ℝ) - 1)) := by
        simp [cpyr, hi, j, show 1 ≠ d by omega]
      change 0 ≤ cpyr d h i j ∧ cpyr d h i j ≤ 1
      rw [hv]
      exact ⟨hq0, hq1⟩
    · simp only [Set.mem_ofPred_eq, cpyr, hi, ↓reduceIte, PiLp.toLp_apply]
      split_ifs <;> norm_num
  unfold inradius
  apply csSup_le
  · refine ⟨0, cpyr d h (Fin.last d), ?_⟩
    rw [closedBall_zero]
    exact singleton_subset_iff.mpr
      (subset_convexHull ℝ _ (mem_range_self (Fin.last d)))
  · rintro s ⟨c, hc⟩
    by_cases hs : 0 ≤ s
    · let u : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single j s
      have hu : ‖u‖ = s := by
        simp [u, PiLp.norm_single, Real.norm_eq_abs, abs_of_nonneg hs]
      have hp : c + u ∈ closedBall c s := by
        simpa [mem_closedBall, dist_eq_norm, hu] using le_refl s
      have hm : c - u ∈ closedBall c s := by
        simpa [mem_closedBall, dist_eq_norm, hu] using le_refl s
      have hp' := (hslab (hc hp)).2
      have hm' := (hslab (hc hm)).1
      change c j + u j ≤ 1 at hp'
      change 0 ≤ c j - u j at hm'
      have huj : u j = s := by simp [u, PiLp.single_apply]
      rw [huj] at hp' hm'
      linarith
    · linarith [le_of_not_ge hs]

/-- Q9: the circumradius of a corner pyramid is at least `h / 2` (the apex is at distance `≥ h` from the
origin vertex). -/
theorem cpyr_R_ge_half {d : ℕ} (hd : 2 ≤ d) {h : ℝ} (hh : 0 < h) :
    h / 2 ≤ (⟨cpyr d h, cpyr_ai hd hh.ne'⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius := by
  let s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d :=
    ⟨cpyr d h, cpyr_ai hd hh.ne'⟩
  let k : Fin d := ⟨d - 1, by omega⟩
  let o : Fin (d + 1) := ⟨d - 1, by omega⟩
  have ho : s.points o = 0 := CodexW52214.origin hd h
  have ha : cpyr d h (Fin.last d) k = h := by
    simp [CodexW52214.apex hd h, k]
  have hlo : h ≤ ‖cpyr d h (Fin.last d)‖ := by
    have hb := PiLp.norm_apply_le (cpyr d h (Fin.last d)) k
    simpa only [ha, Real.norm_eq_abs, abs_of_pos hh] using hb
  have hup : ‖cpyr d h (Fin.last d)‖ ≤ s.circumradius + s.circumradius := by
    have ht := dist_triangle (s.points (Fin.last d)) s.circumcenter (s.points o)
    rw [s.dist_circumcenter_eq_circumradius,
      s.dist_circumcenter_eq_circumradius', ho, dist_zero_right] at ht
    exact ht
  change h / 2 ≤ s.circumradius
  linarith

/-- **The order `ρ^(d−1)` of the lower bound is attained** (tall corner pyramids): simplices with
`ρ → 0` and `σ_min ≤ K ρ^(d−1)`. -/
theorem lower_order_attained {d : ℕ} (hd : 2 ≤ d) :
    ∃ K : ℝ, ∀ ε : ℝ, 0 < ε → ∃ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v),
      inradius v / (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius < ε ∧
      minSolidAngle v ≤
        K * (inradius v / (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) ^ (d - 1) := by
  classical
  obtain ⟨r₀, hr₀, hr⟩ := cpyr_inradius_ge hd
  obtain ⟨C, hC⟩ := cpyr_apex_le hd
  refine ⟨max C 0 / r₀ ^ (d - 1), ?_⟩
  intro ε hε
  let h : ℝ := max (d : ℝ) (max 1 (2 / ε))
  have hhd : (d : ℝ) ≤ h := le_max_left _ _
  have hh1 : 1 ≤ h := (le_max_left _ _).trans (le_max_right _ _)
  have hhε : 2 / ε ≤ h := (le_max_right _ _).trans (le_max_right _ _)
  have hh : 0 < h := lt_of_lt_of_le zero_lt_one hh1
  let v := cpyr d h
  have hv : AffineIndependent ℝ v := cpyr_ai hd hh.ne'
  let R := (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius
  have hR : 0 < R := circumradius_pos' (by omega) v hv
  have hRh : R ≤ h := cpyr_R_le hd hh hhd
  have hhR : h / 2 ≤ R := cpyr_R_ge_half hd hh
  have hrr : r₀ ≤ inradius v := hr h hh1
  have hratio : r₀ / h ≤ inradius v / R := by
    calc
      r₀ / h ≤ r₀ / R := div_le_div_of_nonneg_left hr₀.le hR hRh
      _ ≤ inradius v / R := div_le_div_of_nonneg_right hrr hR.le
  refine ⟨v, hv, ?_, ?_⟩
  · change inradius v / R < ε
    have hsmall : 1 / h ≤ ε / 2 := by
      apply (div_le_iff₀ hh).mpr
      have ht : 2 ≤ h * ε := (div_le_iff₀ hε).mp hhε
      nlinarith
    calc
      inradius v / R ≤ (1 / 2) / R :=
        div_le_div_of_nonneg_right (cpyr_inradius_le_half hd h) hR.le
      _ ≤ (1 / 2) / (h / 2) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hhR
      _ = 1 / h := by ring
      _ ≤ ε / 2 := hsmall
      _ < ε := by linarith
  · change minSolidAngle v ≤ max C 0 / r₀ ^ (d - 1) * (inradius v / R) ^ (d - 1)
    have hmin : minSolidAngle v ≤ solidAngle v (Fin.last d) := by
      apply ciInf_le
      refine ⟨0, ?_⟩
      rintro _ ⟨i, rfl⟩
      exact ENNReal.toReal_nonneg
    have hpower : (r₀ / h) ^ (d - 1) ≤ (inradius v / R) ^ (d - 1) :=
      pow_le_pow_left₀ (div_pos hr₀ hh).le hratio _
    calc
      minSolidAngle v ≤ solidAngle v (Fin.last d) := hmin
      _ ≤ C / h ^ (d - 1) := hC h hhd
      _ ≤ max C 0 / h ^ (d - 1) :=
        div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)
      _ = max C 0 / r₀ ^ (d - 1) * (r₀ / h) ^ (d - 1) := by
        rw [div_pow]
        field_simp
      _ ≤ max C 0 / r₀ ^ (d - 1) * (inradius v / R) ^ (d - 1) :=
        mul_le_mul_of_nonneg_left hpower (by positivity)

/-- **The order `√ρ` of the upper bound is attained** (flat corner pyramids): simplices with `ρ → 0`
and `k √ρ ≤ σ_min`. -/
theorem upper_order_attained {d : ℕ} (hd : 2 ≤ d) :
    ∃ k : ℝ, 0 < k ∧ ∀ ε : ℝ, 0 < ε → ∃ (v : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) (hv : AffineIndependent ℝ v),
      inradius v / (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius < ε ∧
      k * Real.sqrt (inradius v /
          (⟨v, hv⟩ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius) ≤ minSolidAngle v := by
  obtain ⟨c, h₀, hc, hh₀, hflat⟩ := cpyr_flat_ge hd
  obtain ⟨a, h₁, ha, hh₁, hrad⟩ := cpyr_R_ge hd
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  refine ⟨c * Real.sqrt a, mul_pos hc hsa, ?_⟩
  intro ε hε
  let h : ℝ := min h₀ (min h₁ (Real.sqrt (a * ε) / 2))
  have hh : 0 < h := lt_min hh₀ (lt_min hh₁ (by positivity))
  have hhflat : h ≤ h₀ := min_le_left _ _
  have hhrad : h ≤ h₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hhsmall : h ≤ Real.sqrt (a * ε) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hv := cpyr_ai hd hh.ne'
  let R := (⟨cpyr d h, hv⟩ :
    Affine.Simplex ℝ (EuclideanSpace ℝ (Fin d)) d).circumradius
  have hR : 0 < R := circumradius_pos' (by omega) (cpyr d h) hv
  have hRa : a / h ≤ R := hrad h hh hhrad
  have hρ : inradius (cpyr d h) / R ≤ h ^ 2 / a := by
    calc
      _ ≤ h / R := div_le_div_of_nonneg_right (cpyr_inradius_le hd hh) hR.le
      _ ≤ h / (a / h) := div_le_div_of_nonneg_left hh.le (div_pos ha hh) hRa
      _ = h ^ 2 / a := by field_simp
  have hsq : h ^ 2 ≤ a * ε / 4 := by
    have hs := mul_self_le_mul_self hh.le hhsmall
    have he := Real.sq_sqrt (mul_pos ha hε).le
    nlinarith
  refine ⟨cpyr d h, hv, ?_, ?_⟩
  · change inradius (cpyr d h) / R < ε
    calc
      _ ≤ h ^ 2 / a := hρ
      _ ≤ ε / 4 := (div_le_iff₀ ha).2 (by nlinarith [hsq])
      _ < ε := by linarith
  · change (c * Real.sqrt a) * Real.sqrt (inradius (cpyr d h) / R) ≤
      minSolidAngle (cpyr d h)
    have hsqrt : Real.sqrt (inradius (cpyr d h) / R) ≤ h / Real.sqrt a := by
      calc
        _ ≤ Real.sqrt (h ^ 2 / a) := Real.sqrt_le_sqrt hρ
        _ = h / Real.sqrt a := by rw [Real.sqrt_div (sq_nonneg h), Real.sqrt_sq hh.le]
    calc
      _ ≤ (c * Real.sqrt a) * (h / Real.sqrt a) :=
        mul_le_mul_of_nonneg_left hsqrt (mul_pos hc hsa).le
      _ = c * h := by field_simp
      _ ≤ minSolidAngle (cpyr d h) := le_ciInf (hflat h hh hhflat)

end SolidAngle.Simplex
