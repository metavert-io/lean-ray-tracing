/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib

/-!
# Refraction

Snell's law in vector form and what follows from it, for ray-tracing problems. Only `import Mathlib`
is needed. Sections 1 to 6 work in any real inner product space `V`; sections 7 to 9 in
`E3 = EuclideanSpace ℝ (Fin 3)`.

1. **Vector Snell law.** `IsRefraction n₁ n₂ ν t₁ t₂`: unit directions crossing the interface with
   unit normal `ν` along `ν`, with `n₂ t₂ − n₁ t₁ ∈ ℝ ν`. Equivalent to the conservation of the
   tangential momentum `n tang ν t` (`isRefraction_iff_tang`, `tang ν t = t − ⟪t, ν⟫ ν`), gives the
   scalar law `n₁ sin θ₁ = n₂ sin θ₂` (`IsRefraction.sin`), the explicit refracted direction
   `refractDir` with existence below the critical angle and uniqueness, total internal reflection
   (`no_refraction_of_tir`, `exists_isRefraction_iff`), normal incidence and equal indices (no
   deflection), reversibility, the refraction impulse
   `n₂ t₂ − n₁ t₁ = (n₂² − n₁²)/(n₂ cos θ₂ + n₁ cos θ₁) ν` and the deflection bound
   `‖t₂ − t₁‖ ≤ |n₂ − n₁|/n₁ (1 + (n₁ + n₂)/(n₁ cos θ₁))`.
2. **Fermat at a planar interface.** Snell at `X` makes `A → X → B` the shortest broken path through
   the plane (`fermat_of_snell`, a Cauchy–Schwarz argument, no calculus); conversely a shortest
   broken path obeys Snell (`snell_of_fermat`, `isRefraction_of_fermat`).
3. **Fermat for polylines.** A polyline obeying Snell at every vertex is shortest among all
   polylines with the same endpoints and vertices on the same planes (`fermat_polyline`).
4. **Parallel slabs.** Tangential momentum is conserved (`tang_conserved`), the direction is
   restored when the index returns to its starting value (`slabs_dir_eq`), the exit point
   (`slabs_exit`) and the lateral shift of one slab (`slab_shift`).
5. **Thin prisms.** The deviation is a sum of two normal impulses (`prism_impulse`) and is at most
   `4 |n − 1| ‖ν₁ − ν₂‖ / c₀²` (`prism_deviation_le`).
6. **Layered media.** The discrete ray is explicit, `n t = K + √(n² − ‖K‖²) ν` (`layered_dir`),
   the discrete ray equation `Δ(n t) = Δ√(n² − ‖K‖²) ν` (`discrete_ray_eq`), the drift per layer
   (`layer_drift`), the gradient of a stratified index (`gradient_stratified`), the continuous
   first integral `n sin θ = const` along the ray equation (`ray_eq_tang_const`), and the
   continuum limit in graph form (`drift_slope_lip`, `drift_close`): step profiles uniformly close
   to a smooth one give uniformly close rays, away from turning points.
7. **Step media and Snell rays** in `E3`: `IsStepMedium` (a step function on a locally finite
   partition into convex polyhedral cells of small diameter) and `IsSnellRay` (piecewise straight,
   refracted by the vector law at finitely many locally planar crossings, crossing cosines at least
   `δ`); `isRefraction_of_crossing` links a crossing to `IsRefraction`.
8. **Dyadic meshes and resonant rays.** Half-open dyadic cubes (`cube k a`, `idx`, `ctr`) form
   nested polyhedral step media for every cube-constant index (`isStepMedium_cubeStep`, `refines`),
   with `‖cubeStep k f − f‖ ≤ 2K/2ᵏ` for `K`-Lipschitz `f`. The line `(s, 1/3, 1/3)` is a Snell ray
   of EVERY index that is constant on the dyadic cubes (`isSnellRay_ray`): it meets the faces
   `x₀ = j 2⁻ᵏ` at normal incidence and never meets the other faces, because `1/3` is not dyadic
   (`third_floor`).
9. **Snell rays need not converge to rays** (`not_rayEquationFromSnell`, built for mo-500956): for
   `n = 2 + sin(x₀ + x₁)/2` the resonant line is a Snell ray of every cell-centre approximation but
   misses the transverse part of `∇n`, so it does not solve `d/ds (n x′) = ∇n`.
-/

namespace Refraction

open Set Filter Topology Metric
open scoped RealInnerProductSpace ContDiff

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-! ## 1. The vector form of Snell's law -/

/-- The part of `t` along the plane with unit normal `ν`: `t − ⟪t, ν⟫ ν`. -/
def tang (ν t : V) : V := t - ⟪t, ν⟫ • ν

/-- Snell's law in vector form: unit directions `t₁` (index `n₁`) and `t₂` (index `n₂`) both cross
the interface with normal `ν` in the direction of `ν`, and `n₂ t₂ − n₁ t₁` is a multiple of `ν`. -/
def IsRefraction (n₁ n₂ : ℝ) (ν t₁ t₂ : V) : Prop :=
  ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ 0 < ⟪t₁, ν⟫ ∧ 0 < ⟪t₂, ν⟫ ∧ ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • ν

/-- The refracted direction: `r t + (√(1 − r² (1 − c²)) − r c) ν` with `r = n₁/n₂`, `c = ⟪t, ν⟫`. -/
noncomputable def refractDir (n₁ n₂ : ℝ) (ν t : V) : V :=
  (n₁ / n₂) • t + (Real.sqrt (1 - (n₁ / n₂) ^ 2 * (1 - ⟪t, ν⟫ ^ 2)) - n₁ / n₂ * ⟪t, ν⟫) • ν

lemma tang_add (ν a b : V) : tang ν (a + b) = tang ν a + tang ν b := by
  simp only [tang, inner_add_left, add_smul]
  abel

lemma tang_sub (ν a b : V) : tang ν (a - b) = tang ν a - tang ν b := by
  simp only [tang, inner_sub_left, sub_smul]
  abel

lemma tang_smul (ν : V) (c : ℝ) (a : V) : tang ν (c • a) = c • tang ν a := by
  simp only [tang, real_inner_smul_left, smul_sub, mul_smul]

lemma inner_tang (ν t : V) (hν : ‖ν‖ = 1) : ⟪tang ν t, ν⟫ = 0 := by
  rw [tang, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow,
    mul_one, sub_self]

lemma tang_smul_self (ν : V) (hν : ‖ν‖ = 1) (c : ℝ) : tang ν (c • ν) = 0 := by
  rw [tang, real_inner_smul_left, real_inner_self_eq_norm_sq, hν, one_pow, mul_one, sub_self]

lemma tang_add_inner (ν t : V) : tang ν t + ⟪t, ν⟫ • ν = t := by
  rw [tang, sub_add_cancel]

lemma norm_tang_sq (ν t : V) (hν : ‖ν‖ = 1) : ‖tang ν t‖ ^ 2 = ‖t‖ ^ 2 - ⟪t, ν⟫ ^ 2 := by
  rw [tang, norm_sub_sq_real, real_inner_smul_right, norm_smul, hν, mul_one, Real.norm_eq_abs,
    sq_abs]
  ring

lemma tang_eq_zero_iff (ν v : V) (hν : ‖ν‖ = 1) : tang ν v = 0 ↔ ∃ μ : ℝ, v = μ • ν := by
  constructor
  · intro h
    refine ⟨⟪v, ν⟫, ?_⟩
    have e := tang_add_inner ν v
    rw [h, zero_add] at e
    exact e.symm
  · rintro ⟨μ, rfl⟩
    exact tang_smul_self ν hν μ

/-- Two unit vectors crossing the plane the same way with the same tangential part are equal. -/
lemma eq_of_tang_eq (ν t₁ t₂ : V) (hν : ‖ν‖ = 1) (h₁ : ‖t₁‖ = 1) (h₂ : ‖t₂‖ = 1)
    (hc₁ : 0 < ⟪t₁, ν⟫) (hc₂ : 0 < ⟪t₂, ν⟫) (h : tang ν t₁ = tang ν t₂) : t₁ = t₂ := by
  have e1 := norm_tang_sq ν t₁ hν
  have e2 := norm_tang_sq ν t₂ hν
  rw [h, h₁] at e1
  rw [h₂] at e2
  have hsq : ⟪t₁, ν⟫ ^ 2 = ⟪t₂, ν⟫ ^ 2 := by linarith
  have hc : ⟪t₁, ν⟫ = ⟪t₂, ν⟫ := (sq_eq_sq₀ hc₁.le hc₂.le).1 hsq
  calc t₁ = tang ν t₁ + ⟪t₁, ν⟫ • ν := (tang_add_inner ν t₁).symm
    _ = tang ν t₂ + ⟪t₂, ν⟫ • ν := by rw [h, hc]
    _ = t₂ := tang_add_inner ν t₂

/-- Snell's law is the conservation of the tangential part of `n t`. -/
theorem isRefraction_iff_tang (n₁ n₂ : ℝ) (ν t₁ t₂ : V) (hν : ‖ν‖ = 1) :
    IsRefraction n₁ n₂ ν t₁ t₂ ↔ ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ 0 < ⟪t₁, ν⟫ ∧ 0 < ⟪t₂, ν⟫ ∧
      n₂ • tang ν t₂ = n₁ • tang ν t₁ := by
  have key : (∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • ν) ↔ n₂ • tang ν t₂ = n₁ • tang ν t₁ := by
    rw [← tang_eq_zero_iff ν (n₂ • t₂ - n₁ • t₁) hν, tang_sub, tang_smul, tang_smul, sub_eq_zero]
  unfold IsRefraction
  rw [key]

/-- For unit vectors, the sine of the angle with the normal is the length of the tangential part. -/
lemma sin_angle_eq_norm_tang (ν t : V) (hν : ‖ν‖ = 1) (ht : ‖t‖ = 1) :
    Real.sin (InnerProductGeometry.angle t ν) = ‖tang ν t‖ := by
  rw [InnerProductGeometry.angle, hν, ht, mul_one, div_one, Real.sin_arccos,
    ← Real.sqrt_sq (norm_nonneg (tang ν t)), norm_tang_sq ν t hν, ht, one_pow]

/-- The scalar form of Snell's law, `n₁ sin θ₁ = n₂ sin θ₂`. -/
theorem IsRefraction.sin (n₁ n₂ : ℝ) (ν t₁ t₂ : V) (hν : ‖ν‖ = 1) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂)
    (h : IsRefraction n₁ n₂ ν t₁ t₂) :
    n₁ * Real.sin (InnerProductGeometry.angle t₁ ν) =
      n₂ * Real.sin (InnerProductGeometry.angle t₂ ν) := by
  obtain ⟨h1, h2, _, _, hh⟩ := (isRefraction_iff_tang n₁ n₂ ν t₁ t₂ hν).1 h
  rw [sin_angle_eq_norm_tang ν t₁ hν h1, sin_angle_eq_norm_tang ν t₂ hν h2]
  have e := congrArg norm hh
  rw [norm_smul, norm_smul, Real.norm_of_nonneg h₁, Real.norm_of_nonneg h₂] at e
  exact e.symm

lemma norm_sq_smul_add_smul (ν t : V) (hν : ‖ν‖ = 1) (a b : ℝ) :
    ‖a • t + b • ν‖ ^ 2 = a ^ 2 * ‖t‖ ^ 2 + 2 * a * b * ⟪t, ν⟫ + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, hν, real_inner_smul_left, real_inner_smul_right,
    Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_one, sq_abs, sq_abs]
  ring

lemma inner_smul_add_smul (ν t : V) (hν : ‖ν‖ = 1) (a b : ℝ) :
    ⟪a • t + b • ν, ν⟫ = a * ⟪t, ν⟫ + b := by
  rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν]
  ring

/-- Below the critical angle, `refractDir` is a refracted direction. -/
theorem isRefraction_refractDir (n₁ n₂ : ℝ) (ν t : V) (hν : ‖ν‖ = 1) (ht : ‖t‖ = 1)
    (hc : 0 < ⟪t, ν⟫) (h₁ : 0 < n₁) (h₂ : 0 < n₂) (hcrit : n₁ ^ 2 * (1 - ⟪t, ν⟫ ^ 2) < n₂ ^ 2) :
    IsRefraction n₁ n₂ ν t (refractDir n₁ n₂ ν t) := by
  have hn2 : n₂ ≠ 0 := h₂.ne'
  have hD : 0 < 1 - (n₁ / n₂) ^ 2 * (1 - ⟪t, ν⟫ ^ 2) := by
    have h3 : (n₁ / n₂) ^ 2 * (1 - ⟪t, ν⟫ ^ 2) < 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_lt_one (by positivity)]
      exact hcrit
    linarith
  refine ⟨ht, ?_, hc, ?_, ?_⟩
  · apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1
    unfold refractDir
    rw [norm_sq_smul_add_smul ν t hν, ht]
    have hs := Real.sq_sqrt hD.le
    linear_combination hs
  · unfold refractDir
    rw [inner_smul_add_smul ν t hν]
    have := Real.sqrt_pos.2 hD
    linarith
  · refine ⟨n₂ * (Real.sqrt (1 - (n₁ / n₂) ^ 2 * (1 - ⟪t, ν⟫ ^ 2)) - n₁ / n₂ * ⟪t, ν⟫), ?_⟩
    have hr : n₂ * (n₁ / n₂) = n₁ := by field_simp
    unfold refractDir
    rw [smul_add, smul_smul, smul_smul, hr]
    abel

/-- The refracted direction is unique. -/
theorem IsRefraction.eq_refractDir (n₁ n₂ : ℝ) (ν t₁ t₂ : V) (hν : ‖ν‖ = 1) (h₂ : 0 < n₂)
    (h : IsRefraction n₁ n₂ ν t₁ t₂) : t₂ = refractDir n₁ n₂ ν t₁ := by
  obtain ⟨h1, h2, hc1, hc2, μ, hμ⟩ := h
  have hn2 : n₂ ≠ 0 := h₂.ne'
  have ht2 : t₂ = (n₁ / n₂) • t₁ + (μ / n₂) • ν := by
    have e : n₂ • t₂ = n₁ • t₁ + μ • ν := by rw [← hμ]; abel
    rw [div_eq_inv_mul, div_eq_inv_mul, ← smul_smul, ← smul_smul, ← smul_add, ← e, smul_smul,
      inv_mul_cancel₀ hn2, one_smul]
  have hc2' : ⟪t₂, ν⟫ = n₁ / n₂ * ⟪t₁, ν⟫ + μ / n₂ := by
    rw [ht2, inner_smul_add_smul ν t₁ hν]
  have hn : ‖t₂‖ ^ 2 = (n₁ / n₂) ^ 2 * ‖t₁‖ ^ 2 + 2 * (n₁ / n₂) * (μ / n₂) * ⟪t₁, ν⟫ +
      (μ / n₂) ^ 2 := by
    rw [ht2, norm_sq_smul_add_smul ν t₁ hν]
  rw [h1, h2] at hn
  have hD : 1 - (n₁ / n₂) ^ 2 * (1 - ⟪t₁, ν⟫ ^ 2) = (n₁ / n₂ * ⟪t₁, ν⟫ + μ / n₂) ^ 2 := by
    linear_combination hn
  have hS : Real.sqrt (1 - (n₁ / n₂) ^ 2 * (1 - ⟪t₁, ν⟫ ^ 2)) = n₁ / n₂ * ⟪t₁, ν⟫ + μ / n₂ := by
    rw [hD]
    exact Real.sqrt_sq (by rw [← hc2']; exact hc2.le)
  rw [ht2]
  unfold refractDir
  rw [hS]
  congr 2
  ring

/-- Total internal reflection: beyond the critical angle (`n₁ sin θ₁ > n₂`) no unit vector at all
satisfies `n₂ t₂ − n₁ t₁ ∈ ℝ ν`, so there is no refracted ray. -/
theorem no_refraction_of_tir (n₁ n₂ : ℝ) (ν t₁ : V) (hν : ‖ν‖ = 1) (ht : ‖t₁‖ = 1)
    (htir : n₂ ^ 2 < n₁ ^ 2 * (1 - ⟪t₁, ν⟫ ^ 2)) :
    ¬ ∃ t₂ : V, ‖t₂‖ = 1 ∧ ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • ν := by
  rintro ⟨t₂, h2, μ, hμ⟩
  have key : n₂ • tang ν t₂ = n₁ • tang ν t₁ := by
    have e := congrArg (tang ν) hμ
    rw [tang_sub, tang_smul, tang_smul, tang_smul_self ν hν] at e
    exact sub_eq_zero.1 e
  have e := congrArg (fun v => ‖v‖ ^ 2) key
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at e
  rw [norm_tang_sq ν t₂ hν, norm_tang_sq ν t₁ hν, h2, ht] at e
  nlinarith [mul_nonneg (sq_nonneg n₂) (sq_nonneg ⟪t₂, ν⟫)]

/-- A refracted ray exists exactly below the critical angle. -/
theorem exists_isRefraction_iff (n₁ n₂ : ℝ) (ν t : V) (hν : ‖ν‖ = 1) (ht : ‖t‖ = 1)
    (hc : 0 < ⟪t, ν⟫) (h₁ : 0 < n₁) (h₂ : 0 < n₂) :
    (∃ t₂ : V, IsRefraction n₁ n₂ ν t t₂) ↔ n₁ ^ 2 * (1 - ⟪t, ν⟫ ^ 2) < n₂ ^ 2 := by
  constructor
  · rintro ⟨t₂, h⟩
    obtain ⟨_, h2, _, hc2, hh⟩ := (isRefraction_iff_tang n₁ n₂ ν t t₂ hν).1 h
    have e := congrArg (fun v => ‖v‖ ^ 2) hh
    simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at e
    rw [norm_tang_sq ν t₂ hν, norm_tang_sq ν t hν, h2, ht] at e
    have hp : 0 < n₂ ^ 2 * ⟪t₂, ν⟫ ^ 2 := mul_pos (pow_pos h₂ 2) (pow_pos hc2 2)
    nlinarith
  · intro hcrit
    exact ⟨_, isRefraction_refractDir n₁ n₂ ν t hν ht hc h₁ h₂ hcrit⟩

/-- At normal incidence the ray goes straight on. -/
theorem isRefraction_normal (n₁ n₂ : ℝ) (ν : V) (hν : ‖ν‖ = 1) : IsRefraction n₁ n₂ ν ν ν := by
  have h : (0 : ℝ) < ⟪ν, ν⟫ := by
    rw [real_inner_self_eq_norm_sq, hν]
    norm_num
  exact ⟨hν, hν, h, h, n₂ - n₁, by rw [sub_smul]⟩

theorem IsRefraction.eq_of_normal (n₁ n₂ : ℝ) (ν t₂ : V) (hν : ‖ν‖ = 1) (h₂ : 0 < n₂)
    (h : IsRefraction n₁ n₂ ν ν t₂) : t₂ = ν := by
  obtain ⟨_, h2, hc1, hc2, hh⟩ := (isRefraction_iff_tang n₁ n₂ ν ν t₂ hν).1 h
  have hνν : tang ν ν = 0 := by
    have e := tang_smul_self ν hν 1
    rwa [one_smul] at e
  rw [hνν, smul_zero] at hh
  have ht : tang ν t₂ = 0 := by
    rcases smul_eq_zero.1 hh with h0 | h0
    · exact absurd h0 h₂.ne'
    · exact h0
  exact eq_of_tang_eq ν t₂ ν hν h2 hν hc2 hc1 (by rw [ht, hνν])

/-- Equal indices: no deflection. -/
theorem IsRefraction.eq_of_same (n : ℝ) (ν t₁ t₂ : V) (hν : ‖ν‖ = 1) (hn : 0 < n)
    (h : IsRefraction n n ν t₁ t₂) : t₂ = t₁ := by
  obtain ⟨h1, h2, hc1, hc2, hh⟩ := (isRefraction_iff_tang n n ν t₁ t₂ hν).1 h
  have e : tang ν t₂ = tang ν t₁ := by
    have e' := congrArg (fun v => n⁻¹ • v) hh
    simp only [smul_smul, inv_mul_cancel₀ hn.ne', one_smul] at e'
    exact e'
  exact eq_of_tang_eq ν t₂ t₁ hν h2 h1 hc2 hc1 e

/-- Reversibility of light paths. -/
theorem IsRefraction.reverse (n₁ n₂ : ℝ) (ν t₁ t₂ : V) (h : IsRefraction n₁ n₂ ν t₁ t₂) :
    IsRefraction n₂ n₁ (-ν) (-t₂) (-t₁) := by
  obtain ⟨h1, h2, hc1, hc2, μ, hμ⟩ := h
  refine ⟨by rwa [norm_neg], by rwa [norm_neg], by rwa [inner_neg_neg], by rwa [inner_neg_neg],
    -μ, ?_⟩
  rw [neg_smul_neg, ← hμ, smul_neg, smul_neg]
  abel

/-- The refraction impulse: `n t` jumps along the normal by `(n₂² − n₁²)/(n₂ cos θ₂ + n₁ cos θ₁)`. -/
theorem IsRefraction.impulse (n₁ n₂ : ℝ) (ν t₁ t₂ : V) (hν : ‖ν‖ = 1) (h₁ : 0 < n₁) (h₂ : 0 < n₂)
    (h : IsRefraction n₁ n₂ ν t₁ t₂) :
    n₂ • t₂ - n₁ • t₁ = ((n₂ ^ 2 - n₁ ^ 2) / (n₂ * ⟪t₂, ν⟫ + n₁ * ⟪t₁, ν⟫)) • ν := by
  obtain ⟨h1, h2, hc1, hc2, hh⟩ := (isRefraction_iff_tang n₁ n₂ ν t₁ t₂ hν).1 h
  obtain ⟨_, _, _, _, μ, hμ⟩ := h
  have hμ' : μ = n₂ * ⟪t₂, ν⟫ - n₁ * ⟪t₁, ν⟫ := by
    have e := congrArg (fun v => ⟪v, ν⟫) hμ
    simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hν] at e
    linarith
  have e := congrArg (fun v => ‖v‖ ^ 2) hh
  simp only [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs] at e
  rw [norm_tang_sq ν t₂ hν, norm_tang_sq ν t₁ hν, h2, h1] at e
  have hpos : 0 < n₂ * ⟪t₂, ν⟫ + n₁ * ⟪t₁, ν⟫ := by
    have := mul_pos h₂ hc2
    have := mul_pos h₁ hc1
    linarith
  rw [hμ]
  congr 1
  rw [eq_div_iff hpos.ne', hμ']
  linear_combination -e

/-- Deflection bound: a small index jump deflects a ray little unless it is near grazing. -/
theorem IsRefraction.norm_sub_le (n₁ n₂ : ℝ) (ν t₁ t₂ : V) (hν : ‖ν‖ = 1) (h₁ : 0 < n₁)
    (h₂ : 0 < n₂) (h : IsRefraction n₁ n₂ ν t₁ t₂) :
    ‖t₂ - t₁‖ ≤ |n₂ - n₁| / n₁ * (1 + (n₁ + n₂) / (n₁ * ⟪t₁, ν⟫)) := by
  have himp := IsRefraction.impulse n₁ n₂ ν t₁ t₂ hν h₁ h₂ h
  obtain ⟨h1, h2, hc1, hc2, _⟩ := h
  set μ := (n₂ ^ 2 - n₁ ^ 2) / (n₂ * ⟪t₂, ν⟫ + n₁ * ⟪t₁, ν⟫) with hμdef
  have hn1c : 0 < n₁ * ⟪t₁, ν⟫ := mul_pos h₁ hc1
  have hn2c : 0 < n₂ * ⟪t₂, ν⟫ := mul_pos h₂ hc2
  have hD : 0 < n₂ * ⟪t₂, ν⟫ + n₁ * ⟪t₁, ν⟫ := by linarith
  have hμabs : |μ| ≤ |n₂ - n₁| * (n₁ + n₂) / (n₁ * ⟪t₁, ν⟫) := by
    rw [hμdef, abs_div, abs_of_pos hD]
    have e : |n₂ ^ 2 - n₁ ^ 2| = |n₂ - n₁| * (n₁ + n₂) := by
      rw [show n₂ ^ 2 - n₁ ^ 2 = (n₂ - n₁) * (n₁ + n₂) by ring, abs_mul,
        abs_of_pos (by linarith : 0 < n₁ + n₂)]
    rw [e]
    exact div_le_div_of_nonneg_left (by positivity) hn1c (by linarith)
  have hkey : n₁ • (t₂ - t₁) = μ • ν - (n₂ - n₁) • t₂ := by
    rw [← himp, smul_sub, sub_smul]
    abel
  have hnorm : n₁ * ‖t₂ - t₁‖ ≤ |μ| + |n₂ - n₁| := by
    have e := congrArg norm hkey
    rw [norm_smul, Real.norm_of_nonneg h₁.le] at e
    rw [e]
    calc ‖μ • ν - (n₂ - n₁) • t₂‖ ≤ ‖μ • ν‖ + ‖(n₂ - n₁) • t₂‖ := _root_.norm_sub_le _ _
      _ = |μ| + |n₂ - n₁| := by
        rw [norm_smul, norm_smul, hν, h2, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one]
  rw [div_mul_eq_mul_div, le_div_iff₀ h₁]
  have e : |n₂ - n₁| * (1 + (n₁ + n₂) / (n₁ * ⟪t₁, ν⟫)) =
      |n₂ - n₁| + |n₂ - n₁| * (n₁ + n₂) / (n₁ * ⟪t₁, ν⟫) := by ring
  rw [e]
  linarith

/-! ## 2. Fermat's principle at a planar interface -/

/-- Optical length `n₁ |X − A| + n₂ |B − X|` of the broken path `A → X → B`. -/
noncomputable def opticalLength2 (n₁ n₂ : ℝ) (A B X : V) : ℝ := n₁ * ‖X - A‖ + n₂ * ‖B - X‖

/-- The unit direction from `P` to `Q` (zero if `P = Q`). -/
noncomputable def unitDir (P Q : V) : V := ‖Q - P‖⁻¹ • (Q - P)

/-- Snell's law at `X` makes `A → X → B` the shortest broken path through the plane `⟪Y − X, ν⟫ = 0`
(Fermat's principle; only the parallel condition is needed). -/
theorem fermat_of_snell (n₁ n₂ : ℝ) (ν A B X : V) (h₁ : 0 ≤ n₁) (h₂ : 0 ≤ n₂)
    (hsnell : ∃ μ : ℝ, n₂ • unitDir X B - n₁ • unitDir A X = μ • ν) (Y : V)
    (hY : ⟪Y - X, ν⟫ = 0) : opticalLength2 n₁ n₂ A B X ≤ opticalLength2 n₁ n₂ A B Y := by
  have hnorm (P Q : V) : ‖unitDir P Q‖ ≤ 1 := by
    by_cases h : Q - P = 0
    · simp [unitDir, h]
    · exact le_of_eq (norm_smul_inv_norm (𝕜 := ℝ) h)
  have hbound (P Q w : V) : ⟪unitDir P Q, w⟫ ≤ ‖w‖ := by
    calc
      ⟪unitDir P Q, w⟫ ≤ ‖unitDir P Q‖ * ‖w‖ := real_inner_le_norm _ _
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right (hnorm P Q) (norm_nonneg w)
      _ = ‖w‖ := one_mul _
  have hself (P Q : V) : ⟪unitDir P Q, Q - P⟫ = ‖Q - P‖ := by
    by_cases h : Q - P = 0
    · simp [unitDir, h]
    · rw [unitDir, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hn : ‖Q - P‖ ≠ 0 := norm_ne_zero_iff.mpr h
      field_simp
  obtain ⟨μ, hμ⟩ := hsnell
  have hbal := congrArg (fun v : V => ⟪v, Y - X⟫) hμ
  have horth : ⟪ν, Y - X⟫ = 0 := by
    rw [real_inner_comm, hY]
  simp only [inner_sub_left, real_inner_smul_left, horth, mul_zero] at hbal
  have heq : n₁ * ⟪unitDir A X, Y - A⟫ + n₂ * ⟪unitDir X B, B - Y⟫ =
      opticalLength2 n₁ n₂ A B X := by
    unfold opticalLength2
    rw [← hself A X, ← hself X B]
    simp only [inner_sub_right] at hbal ⊢
    nlinarith [hbal]
  rw [← heq]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (hbound A X (Y - A)) h₁)
    (mul_le_mul_of_nonneg_left (hbound X B (B - Y)) h₂)

namespace CodexW71637

lemma norm_deriv {f : ℝ → V} {f' : V} {x : ℝ}
    (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun t => ‖f t‖) (⟪f x, f'⟫ / ‖f x‖) x := by
  have hd := hf.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))
  simp only [Real.sqrt_sq_eq_abs, abs_norm] at hd
  convert hd using 1
  ring

end CodexW71637

/-- Fermat's principle gives Snell's law: a shortest broken path through the plane refracts there. -/
theorem snell_of_fermat (n₁ n₂ : ℝ) (ν A B X : V) (hν : ‖ν‖ = 1) (hXA : X ≠ A) (hBX : B ≠ X)
    (hmin : ∀ Y : V, ⟪Y - X, ν⟫ = 0 → opticalLength2 n₁ n₂ A B X ≤ opticalLength2 n₁ n₂ A B Y) :
    ∃ μ : ℝ, n₂ • unitDir X B - n₁ • unitDir A X = μ • ν := by
  let v := n₂ • unitDir X B - n₁ • unitDir A X
  let w := tang ν v
  have hw : ⟪w, ν⟫ = 0 := inner_tang ν v hν
  have hn : ⟪ν, w⟫ = 0 := by rw [real_inner_comm]; exact hw
  have hp : HasDerivAt (fun t : ℝ => X + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add X
  have ha : HasDerivAt (fun t : ℝ => ‖X + t • w - A‖)
      (⟪unitDir A X, w⟫) 0 := by
    have hd := CodexW71637.norm_deriv (hp.sub_const A)
      (by simpa using sub_ne_zero.mpr hXA)
    simpa [unitDir, real_inner_smul_left, div_eq_mul_inv, mul_comm] using hd
  have hb : HasDerivAt (fun t : ℝ => ‖B - (X + t • w)‖)
      (-⟪unitDir X B, w⟫) 0 := by
    have hd := CodexW71637.norm_deriv (hp.const_sub B)
      (by simpa using sub_ne_zero.mpr hBX)
    simpa [unitDir, real_inner_smul_left, div_eq_mul_inv, mul_comm] using hd
  have hd : HasDerivAt (fun t : ℝ => opticalLength2 n₁ n₂ A B (X + t • w))
      (n₁ * ⟪unitDir A X, w⟫ - n₂ * ⟪unitDir X B, w⟫) 0 := by
    convert! (ha.const_mul n₁).add (hb.const_mul n₂) using 1 <;>
      simp [opticalLength2, sub_eq_add_neg]
  have hm : IsLocalMin (fun t : ℝ => opticalLength2 n₁ n₂ A B (X + t • w)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simpa using hmin (X + t • w) (by simpa [real_inner_smul_left, hw])
  have hz := hm.hasDerivAt_eq_zero hd
  have hv : ⟪v, w⟫ = 0 := by
    dsimp [v]
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
    linarith
  have hwzero : w = 0 := by
    apply (inner_self_eq_zero (𝕜 := ℝ)).mp
    calc
      ⟪w, w⟫ = ⟪v - ⟪v, ν⟫ • ν, w⟫ := rfl
      _ = 0 := by rw [inner_sub_left, real_inner_smul_left, hv, hn]; ring
  exact (tang_eq_zero_iff ν v hν).mp hwzero

/-- With `A` and `B` on opposite sides of the plane, the shortest broken path is a refraction. -/
theorem isRefraction_of_fermat (n₁ n₂ : ℝ) (ν A B X : V) (hν : ‖ν‖ = 1)
    (hA : ⟪A - X, ν⟫ < 0) (hB : 0 < ⟪B - X, ν⟫)
    (hmin : ∀ Y : V, ⟪Y - X, ν⟫ = 0 → opticalLength2 n₁ n₂ A B X ≤ opticalLength2 n₁ n₂ A B Y) :
    IsRefraction n₁ n₂ ν (unitDir A X) (unitDir X B) := by
  have hXA : X ≠ A := by
    intro h
    subst X
    simpa using hA
  have hBX : B ≠ X := by
    intro h
    subst B
    simpa using hB
  have hXA0 : X - A ≠ 0 := sub_ne_zero.mpr hXA
  have hBX0 : B - X ≠ 0 := sub_ne_zero.mpr hBX
  have hAX : 0 < ⟪X - A, ν⟫ := by
    have hneg : X - A = -(A - X) := by abel
    rw [hneg, inner_neg_left]
    exact neg_pos.mpr hA
  refine ⟨?_, ?_, ?_, ?_, snell_of_fermat n₁ n₂ ν A B X hν hXA hBX hmin⟩
  · exact norm_smul_inv_norm hXA0
  · exact norm_smul_inv_norm hBX0
  · rw [unitDir, real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hXA0)) hAX
  · rw [unitDir, real_inner_smul_left]
    exact mul_pos (inv_pos.mpr (norm_pos_iff.mpr hBX0)) hB

/-! ## 3. Fermat's principle for polylines through planar interfaces -/

/-- Optical length of the polyline `P 0, …, P (m + 1)` with index `n j` on `[P j, P (j + 1)]`. -/
noncomputable def opticalLength (n : ℕ → ℝ) (P : ℕ → V) (m : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (m + 1), n j * ‖P (j + 1) - P j‖

/-- A polyline obeying Snell's law at each interior vertex is shortest among all polylines with
the same endpoints whose `j`-th vertex lies on the same plane (normal `ν j`) as `P j`. -/
theorem fermat_polyline (n : ℕ → ℝ) (P Q ν : ℕ → V) (m : ℕ) (hn : ∀ j, 0 ≤ n j)
    (h0 : Q 0 = P 0) (hm : Q (m + 1) = P (m + 1))
    (hplane : ∀ j ∈ Finset.Icc 1 m, ⟪Q j - P j, ν j⟫ = 0)
    (hsnell : ∀ j ∈ Finset.Icc 1 m, ∃ μ : ℝ,
      n j • unitDir (P j) (P (j + 1)) - n (j - 1) • unitDir (P (j - 1)) (P j) = μ • ν j) :
    opticalLength n P m ≤ opticalLength n Q m := by
  let v : ℕ → V := fun j => n j • unitDir (P j) (P (j + 1))
  let d : ℕ → V := fun j => Q j - P j
  have hd0 : d 0 = 0 := by simp [d, h0]
  have hdm : d (m + 1) = 0 := by simp [d, hm]
  have hnorm (A B : V) : ‖unitDir A B‖ ≤ 1 := by
    by_cases h : B - A = 0
    · simp [unitDir, h]
    · exact le_of_eq (norm_smul_inv_norm h)
  have hself (A B : V) : ⟪unitDir A B, B - A⟫ = ‖B - A‖ := by
    by_cases h : B - A = 0
    · simp [unitDir, h]
    · rw [unitDir, real_inner_smul_left, real_inner_self_eq_norm_sq]
      have hne : ‖B - A‖ ≠ 0 := norm_ne_zero_iff.mpr h
      field_simp
  have hmatch (j : ℕ) (hj : j < m + 1) :
      ⟪v j, d (j + 1)⟫ = ⟪v (j + 1), d (j + 1)⟫ := by
    by_cases he : j = m
    · subst j
      simp [hdm]
    · have hmem : j + 1 ∈ Finset.Icc 1 m := by
        simp only [Finset.mem_Icc]
        omega
      obtain ⟨μ, hμ⟩ := hsnell (j + 1) hmem
      have hv : v (j + 1) - v j = μ • ν (j + 1) := by
        simpa [v] using hμ
      have hp : ⟪ν (j + 1), d (j + 1)⟫ = 0 := by
        rw [real_inner_comm]
        exact hplane (j + 1) hmem
      have ht : ⟪v (j + 1) - v j, d (j + 1)⟫ = 0 := by
        rw [hv, real_inner_smul_left, hp, mul_zero]
      rw [inner_sub_left] at ht
      linarith
  have hsum : (∑ j ∈ Finset.range (m + 1), ⟪v j, d (j + 1) - d j⟫) = 0 := by
    calc
      (∑ j ∈ Finset.range (m + 1), ⟪v j, d (j + 1) - d j⟫) =
          ∑ j ∈ Finset.range (m + 1),
            (⟪v (j + 1), d (j + 1)⟫ - ⟪v j, d j⟫) := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [inner_sub_right, hmatch j (Finset.mem_range.mp hj)]
      _ = ⟪v (m + 1), d (m + 1)⟫ - ⟪v 0, d 0⟫ :=
        Finset.sum_range_sub (fun j => ⟪v j, d j⟫) (m + 1)
      _ = 0 := by simp [hd0, hdm]
  have hbound (j : ℕ) :
      n j * ‖P (j + 1) - P j‖ + ⟪v j, d (j + 1) - d j⟫ ≤
        n j * ‖Q (j + 1) - Q j‖ := by
    have heq : Q (j + 1) - Q j =
        (P (j + 1) - P j) + (d (j + 1) - d j) := by
      dsimp [d]
      abel
    have hle : ⟪unitDir (P j) (P (j + 1)), Q (j + 1) - Q j⟫ ≤
        ‖Q (j + 1) - Q j‖ := by
      calc
        _ ≤ ‖unitDir (P j) (P (j + 1))‖ * ‖Q (j + 1) - Q j‖ :=
          real_inner_le_norm _ _
        _ ≤ 1 * ‖Q (j + 1) - Q j‖ :=
          mul_le_mul_of_nonneg_right (hnorm _ _) (norm_nonneg _)
        _ = _ := one_mul _
    have hh := mul_le_mul_of_nonneg_left hle (hn j)
    rw [heq, inner_add_right, hself, ← heq] at hh
    simpa only [v, real_inner_smul_left, mul_add] using hh
  have htotal := Finset.sum_le_sum (fun j (_ : j ∈ Finset.range (m + 1)) => hbound j)
  rw [Finset.sum_add_distrib, hsum, add_zero] at htotal
  exact htotal

/-! ## 4. Parallel slabs -/

/-- Through parallel interfaces the tangential part of `n t` is conserved. -/
theorem tang_conserved (n : ℕ → ℝ) (ν : V) (t : ℕ → V) (m : ℕ) (hν : ‖ν‖ = 1)
    (h : ∀ j < m, IsRefraction (n j) (n (j + 1)) ν (t j) (t (j + 1))) :
    ∀ j ≤ m, n j • tang ν (t j) = n 0 • tang ν (t 0) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ k ih =>
    obtain ⟨_, _, _, _, hh⟩ := (isRefraction_iff_tang _ _ ν _ _ hν).1 (h k (by omega))
    rw [hh, ih (by omega)]

/-- After a stack of parallel slabs, back in the starting index, the direction is unchanged. -/
theorem slabs_dir_eq (n : ℕ → ℝ) (ν : V) (t : ℕ → V) (m : ℕ) (hν : ‖ν‖ = 1) (hn : 0 < n 0)
    (ht0 : ‖t 0‖ = 1) (hc0 : 0 < ⟪t 0, ν⟫) (hm0 : 0 < m)
    (h : ∀ j < m, IsRefraction (n j) (n (j + 1)) ν (t j) (t (j + 1))) (hnm : n m = n 0) :
    t m = t 0 := by
  have hc := tang_conserved n ν t m hν h m le_rfl
  rw [hnm] at hc
  have htang : tang ν (t m) = tang ν (t 0) := by
    have e' := congrArg (fun v => (n 0)⁻¹ • v) hc
    simp only [smul_smul, inv_mul_cancel₀ hn.ne', one_smul] at e'
    exact e'
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  obtain ⟨_, h2, _, hc2, _⟩ := h k (by omega)
  exact eq_of_tang_eq ν _ _ hν h2 ht0 hc2 hc0 htang

/-- Crossing slabs of thicknesses `d j` along `ν`: the exit point. -/
theorem slabs_exit (ν : V) (P t : ℕ → V) (d : ℕ → ℝ) (m : ℕ)
    (hstep : ∀ j < m, P (j + 1) = P j + (d j / ⟪t j, ν⟫) • t j) :
    P m = P 0 + ∑ j ∈ Finset.range m, (d j / ⟪t j, ν⟫) • t j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ← ih (fun j hj => hstep j (by omega))]
    exact hstep k (by omega)

/-- Lateral shift by one slab of thickness `d` (index `n₂` inside, `n₁` outside): measured along the
exit plane, the emergent point is displaced from where the unrefracted ray would exit by the
tangential vector `d (tan θ₂ − tan θ₁) û`, written `d • (tang t₂ / cos θ₂ − tang t₁ / cos θ₁)`, with
`n₂ tang t₂ = n₁ tang t₁`. -/
theorem slab_shift (n₁ n₂ d : ℝ) (ν t₁ t₂ : V) (hν : ‖ν‖ = 1) (h : IsRefraction n₁ n₂ ν t₁ t₂) :
    (d / ⟪t₂, ν⟫) • t₂ - (d / ⟪t₁, ν⟫) • t₁ =
      d • ((⟪t₂, ν⟫)⁻¹ • tang ν t₂ - (⟪t₁, ν⟫)⁻¹ • tang ν t₁) ∧
    ⟪(d / ⟪t₂, ν⟫) • t₂ - (d / ⟪t₁, ν⟫) • t₁, ν⟫ = 0 := by
  obtain ⟨_, _, hc1, hc2, _⟩ := h
  constructor
  · have e1 : (d / ⟪t₁, ν⟫) • t₁ = (d / ⟪t₁, ν⟫) • tang ν t₁ + d • ν := by
      rw [tang, smul_sub, smul_smul, div_mul_cancel₀ d hc1.ne']
      abel
    have e2 : (d / ⟪t₂, ν⟫) • t₂ = (d / ⟪t₂, ν⟫) • tang ν t₂ + d • ν := by
      rw [tang, smul_sub, smul_smul, div_mul_cancel₀ d hc2.ne']
      abel
    rw [e1, e2, smul_sub, smul_smul, smul_smul, div_eq_mul_inv, div_eq_mul_inv]
    abel
  · rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, div_mul_cancel₀ d hc1.ne',
      div_mul_cancel₀ d hc2.ne', sub_self]

/-! ## 5. Thin prisms -/

/-- A prism of index `n` in air: the total deviation is the sum of two normal impulses. -/
theorem prism_impulse (n : ℝ) (ν₁ ν₂ t₀ t₁ t₂ : V) (hν₁ : ‖ν₁‖ = 1) (hν₂ : ‖ν₂‖ = 1) (hn : 0 < n)
    (h₁ : IsRefraction 1 n ν₁ t₀ t₁) (h₂ : IsRefraction n 1 ν₂ t₁ t₂) :
    t₂ - t₀ = ((n ^ 2 - 1) / (n * ⟪t₁, ν₁⟫ + ⟪t₀, ν₁⟫)) • ν₁ +
      ((1 - n ^ 2) / (⟪t₂, ν₂⟫ + n * ⟪t₁, ν₂⟫)) • ν₂ := by
  have hfirst := IsRefraction.impulse 1 n ν₁ t₀ t₁ hν₁ (by norm_num) hn h₁
  have hsecond := IsRefraction.impulse n 1 ν₂ t₁ t₂ hν₂ hn (by norm_num) h₂
  simp only [one_smul, one_pow, one_mul] at hfirst hsecond
  rw [← hfirst, ← hsecond]
  abel

/-- Thin-prism bound: the deviation is at most `4 |n − 1| ‖ν₁ − ν₂‖ / c₀²` when every crossing
cosine is at least `c₀` and `|n − 1| ≤ (n + 1) c₀² / 2`. (`‖ν₁ − ν₂‖ ≈` the apex angle.) -/
theorem prism_deviation_le (n c₀ : ℝ) (ν₁ ν₂ t₀ t₁ t₂ : V) (hν₁ : ‖ν₁‖ = 1) (hν₂ : ‖ν₂‖ = 1)
    (hn : 0 < n) (hc₀ : 0 < c₀) (h₁ : IsRefraction 1 n ν₁ t₀ t₁) (h₂ : IsRefraction n 1 ν₂ t₁ t₂)
    (hc01 : c₀ ≤ ⟪t₀, ν₁⟫) (hc11 : c₀ ≤ ⟪t₁, ν₁⟫) (hc12 : c₀ ≤ ⟪t₁, ν₂⟫) (hc22 : c₀ ≤ ⟪t₂, ν₂⟫)
    (hthin : |n - 1| ≤ (n + 1) * c₀ ^ 2 / 2) :
    ‖t₂ - t₀‖ ≤ 4 * |n - 1| / c₀ ^ 2 * ‖ν₁ - ν₂‖ := by
  let a : ℝ := n * ⟪t₁, ν₁⟫ + ⟪t₀, ν₁⟫
  let b : ℝ := ⟪t₂, ν₂⟫ + n * ⟪t₁, ν₂⟫
  let p : ℝ := |n - 1|
  let q : ℝ := p / c₀ ^ 2
  let k : ℝ := |n ^ 2 - 1| / (a * b)
  let u : ℝ := (n ^ 2 - 1) / a
  let v : ℝ := (1 - n ^ 2) / b
  have ht₀ : ‖t₀‖ = 1 := h₁.1
  have ht₁ : ‖t₁‖ = 1 := h₁.2.1
  have hc1 : c₀ ≤ 1 := by
    have h := abs_real_inner_le_norm t₀ ν₁
    rw [ht₀, hν₁, one_mul] at h
    exact hc01.trans ((le_abs_self _).trans h)
  have hn1 : 0 < n + 1 := by linarith
  have hp : 0 ≤ p := abs_nonneg _
  have hc2 : 0 < c₀ ^ 2 := sq_pos_of_pos hc₀
  have hcc : c₀ ^ 2 ≤ c₀ := by nlinarith
  have ha : (n + 1) * c₀ ≤ a := by
    dsimp [a]
    nlinarith
  have hb : (n + 1) * c₀ ≤ b := by
    dsimp [b]
    nlinarith
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hn1 hc₀) ha
  have hb0 : 0 < b := lt_of_lt_of_le (mul_pos hn1 hc₀) hb
  have hab0 : 0 < a * b := mul_pos ha0 hb0
  have hab : (n + 1) ^ 2 * c₀ ^ 2 ≤ a * b := by
    calc
      (n + 1) ^ 2 * c₀ ^ 2 = ((n + 1) * c₀) * ((n + 1) * c₀) := by ring
      _ ≤ a * b := mul_le_mul ha hb (le_of_lt (mul_pos hn1 hc₀)) (le_of_lt ha0)
  have habs : |n ^ 2 - 1| = p * (n + 1) := by
    rw [show n ^ 2 - 1 = (n - 1) * (n + 1) by ring, abs_mul,
      abs_of_pos hn1]
  have hu : |u| ≤ q := by
    dsimp [u, q]
    rw [abs_div, abs_of_pos ha0, habs]
    apply (div_le_div_iff₀ ha0 hc2).2
    have hx : (n + 1) * c₀ ^ 2 ≤ a :=
      (mul_le_mul_of_nonneg_left hcc (le_of_lt hn1)).trans ha
    nlinarith [mul_le_mul_of_nonneg_left hx hp]
  have hk0 : 0 ≤ k := div_nonneg (abs_nonneg _) (le_of_lt hab0)
  have hkq : k * (n + 1) ≤ q := by
    dsimp [k, q]
    rw [habs, div_mul_eq_mul_div]
    apply (div_le_div_iff₀ hab0 hc2).2
    nlinarith [mul_le_mul_of_nonneg_left hab hp]
  have hqthin : q ≤ (n + 1) / 2 := by
    apply (div_le_iff₀ hc2).2
    dsimp [p] at *
    nlinarith [hthin]
  have hkhalf : k ≤ 1 / 2 := by
    nlinarith [hkq.trans hqthin]
  have hsum : u + v = (n ^ 2 - 1) * (b - a) / (a * b) := by
    dsimp [u, v]
    field_simp
    <;> ring
  have hsumabs : |u + v| = k * |b - a| := by
    rw [hsum, abs_div, abs_mul, abs_of_pos hab0]
    dsimp [k]
    ring
  have hba : |b - a| ≤ ‖t₂ - t₀‖ + (n + 1) * ‖ν₁ - ν₂‖ := by
    have heq : b - a = ⟪t₂ - t₀, ν₂⟫ + ⟪t₀, ν₂ - ν₁⟫ +
        n * ⟪t₁, ν₂ - ν₁⟫ := by
      dsimp [a, b]
      simp only [inner_sub_left, inner_sub_right]
      ring
    have hx := abs_real_inner_le_norm (t₂ - t₀) ν₂
    have hy := abs_real_inner_le_norm t₀ (ν₂ - ν₁)
    have hz := abs_real_inner_le_norm t₁ (ν₂ - ν₁)
    rw [hν₂, mul_one] at hx
    rw [ht₀, one_mul, norm_sub_rev ν₂ ν₁] at hy
    rw [ht₁, one_mul, norm_sub_rev ν₂ ν₁] at hz
    calc
      |b - a| ≤ |⟪t₂ - t₀, ν₂⟫| + |⟪t₀, ν₂ - ν₁⟫| +
          |n * ⟪t₁, ν₂ - ν₁⟫| := by
        rw [heq]
        exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))
      _ ≤ ‖t₂ - t₀‖ + ‖ν₁ - ν₂‖ + n * ‖ν₁ - ν₂‖ := by
        rw [abs_mul, abs_of_pos hn]
        exact add_le_add (add_le_add hx hy) (mul_le_mul_of_nonneg_left hz (le_of_lt hn))
      _ = ‖t₂ - t₀‖ + (n + 1) * ‖ν₁ - ν₂‖ := by ring
  have hvec : t₂ - t₀ = u • (ν₁ - ν₂) + (u + v) • ν₂ := by
    calc
      t₂ - t₀ = u • ν₁ + v • ν₂ := prism_impulse n ν₁ ν₂ t₀ t₁ t₂ hν₁ hν₂ hn h₁ h₂
      _ = u • (ν₁ - ν₂) + (u + v) • ν₂ := by
        rw [smul_sub, add_smul]
        abel
  have hnorm : ‖t₂ - t₀‖ ≤ |u| * ‖ν₁ - ν₂‖ + |u + v| := by
    calc
      ‖t₂ - t₀‖ = ‖u • (ν₁ - ν₂) + (u + v) • ν₂‖ := congrArg norm hvec
      _ ≤ ‖u • (ν₁ - ν₂)‖ + ‖(u + v) • ν₂‖ := norm_add_le _ _
      _ = |u| * ‖ν₁ - ν₂‖ + |u + v| := by
        simp only [norm_smul, Real.norm_eq_abs, hν₂, mul_one]
  have hbound : ‖t₂ - t₀‖ ≤ q * ‖ν₁ - ν₂‖ +
      k * (‖t₂ - t₀‖ + (n + 1) * ‖ν₁ - ν₂‖) := by
    rw [hsumabs] at hnorm
    exact hnorm.trans (add_le_add
      (mul_le_mul_of_nonneg_right hu (norm_nonneg _))
      (mul_le_mul_of_nonneg_left hba hk0))
  have hknorm := mul_le_mul_of_nonneg_right hkhalf (norm_nonneg (t₂ - t₀))
  have hkdelta := mul_le_mul_of_nonneg_right hkq (norm_nonneg (ν₁ - ν₂))
  have hfinal : ‖t₂ - t₀‖ ≤ 4 * q * ‖ν₁ - ν₂‖ := by
    nlinarith
  dsimp [q, p] at hfinal
  convert hfinal using 1 <;> ring

/-! ## 6. Layered media: the discrete ray equation and its continuum limit -/

/-- In a layered medium the discrete ray is explicit: `n j t j = K + √(n j² − ‖K‖²) ν` with the
conserved tangential momentum `K = n 0 tang (t 0)`. -/
theorem layered_dir (n : ℕ → ℝ) (ν : V) (t : ℕ → V) (m : ℕ) (hν : ‖ν‖ = 1) (hn : ∀ j, 0 < n j)
    (ht0 : ‖t 0‖ = 1) (hc0 : 0 < ⟪t 0, ν⟫)
    (h : ∀ j < m, IsRefraction (n j) (n (j + 1)) ν (t j) (t (j + 1))) :
    ∀ j ≤ m, n j • t j = n 0 • tang ν (t 0) +
      Real.sqrt (n j ^ 2 - ‖n 0 • tang ν (t 0)‖ ^ 2) • ν := by
  intro j hj
  have hK := tang_conserved n ν t m hν h j hj
  have hunit : ‖t j‖ = 1 ∧ 0 < ⟪t j, ν⟫ := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · subst h0
      exact ⟨ht0, hc0⟩
    · obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
      obtain ⟨_, h2, _, hc2, _⟩ := h k (by omega)
      exact ⟨h2, hc2⟩
  obtain ⟨hu, hcj⟩ := hunit
  have hsq : n j ^ 2 - ‖n 0 • tang ν (t 0)‖ ^ 2 = (n j * ⟪t j, ν⟫) ^ 2 := by
    rw [← hK, norm_smul, mul_pow, norm_tang_sq ν (t j) hν, hu, Real.norm_eq_abs, sq_abs]
    ring
  rw [hsq, Real.sqrt_sq (mul_pos (hn j) hcj).le, ← hK]
  conv_lhs => rw [← tang_add_inner ν (t j)]
  rw [smul_add, smul_smul]

/-- The discrete ray equation in layered media: `Δ(n t) = Δ√(n² − ‖K‖²) ν`. -/
theorem discrete_ray_eq (n : ℕ → ℝ) (ν : V) (t : ℕ → V) (m : ℕ) (hν : ‖ν‖ = 1)
    (hn : ∀ j, 0 < n j) (ht0 : ‖t 0‖ = 1) (hc0 : 0 < ⟪t 0, ν⟫)
    (h : ∀ j < m, IsRefraction (n j) (n (j + 1)) ν (t j) (t (j + 1))) :
    ∀ j < m, n (j + 1) • t (j + 1) - n j • t j =
      (Real.sqrt (n (j + 1) ^ 2 - ‖n 0 • tang ν (t 0)‖ ^ 2) -
        Real.sqrt (n j ^ 2 - ‖n 0 • tang ν (t 0)‖ ^ 2)) • ν := by
  intro j hj
  rw [layered_dir n ν t m hν hn ht0 hc0 h (j + 1) (by omega),
    layered_dir n ν t m hν hn ht0 hc0 h j (by omega), sub_smul]
  abel

/-- The tangential drift across one layer of thickness `d` is `d K / √(n² − ‖K‖²)`. -/
theorem layer_drift (n d : ℝ) (ν t K : V) (hν : ‖ν‖ = 1) (hK : ⟪K, ν⟫ = 0)
    (hnt : n • t = K + Real.sqrt (n ^ 2 - ‖K‖ ^ 2) • ν) (hpos : ‖K‖ ^ 2 < n ^ 2) :
    tang ν ((d / ⟪t, ν⟫) • t) = (d / Real.sqrt (n ^ 2 - ‖K‖ ^ 2)) • K := by
  have hR : 0 < Real.sqrt (n ^ 2 - ‖K‖ ^ 2) := Real.sqrt_pos.2 (by linarith)
  have hn0 : n ≠ 0 := by
    rintro rfl
    nlinarith [sq_nonneg ‖K‖]
  have hc : n * ⟪t, ν⟫ = Real.sqrt (n ^ 2 - ‖K‖ ^ 2) := by
    have e := congrArg (fun v => ⟪v, ν⟫) hnt
    simp only [real_inner_smul_left, inner_add_left, hK, real_inner_self_eq_norm_sq, hν] at e
    linarith
  have hc0 : ⟪t, ν⟫ ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hc
    linarith
  have ht : (d / ⟪t, ν⟫) • t = (d / Real.sqrt (n ^ 2 - ‖K‖ ^ 2)) • (n • t) := by
    rw [smul_smul, ← hc]
    congr 1
    field_simp
  have htK : tang ν K = K := by
    rw [tang, hK, zero_smul, sub_zero]
  rw [ht, hnt, tang_smul, tang_add, tang_smul_self ν hν, add_zero, htK]

/-- The gradient of a stratified index `x ↦ m ⟪x, ν⟫` is `m′(⟪x, ν⟫) ν`. -/
theorem gradient_stratified [CompleteSpace V] (m : ℝ → ℝ) (ν x : V)
    (hm : DifferentiableAt ℝ m ⟪x, ν⟫) :
    gradient (fun y => m ⟪y, ν⟫) x = deriv m ⟪x, ν⟫ • ν := by
  have h1 : HasFDerivAt (fun y : V => ⟪y, ν⟫) (innerSL ℝ ν) x := by
    have e := (innerSL ℝ ν).hasFDerivAt (x := x)
    convert e using 1
    funext y
    rw [innerSL_apply_apply, real_inner_comm]
  have h2 : HasFDerivAt (fun y : V => m ⟪y, ν⟫) (deriv m ⟪x, ν⟫ • innerSL ℝ ν) x :=
    hm.hasDerivAt.comp_hasFDerivAt x h1
  have h3 : HasGradientAt (fun y : V => m ⟪y, ν⟫) (deriv m ⟪x, ν⟫ • ν) x := by
    have e : (InnerProductSpace.toDual ℝ V) (deriv m ⟪x, ν⟫ • ν) =
        deriv m ⟪x, ν⟫ • innerSL ℝ ν := by
      ext y
      simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply]
    rw [hasGradientAt_iff_hasFDerivAt, e]
    exact h2
  exact h3.gradient

/-- The continuous counterpart: along a solution of the ray equation in a stratified medium the
tangential momentum `n(Γ) tang Γ′` (so `n sin θ`) is constant. -/
theorem ray_eq_tang_const (m : ℝ → ℝ) (ν : V) (Γ : ℝ → V) (a b : ℝ) (hν : ‖ν‖ = 1)
    (hray : ∀ s ∈ Ioo a b, HasDerivAt (fun σ => m ⟪Γ σ, ν⟫ • deriv Γ σ)
      (deriv m ⟪Γ s, ν⟫ • ν) s) :
    ∀ s₁ ∈ Ioo a b, ∀ s₂ ∈ Ioo a b,
      m ⟪Γ s₁, ν⟫ • tang ν (deriv Γ s₁) = m ⟪Γ s₂, ν⟫ • tang ν (deriv Γ s₂) := by
  have hG : ∀ s ∈ Ioo a b,
      HasDerivAt (fun σ => tang ν (m ⟪Γ σ, ν⟫ • deriv Γ σ)) 0 s := by
    intro s hs
    have hF := hray s hs
    have hI : HasDerivAt (fun σ => ⟪m ⟪Γ σ, ν⟫ • deriv Γ σ, ν⟫)
        ⟪deriv m ⟪Γ s, ν⟫ • ν, ν⟫ s := by
      have e := hF.inner ℝ (hasDerivAt_const s ν)
      simp only [inner_zero_right, zero_add] at e
      exact e
    have h3 := hF.sub (hI.smul_const ν)
    have h4 : (deriv m ⟪Γ s, ν⟫ • ν) - ⟪deriv m ⟪Γ s, ν⟫ • ν, ν⟫ • ν = 0 :=
      tang_smul_self ν hν _
    rw [h4] at h3
    exact h3
  intro s₁ hs₁ s₂ hs₂
  have hb := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun σ => tang ν (m ⟪Γ σ, ν⟫ • deriv Γ σ)) (f' := fun _ => 0) (C := 0)
    (fun x hx => (hG x hx).hasDerivWithinAt) (fun x _ => by simp) (convex_Ioo a b) hs₁ hs₂
  rw [zero_mul] at hb
  have h0 := norm_le_zero_iff.1 hb
  rw [tang_smul, tang_smul] at h0
  exact (sub_eq_zero.1 h0).symm

/-- The drift slope `K / √(u² − K²)` is Lipschitz in the index `u` away from turning points:
for `√(K² + c) ≤ u, w ≤ M` the slopes differ by at most `K M |u − w| / c^(3/2)`. -/
theorem drift_slope_lip (K c M u w : ℝ) (hK : 0 ≤ K) (hc : 0 < c)
    (hu : K ^ 2 + c ≤ u ^ 2) (hw : K ^ 2 + c ≤ w ^ 2) (hu0 : 0 ≤ u) (hw0 : 0 ≤ w)
    (huM : u ≤ M) (hwM : w ≤ M) :
    |K / Real.sqrt (u ^ 2 - K ^ 2) - K / Real.sqrt (w ^ 2 - K ^ 2)| ≤
      K * M * |u - w| / (c * Real.sqrt c) := by
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  have hAc : Real.sqrt c ≤ Real.sqrt (u ^ 2 - K ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hBc : Real.sqrt c ≤ Real.sqrt (w ^ 2 - K ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hA2 : Real.sqrt (u ^ 2 - K ^ 2) ^ 2 = u ^ 2 - K ^ 2 := Real.sq_sqrt (by linarith)
  have hB2 : Real.sqrt (w ^ 2 - K ^ 2) ^ 2 = w ^ 2 - K ^ 2 := Real.sq_sqrt (by linarith)
  have hcc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
  generalize Real.sqrt (u ^ 2 - K ^ 2) = A at hAc hA2 ⊢
  generalize Real.sqrt (w ^ 2 - K ^ 2) = B at hBc hB2 ⊢
  generalize Real.sqrt c = S at hsc hAc hBc hcc ⊢
  have hA0 : 0 < A := lt_of_lt_of_le hsc hAc
  have hB0 : 0 < B := lt_of_lt_of_le hsc hBc
  have e1 : K / A - K / B = K * (B - A) / (A * B) := by
    field_simp
  have hAB : c ≤ A * B := by
    rw [← hcc, sq]
    exact mul_le_mul hAc hBc hsc.le hA0.le
  have hX : |B - A| * S ≤ M * |u - w| := by
    have h1 : |B - A| * (B + A) = |u - w| * (w + u) := by
      have e : (B - A) * (B + A) = (w - u) * (w + u) := by linear_combination hB2 - hA2
      have e' := congrArg abs e
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < B + A),
        abs_of_nonneg (by linarith : 0 ≤ w + u), abs_sub_comm w u] at e'
      exact e'
    have h2 : |B - A| * (2 * S) ≤ |B - A| * (B + A) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    have h3 : |u - w| * (w + u) ≤ |u - w| * (2 * M) :=
      mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    nlinarith
  rw [e1, abs_div, abs_mul, abs_of_nonneg hK, abs_of_pos (mul_pos hA0 hB0),
    div_le_div_iff₀ (mul_pos hA0 hB0) (mul_pos hc hsc)]
  have hM : 0 ≤ M * |u - w| := mul_nonneg (by linarith) (abs_nonneg _)
  calc K * |B - A| * (c * S) = K * c * (|B - A| * S) := by ring
    _ ≤ K * c * (M * |u - w|) := mul_le_mul_of_nonneg_left hX (mul_nonneg hK hc.le)
    _ ≤ K * (A * B) * (M * |u - w|) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAB hK) hM
    _ = K * M * |u - w| * (A * B) := by ring

/-- Continuum limit in layered media (graph form): if two index profiles stay away from turning
points and differ by at most `ε` on `[z₀, z]`, the tangential drifts of their rays,
`∫ K / √(n(ζ)² − K²) dζ`, differ by at most `K M ε (z − z₀) / c^(3/2)`. Applied to step profiles
`N k → m` uniformly, the discrete rays converge uniformly to the smooth ray. -/
theorem drift_close (K c M ε z₀ z : ℝ) (N m : ℝ → ℝ) (hK : 0 ≤ K) (hc : 0 < c) (hz : z₀ ≤ z)
    (hN : ∀ ζ ∈ Icc z₀ z, K ^ 2 + c ≤ N ζ ^ 2 ∧ 0 ≤ N ζ ∧ N ζ ≤ M)
    (hm : ∀ ζ ∈ Icc z₀ z, K ^ 2 + c ≤ m ζ ^ 2 ∧ 0 ≤ m ζ ∧ m ζ ≤ M)
    (hε : ∀ ζ ∈ Icc z₀ z, |N ζ - m ζ| ≤ ε)
    (hiN : IntervalIntegrable (fun ζ => K / Real.sqrt (N ζ ^ 2 - K ^ 2)) MeasureTheory.volume z₀ z)
    (him : IntervalIntegrable (fun ζ => K / Real.sqrt (m ζ ^ 2 - K ^ 2)) MeasureTheory.volume z₀ z) :
    |(∫ ζ in z₀..z, K / Real.sqrt (N ζ ^ 2 - K ^ 2)) - ∫ ζ in z₀..z, K / Real.sqrt (m ζ ^ 2 - K ^ 2)|
      ≤ K * M * ε * (z - z₀) / (c * Real.sqrt c) := by
  rw [← intervalIntegral.integral_sub hiN him]
  have hbound : ∀ ζ ∈ Set.uIoc z₀ z,
      ‖K / Real.sqrt (N ζ ^ 2 - K ^ 2) - K / Real.sqrt (m ζ ^ 2 - K ^ 2)‖ ≤
        K * M * ε / (c * Real.sqrt c) := by
    intro ζ hζ
    rw [Set.uIoc_of_le hz] at hζ
    have hζ' : ζ ∈ Icc z₀ z := Ioc_subset_Icc_self hζ
    obtain ⟨hN1, hN2, hN3⟩ := hN ζ hζ'
    obtain ⟨hm1, hm2, hm3⟩ := hm ζ hζ'
    rw [Real.norm_eq_abs]
    calc _ ≤ K * M * |N ζ - m ζ| / (c * Real.sqrt c) :=
          drift_slope_lip K c M (N ζ) (m ζ) hK hc hN1 hm1 hN2 hm2 hN3 hm3
      _ ≤ K * M * ε / (c * Real.sqrt c) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left (hε ζ hζ') (mul_nonneg hK (le_trans hN2 hN3))
  have hI := intervalIntegral.norm_integral_le_of_norm_le_const hbound
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hz)] at hI
  calc _ ≤ K * M * ε / (c * Real.sqrt c) * (z - z₀) := hI
    _ = K * M * ε * (z - z₀) / (c * Real.sqrt c) := by ring



noncomputable section

/-! ## 7. Step media and Snell rays in `ℝ³` -/

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- `N` is a step function on a partition `cells` of space into polyhedral cells of diameter at
most `h`: the cells are pairwise disjoint and cover space, each point has a neighbourhood meeting
only finitely many of them, and each cell has nonempty interior, any two of its points at distance
at most `h`, closure equal to an intersection of finitely many closed half-spaces, and a constant
value of `N`. (An earlier form of the mo-500956 definition, without `interior (closure C) ⊆ C`.) -/
def IsStepMedium (cells : Set (Set E3)) (N : E3 → ℝ) (h : ℝ) : Prop :=
  cells.PairwiseDisjoint id ∧ ⋃₀ cells = univ ∧
    (∀ x : E3, ∃ r > 0, {C ∈ cells | (C ∩ ball x r).Nonempty}.Finite) ∧
    ∀ C ∈ cells, (interior C).Nonempty ∧ (∀ x ∈ C, ∀ y ∈ C, dist x y ≤ h) ∧
      (∃ (m : ℕ) (a : Fin m → E3) (b : Fin m → ℝ), closure C = {x | ∀ j, ⟪a j, x⟫ ≤ b j}) ∧
      ∃ c : ℝ, ∀ x ∈ C, N x = c

/-- `γ` is a light ray of the step index `N` on `[0, L]`, parametrized by arc length: straight at
unit speed where `N` is locally constant, and refracted by the vector Snell law at a finite set `S`
of crossing times, where the interface is locally the plane with unit normal `ν` and both crossing
cosines are at least `δ`. (The same definition as in the mo-500956 statement.) -/
def IsSnellRay (N : E3 → ℝ) (L δ : ℝ) (γ : ℝ → E3) : Prop :=
  ContinuousOn γ (Icc 0 L) ∧
    ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Ioo 0 L ∧
      (∀ s ∈ Ioo 0 L, s ∉ S → ∃ t : E3, ‖t‖ = 1 ∧ ∃ r > 0,
          (∀ σ ∈ Ioo (s - r) (s + r), γ σ = γ s + (σ - s) • t) ∧
          ∀ x ∈ ball (γ s) r, N x = N (γ s)) ∧
      ∀ s ∈ S, ∃ (t₁ t₂ ν : E3) (n₁ n₂ r : ℝ), ‖t₁‖ = 1 ∧ ‖t₂‖ = 1 ∧ ‖ν‖ = 1 ∧ 0 < r ∧
          (∀ σ ∈ Ioc (s - r) s, γ σ = γ s + (σ - s) • t₁) ∧
          (∀ σ ∈ Ico s (s + r), γ σ = γ s + (σ - s) • t₂) ∧
          (∀ x ∈ ball (γ s) r, ⟪x - γ s, ν⟫ < 0 → N x = n₁) ∧
          (∀ x ∈ ball (γ s) r, 0 < ⟪x - γ s, ν⟫ → N x = n₂) ∧
          δ ≤ ⟪t₁, ν⟫ ∧ δ ≤ ⟪t₂, ν⟫ ∧ ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • ν

/-- A crossing of a Snell ray (cosines at least `δ > 0`) is a refraction in the sense of
`IsRefraction`, so all of sections 1 to 6 apply to it. -/
lemma isRefraction_of_crossing {n₁ n₂ δ : ℝ} {t₁ t₂ ν : E3} (hδ : 0 < δ) (h₁ : ‖t₁‖ = 1)
    (h₂ : ‖t₂‖ = 1) (hc₁ : δ ≤ ⟪t₁, ν⟫) (hc₂ : δ ≤ ⟪t₂, ν⟫)
    (hμ : ∃ μ : ℝ, n₂ • t₂ - n₁ • t₁ = μ • ν) : IsRefraction n₁ n₂ ν t₁ t₂ :=
  ⟨h₁, h₂, hδ.trans_le hc₁, hδ.trans_le hc₂, hμ⟩

/-- An earlier, stronger form of the claim refuted in mo-500956 (the merged statement adds positivity of
the step indices, `interior (closure C) ⊆ C` and a caustic-free hypothesis): uniform limits of Snell rays
of refined step approximations of a smooth bounded index, crossing angles away from grazing, that are
`C²` unit-speed curves crossing the level surfaces transversally, satisfy `d/ds (n(Γ) Γ′) = ∇n(Γ)`. -/
def RayEquationFromSnell : Prop :=
  ∀ (n : E3 → ℝ), ContDiff ℝ ∞ n → (∀ x, 0 < n x) → (∃ C, ∀ x, n x ≤ C) →
    ∀ (cells : ℕ → Set (Set E3)) (N : ℕ → E3 → ℝ) (h : ℕ → ℝ),
      (∀ k, IsStepMedium (cells k) (N k) (h k)) →
      (∀ k, ∀ C ∈ cells (k + 1), ∃ D ∈ cells k, C ⊆ D) →
      Tendsto h atTop (𝓝 0) → TendstoUniformly N n atTop →
    ∀ (L δ : ℝ) (γ : ℕ → ℝ → E3) (Γ : ℝ → E3), 0 < L → 0 < δ →
      (∀ k, IsSnellRay (N k) L δ (γ k)) → TendstoUniformlyOn γ Γ atTop (Icc 0 L) →
      ContDiffOn ℝ 2 Γ (Ioo 0 L) → (∀ s ∈ Ioo 0 L, ‖deriv Γ s‖ = 1) →
      (∀ s ∈ Ioo 0 L, ⟪gradient n (Γ s), deriv Γ s⟫ ≠ 0) →
      ∀ s ∈ Ioo 0 L, HasDerivAt (fun σ => n (Γ σ) • deriv Γ σ) (gradient n (Γ s)) s

/-! ## 8. Coordinates, dyadic meshes and resonant rays -/

/-- The point with coordinates `(a, b, c)`. -/
def pt (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma pt_zero (a b c : ℝ) : pt a b c 0 = a := rfl

@[simp] lemma pt_one (a b c : ℝ) : pt a b c 1 = b := rfl

@[simp] lemma pt_two (a b c : ℝ) : pt a b c 2 = c := rfl

/-- The unit coordinate vectors. -/
def e (i : Fin 3) : E3 := EuclideanSpace.single i 1

lemma e_apply (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  simp [e, PiLp.single_apply]

lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simp [e]

lemma inner_e_left (i : Fin 3) (x : E3) : ⟪e i, x⟫ = x i := by
  simp [e, EuclideanSpace.inner_single_left]

lemma inner_e_right (i : Fin 3) (x : E3) : ⟪x, e i⟫ = x i := by
  rw [real_inner_comm, inner_e_left]

lemma abs_apply_le_norm (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (e i) x
  rwa [inner_e_left, norm_e, one_mul] at h

lemma norm_le_of_abs_apply_le (x : E3) (c : ℝ) (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  have hsq : ∀ i, ‖x i‖ ^ 2 ≤ c ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact h i) 2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  calc Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) ≤ Real.sqrt ((2 * c) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [hsq 0, hsq 1, hsq 2]
    _ = 2 * c := Real.sqrt_sq (by linarith)

/-! ## Dyadic cubes and the step index -/

/-- The half-open dyadic cube of side `2⁻ᵏ` with integer corner `a`. -/
def cube (k : ℕ) (a : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, (a i : ℝ) ≤ 2 ^ k * x i ∧ 2 ^ k * x i < a i + 1}

/-- The corner of the dyadic cube containing `x`. -/
def idx (k : ℕ) (x : E3) : Fin 3 → ℤ := fun i => ⌊(2 : ℝ) ^ k * x i⌋

lemma mem_cube_iff (k : ℕ) (a : Fin 3 → ℤ) (x : E3) : x ∈ cube k a ↔ idx k x = a := by
  simp only [cube, idx, Set.mem_ofPred_eq, funext_iff, Int.floor_eq_iff]

lemma mem_cube_idx (k : ℕ) (x : E3) : x ∈ cube k (idx k x) := (mem_cube_iff k _ x).2 rfl

/-- The dyadic partition of level `k`. -/
def cells (k : ℕ) : Set (Set E3) := range (cube k)

/-- The centre of a dyadic cube. -/
def ctr (k : ℕ) (a : Fin 3 → ℤ) : E3 :=
  pt ((a 0 + 1 / 2) / 2 ^ k) ((a 1 + 1 / 2) / 2 ^ k) ((a 2 + 1 / 2) / 2 ^ k)

lemma ctr_apply (k : ℕ) (a : Fin 3 → ℤ) (i : Fin 3) : ctr k a i = (a i + 1 / 2) / 2 ^ k := by
  fin_cases i <;> rfl

/-- The cell-centre step function of level `k`: the value of `f` at the centre of the cube. -/
def cubeStep (k : ℕ) (f : E3 → ℝ) (x : E3) : ℝ := f (ctr k (idx k x))

lemma abs_ctr_sub_le (k : ℕ) (x : E3) (i : Fin 3) : |ctr k (idx k x) i - x i| ≤ 1 / 2 ^ k := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := Int.floor_le ((2 : ℝ) ^ k * x i)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * x i)
  have hx : x i = (2 ^ k * x i) / 2 ^ k := by field_simp
  rw [ctr_apply, hx, ← sub_div, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  simp only [idx]
  rw [abs_le]
  constructor <;> linarith

lemma abs_cubeStep_sub_le (k : ℕ) (f : E3 → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x y, |f x - f y| ≤ K * ‖x - y‖) (x : E3) : |cubeStep k f x - f x| ≤ 2 * K / 2 ^ k := by
  have h := norm_le_of_abs_apply_le (ctr k (idx k x) - x) (1 / 2 ^ k) (fun i => by
    simpa only [PiLp.sub_apply] using abs_ctr_sub_le k x i)
  calc |cubeStep k f x - f x| ≤ K * ‖ctr k (idx k x) - x‖ := hf _ _
    _ ≤ K * (2 * (1 / 2 ^ k)) := mul_le_mul_of_nonneg_left h hK
    _ = 2 * K / 2 ^ k := by ring

lemma tendsto_mesh : Tendsto (fun k : ℕ => (2 : ℝ) / 2 ^ k) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (2 : ℝ) * (1 / 2) ^ k) atTop (𝓝 (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
  rw [mul_zero] at h
  refine h.congr (fun k => ?_)
  rw [one_div, inv_pow, div_eq_mul_inv]

lemma tendstoUniformly_cubeStep (f : E3 → ℝ) (K : ℝ) (hK : 0 ≤ K)
    (hf : ∀ x y, |f x - f y| ≤ K * ‖x - y‖) :
    TendstoUniformly (fun k => cubeStep k f) f atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  have hlim : Tendsto (fun k : ℕ => K * ((2 : ℝ) / 2 ^ k)) atTop (𝓝 (K * 0)) :=
    tendsto_mesh.const_mul K
  rw [mul_zero] at hlim
  filter_upwards [(tendsto_order.1 hlim).2 ε hε] with k hk x
  rw [dist_comm, Real.dist_eq]
  calc |cubeStep k f x - f x| ≤ 2 * K / 2 ^ k := abs_cubeStep_sub_le k f K hK hf x
    _ = K * (2 / 2 ^ k) := by ring
    _ < ε := hk

/-! ## The dyadic partition is a polyhedral step medium -/

lemma cube_disjoint (k : ℕ) : (cells k).PairwiseDisjoint id := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  refine Set.disjoint_left.2 (fun x hxa hxb => hne ?_)
  rw [(mem_cube_iff k a x).1 hxa |>.symm.trans ((mem_cube_iff k b x).1 hxb)]

lemma cube_cover (k : ℕ) : ⋃₀ cells k = univ :=
  eq_univ_of_forall (fun x => ⟨cube k (idx k x), ⟨_, rfl⟩, mem_cube_idx k x⟩)

lemma cube_locFin (k : ℕ) (x : E3) : ∃ r > 0, {C ∈ cells k | (C ∩ ball x r).Nonempty}.Finite := by
  refine ⟨1, one_pos, ?_⟩
  have hBf : (Set.pi univ (fun i : Fin 3 =>
      Icc (idx k x i - 2 ^ k - 1) (idx k x i + 2 ^ k + 1))).Finite :=
    Set.Finite.pi (fun i => Set.finite_Icc _ _)
  refine (hBf.image (cube k)).subset ?_
  rintro C ⟨⟨a, rfl⟩, y, hya, hyx⟩
  refine ⟨a, fun i _ => ?_, rfl⟩
  have hy := (mem_cube_iff k a y).1 hya
  have hd : |y i - x i| < 1 := by
    have h := abs_apply_le_norm (y - x) i
    rw [PiLp.sub_apply] at h
    rw [mem_ball, dist_eq_norm] at hyx
    linarith
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := Int.floor_le ((2 : ℝ) ^ k * y i)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * y i)
  have h3 := Int.floor_le ((2 : ℝ) ^ k * x i)
  have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ k * x i)
  rw [abs_lt] at hd
  have hlo : (2 : ℝ) ^ k * x i - 2 ^ k < 2 ^ k * y i := by nlinarith
  have hhi : (2 : ℝ) ^ k * y i < 2 ^ k * x i + 2 ^ k := by nlinarith
  rw [← hy]
  simp only [idx, mem_Icc]
  constructor
  · refine le_of_lt ((Int.cast_lt (R := ℝ)).1 ?_)
    push_cast
    linarith
  · refine le_of_lt ((Int.cast_lt (R := ℝ)).1 ?_)
    push_cast
    linarith

/-- The open dyadic cube. -/
def openCube (k : ℕ) (a : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, (a i : ℝ) < 2 ^ k * x i ∧ 2 ^ k * x i < a i + 1}

lemma continuous_coord (k : ℕ) (i : Fin 3) : Continuous (fun x : E3 => (2 : ℝ) ^ k * x i) :=
  continuous_const.mul (EuclideanSpace.proj i : StrongDual ℝ E3).continuous

lemma isOpen_openCube (k : ℕ) (a : Fin 3 → ℤ) : IsOpen (openCube k a) := by
  simp only [openCube, Set.ofPred_forall, Set.ofPred_and]
  exact isOpen_iInter_of_finite (fun i => (isOpen_lt continuous_const (continuous_coord k i)).inter
    (isOpen_lt (continuous_coord k i) continuous_const))

lemma ctr_mem_openCube (k : ℕ) (a : Fin 3 → ℤ) : ctr k a ∈ openCube k a := by
  intro i
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h : (2 : ℝ) ^ k * ctr k a i = a i + 1 / 2 := by
    rw [ctr_apply]
    field_simp
  rw [h]
  constructor <;> linarith

lemma idx_ctr (k : ℕ) (a : Fin 3 → ℤ) : idx k (ctr k a) = a :=
  (mem_cube_iff k a _).1 (fun i => ⟨((ctr_mem_openCube k a) i).1.le, ((ctr_mem_openCube k a) i).2⟩)

lemma cube_interior (k : ℕ) (a : Fin 3 → ℤ) : (interior (cube k a)).Nonempty := by
  have hsub : openCube k a ⊆ cube k a := fun x hx i => ⟨(hx i).1.le, (hx i).2⟩
  exact ⟨ctr k a, (isOpen_openCube k a).subset_interior_iff.2 hsub (ctr_mem_openCube k a)⟩

lemma cube_diam (k : ℕ) (a : Fin 3 → ℤ) : ∀ x ∈ cube k a, ∀ y ∈ cube k a, dist x y ≤ 2 / 2 ^ k := by
  intro x hx y hy
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [dist_eq_norm]
  have h := norm_le_of_abs_apply_le (x - y) (1 / 2 ^ k) (fun i => by
    rw [PiLp.sub_apply]
    have h1 := hx i
    have h2 := hy i
    have hb : |2 ^ k * x i - 2 ^ k * y i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have he : x i - y i = (2 ^ k * x i - 2 ^ k * y i) / 2 ^ k := by field_simp
    rw [he, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hb hp.le)
  calc ‖x - y‖ ≤ 2 * (1 / 2 ^ k) := h
    _ = 2 / 2 ^ k := by ring

/-- The closed dyadic cube. -/
def closedCube (k : ℕ) (a : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, (a i : ℝ) ≤ 2 ^ k * x i ∧ 2 ^ k * x i ≤ a i + 1}

lemma isClosed_closedCube (k : ℕ) (a : Fin 3 → ℤ) : IsClosed (closedCube k a) := by
  simp only [closedCube, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter (fun i => (isClosed_le continuous_const (continuous_coord k i)).inter
    (isClosed_le (continuous_coord k i) continuous_const))

lemma closure_cube_eq (k : ℕ) (a : Fin 3 → ℤ) : closure (cube k a) = closedCube k a := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx i => ⟨(hx i).1, (hx i).2.le⟩) (isClosed_closedCube k a)
  · intro x hx
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    have hcont : Continuous (fun t : ℝ => x + t • (ctr k a - x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun t : ℝ => x + t • (ctr k a - x)) (𝓝[>] 0) (𝓝 x) := by
      have h := hcont.tendsto 0
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    intro i
    have hc : (2 : ℝ) ^ k * ctr k a i = a i + 1 / 2 := by
      rw [ctr_apply]
      field_simp
    have h1 := (hx i).1
    have h2 := (hx i).2
    have hti : (2 : ℝ) ^ k * (x + t • (ctr k a - x)) i =
        (1 - t) * (2 ^ k * x i) + t * (2 ^ k * ctr k a i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hti, hc]
    obtain ⟨ht0, ht1⟩ := ht
    constructor <;> nlinarith

/-- The closed dyadic cube as an intersection of six closed half-spaces. -/
def boxNormal (k : ℕ) (j : Fin 6) : E3 :=
  ![(2 : ℝ) ^ k • e 0, (2 : ℝ) ^ k • e 1, (2 : ℝ) ^ k • e 2,
    -((2 : ℝ) ^ k • e 0), -((2 : ℝ) ^ k • e 1), -((2 : ℝ) ^ k • e 2)] j

/-- The bounds of the six half-spaces. -/
def boxBound (a : Fin 3 → ℤ) (j : Fin 6) : ℝ :=
  ![(a 0 : ℝ) + 1, (a 1 : ℝ) + 1, (a 2 : ℝ) + 1, -(a 0 : ℝ), -(a 1 : ℝ), -(a 2 : ℝ)] j

lemma inner_boxNormal (k : ℕ) (j : Fin 6) (x : E3) :
    ⟪boxNormal k j, x⟫ = ![(2 : ℝ) ^ k * x 0, (2 : ℝ) ^ k * x 1, (2 : ℝ) ^ k * x 2,
      -((2 : ℝ) ^ k * x 0), -((2 : ℝ) ^ k * x 1), -((2 : ℝ) ^ k * x 2)] j := by
  fin_cases j <;> simp [boxNormal, inner_e_left, real_inner_smul_left, inner_neg_left]

lemma closedCube_eq_box (k : ℕ) (a : Fin 3 → ℤ) :
    closedCube k a = {x | ∀ j, ⟪boxNormal k j, x⟫ ≤ boxBound a j} := by
  ext x
  simp only [closedCube, Set.mem_ofPred_eq]
  constructor
  · intro h j
    rw [inner_boxNormal]
    fin_cases j <;> simp [boxBound] <;> linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]
  · intro h i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    simp only [inner_boxNormal, boxBound] at h0 h1 h2 h3 h4 h5
    simp at h0 h1 h2 h3 h4 h5
    fin_cases i <;> simp <;> constructor <;> linarith

lemma closure_cube (k : ℕ) (a : Fin 3 → ℤ) :
    closure (cube k a) = {x | ∀ j, ⟪boxNormal k j, x⟫ ≤ boxBound a j} := by
  rw [closure_cube_eq, closedCube_eq_box]

/-- Every cube-constant function is a step medium on the dyadic partition. -/
lemma isStepMedium_of_factor (k : ℕ) (N : E3 → ℝ) (hN : ∀ x y, idx k x = idx k y → N x = N y) :
    IsStepMedium (cells k) N (2 / 2 ^ k) := by
  refine ⟨cube_disjoint k, cube_cover k, cube_locFin k, ?_⟩
  rintro _ ⟨a, rfl⟩
  refine ⟨cube_interior k a, cube_diam k a, ⟨6, boxNormal k, boxBound a, closure_cube k a⟩,
    N (ctr k a), fun x hx => hN _ _ ?_⟩
  rw [(mem_cube_iff k a x).1 hx, idx_ctr]

lemma isStepMedium_cubeStep (k : ℕ) (f : E3 → ℝ) :
    IsStepMedium (cells k) (cubeStep k f) (2 / 2 ^ k) :=
  isStepMedium_of_factor k _ (fun x y hxy => by simp only [cubeStep, hxy])

lemma refines (k : ℕ) : ∀ C ∈ cells (k + 1), ∃ D ∈ cells k, C ⊆ D := by
  rintro _ ⟨a, rfl⟩
  refine ⟨cube k (fun i => a i / 2), ⟨_, rfl⟩, fun x hx i => ?_⟩
  have h1 := hx i
  have hq1 : 2 * (a i / 2) ≤ a i := by omega
  have hq2 : a i + 1 ≤ 2 * (a i / 2) + 2 := by omega
  have hq1' : (2 : ℝ) * ((a i / 2 : ℤ) : ℝ) ≤ a i := by exact_mod_cast hq1
  have hq2' : (a i : ℝ) + 1 ≤ 2 * ((a i / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast hq2
  rw [pow_succ] at h1
  show ((a i / 2 : ℤ) : ℝ) ≤ 2 ^ k * x i ∧ 2 ^ k * x i < ((a i / 2 : ℤ) : ℝ) + 1
  obtain ⟨h1a, h1b⟩ := h1
  constructor <;> nlinarith

/-! ## The straight ray along `x₀` -/

/-- The ray `s ↦ (s, 1/3, 1/3)`. -/
def ray (s : ℝ) : E3 := pt s (1 / 3) (1 / 3)

@[simp] lemma ray_zero (s : ℝ) : ray s 0 = s := rfl

@[simp] lemma ray_one (s : ℝ) : ray s 1 = 1 / 3 := rfl

@[simp] lemma ray_two (s : ℝ) : ray s 2 = 1 / 3 := rfl

lemma ray_eq (s σ : ℝ) : ray σ = ray s + (σ - s) • e 0 := by
  refine PiLp.ext (fun i => ?_)
  fin_cases i <;> simp [e_apply]

lemma hasDerivAt_ray (s : ℝ) : HasDerivAt ray (e 0) s := by
  have h := ((hasDerivAt_id s).smul_const (e 0)).const_add (ray 0)
  rw [one_smul] at h
  have hfun : ray = fun σ => ray 0 + id σ • e 0 :=
    funext fun σ => by rw [ray_eq 0 σ, sub_zero]; rfl
  rw [hfun]
  exact h

lemma continuous_ray : Continuous ray :=
  continuous_iff_continuousAt.2 (fun s => (hasDerivAt_ray s).continuousAt)

lemma tendstoUniformlyOn_ray : TendstoUniformlyOn (fun _ : ℕ => ray) ray atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall (fun _ x _ => by simpa using hε)

/-- `2ᵏ/3` stays at distance at least `1/3` from the integers. -/
lemma third_floor (k : ℕ) :
    (⌊(2 : ℝ) ^ k * (1 / 3)⌋ : ℝ) + 1 / 3 ≤ (2 : ℝ) ^ k * (1 / 3) ∧
      (2 : ℝ) ^ k * (1 / 3) + 1 / 3 ≤ ⌊(2 : ℝ) ^ k * (1 / 3)⌋ + 1 := by
  have hnd : ¬ ((3 : ℤ) ∣ 2 ^ k) := fun h => by
    have := Prime.dvd_of_dvd_pow Int.prime_three h
    omega
  have h1 := Int.floor_le ((2 : ℝ) ^ k * (1 / 3))
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * (1 / 3))
  set m := ⌊(2 : ℝ) ^ k * (1 / 3)⌋ with hm
  have hA : 3 * m ≤ 2 ^ k := by
    have : ((3 * m : ℤ) : ℝ) ≤ ((2 ^ k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hB : 2 ^ k < 3 * m + 3 := by
    have : ((2 ^ k : ℤ) : ℝ) < ((3 * m + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hC : (2 : ℤ) ^ k ≠ 3 * m := fun h => hnd ⟨m, h⟩
  have hD : 3 * m + 1 ≤ 2 ^ k := by
    generalize (2 : ℤ) ^ k = N at hA hB hC ⊢
    omega
  have hE : 2 ^ k ≤ 3 * m + 2 := by
    generalize (2 : ℤ) ^ k = N at hA hB hC ⊢
    omega
  have hD' : ((3 * m + 1 : ℤ) : ℝ) ≤ ((2 ^ k : ℤ) : ℝ) := by exact_mod_cast hD
  have hE' : ((2 ^ k : ℤ) : ℝ) ≤ ((3 * m + 2 : ℤ) : ℝ) := by exact_mod_cast hE
  push_cast at hD' hE'
  constructor <;> linarith

lemma floor_eq_of_near (u v δ : ℝ) (hlo : (⌊v⌋ : ℝ) + δ ≤ v) (hhi : v + δ ≤ ⌊v⌋ + 1)
    (h : |u - v| < δ) : ⌊u⌋ = ⌊v⌋ := by
  rw [Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith

/-- Near the ray, the second and third cube coordinates are those of `1/3`. -/
lemma floor_near_ray (k : ℕ) (x : E3) (s : ℝ) (hx : ‖x - ray s‖ < 1 / (3 * 2 ^ k)) (i : Fin 3)
    (hi : i ≠ 0) : ⌊(2 : ℝ) ^ k * x i⌋ = ⌊(2 : ℝ) ^ k * (1 / 3)⌋ := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  obtain ⟨hlo, hhi⟩ := third_floor k
  have hri : ray s i = 1 / 3 := by
    fin_cases i
    · exact absurd rfl hi
    · rfl
    · rfl
  apply floor_eq_of_near _ _ (1 / 3) hlo hhi
  have h := abs_apply_le_norm (x - ray s) i
  rw [PiLp.sub_apply, hri] at h
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  calc (2 : ℝ) ^ k * |x i - 1 / 3| < 2 ^ k * (1 / (3 * 2 ^ k)) := by
        apply mul_lt_mul_of_pos_left _ hp
        linarith
    _ = 1 / 3 := by field_simp

/-- The cube of a point near the ray, from its first coordinate. -/
lemma idx_near_ray (k : ℕ) (x : E3) (s : ℝ) (hx : ‖x - ray s‖ < 1 / (3 * 2 ^ k)) (j : ℤ)
    (h0 : ⌊(2 : ℝ) ^ k * x 0⌋ = j) :
    idx k x = fun i => if i = 0 then j else ⌊(2 : ℝ) ^ k * (1 / 3)⌋ := by
  funext i
  simp only [idx]
  by_cases hi : i = 0
  · subst hi
    simpa using h0
  · rw [if_neg hi]
    exact floor_near_ray k x s hx i hi

/-- Resonance: the line `(s, 1/3, 1/3)` is a Snell ray, with every crossing at normal incidence,
of every index that is constant on the dyadic cubes of level `k`. -/
lemma isSnellRay_ray (k : ℕ) (N : E3 → ℝ) (hN : ∀ x y, idx k x = idx k y → N x = N y) :
    IsSnellRay N 1 1 ray := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨continuous_ray.continuousOn,
    (Finset.Ioo 0 (2 ^ k)).image (fun j : ℕ => (j : ℝ) / 2 ^ k), ?_, ?_, ?_⟩
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_image] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    rw [Finset.mem_Ioo] at hj
    constructor
    · exact div_pos (by exact_mod_cast hj.1) hp
    · rw [div_lt_one hp]
      exact_mod_cast hj.2
  · intro s hs hsS
    have hnz : (2 : ℝ) ^ k * s ≠ ⌊(2 : ℝ) ^ k * s⌋ := by
      intro heq
      apply hsS
      rw [Finset.mem_image]
      have hpos : 0 < ⌊(2 : ℝ) ^ k * s⌋ := by
        have : (0 : ℝ) < ⌊(2 : ℝ) ^ k * s⌋ := by rw [← heq]; exact mul_pos hp hs.1
        exact_mod_cast this
      have hlt : ⌊(2 : ℝ) ^ k * s⌋ < 2 ^ k := by
        have : (⌊(2 : ℝ) ^ k * s⌋ : ℝ) < 2 ^ k := by
          rw [← heq]
          nlinarith [hs.2]
        exact_mod_cast this
      refine ⟨⌊(2 : ℝ) ^ k * s⌋.toNat, ?_, ?_⟩
      · rw [Finset.mem_Ioo]
        constructor
        · omega
        · have : (⌊(2 : ℝ) ^ k * s⌋.toNat : ℤ) < 2 ^ k := by
            rw [Int.toNat_of_nonneg hpos.le]
            exact hlt
          exact_mod_cast this
      · have hc : ((⌊(2 : ℝ) ^ k * s⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ k * s⌋ : ℝ) := by
          have : ((⌊(2 : ℝ) ^ k * s⌋.toNat : ℕ) : ℤ) = ⌊(2 : ℝ) ^ k * s⌋ :=
            Int.toNat_of_nonneg hpos.le
          exact_mod_cast this
        rw [hc, ← heq]
        field_simp
    have hf0 : 0 < Int.fract ((2 : ℝ) ^ k * s) := Int.fract_pos.2 hnz
    have hf1 : Int.fract ((2 : ℝ) ^ k * s) < 1 := Int.fract_lt_one _
    set f := Int.fract ((2 : ℝ) ^ k * s) with hfdef
    set δ := min (min f (1 - f)) (1 / 3) with hδ
    have hδpos : 0 < δ := lt_min (lt_min hf0 (by linarith)) (by norm_num)
    have hδf : δ ≤ f := (min_le_left _ _).trans (min_le_left _ _)
    have hδf' : δ ≤ 1 - f := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ 1 / 3 := min_le_right _ _
    refine ⟨e 0, norm_e 0, δ / 2 ^ k, div_pos hδpos hp, fun σ _ => ray_eq s σ, fun x hx => ?_⟩
    rw [mem_ball, dist_eq_norm] at hx
    have hx3 : ‖x - ray s‖ < 1 / (3 * 2 ^ k) := by
      calc ‖x - ray s‖ < δ / 2 ^ k := hx
        _ ≤ (1 / 3) / 2 ^ k := div_le_div_of_nonneg_right hδ3 hp.le
        _ = 1 / (3 * 2 ^ k) := by field_simp
    have hx0 : ⌊(2 : ℝ) ^ k * x 0⌋ = ⌊(2 : ℝ) ^ k * s⌋ := by
      apply floor_eq_of_near _ _ δ
      · have := Int.floor_add_fract ((2 : ℝ) ^ k * s)
        linarith
      · have := Int.floor_add_fract ((2 : ℝ) ^ k * s)
        linarith
      · have h := abs_apply_le_norm (x - ray s) 0
        rw [PiLp.sub_apply, ray_zero] at h
        rw [← mul_sub, abs_mul, abs_of_pos hp]
        calc (2 : ℝ) ^ k * |x 0 - s| < 2 ^ k * (δ / 2 ^ k) := by
              apply mul_lt_mul_of_pos_left _ hp
              linarith
          _ = δ := by field_simp
    have hs0 : ‖ray s - ray s‖ < 1 / (3 * 2 ^ k) := by
      rw [sub_self, norm_zero]
      positivity
    exact hN _ _ ((idx_near_ray k x s hx3 _ hx0).trans
      (idx_near_ray k (ray s) s hs0 _ (by rw [ray_zero])).symm)
  · intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    set r : ℝ := 1 / (3 * 2 ^ k) with hr
    have hr0 : 0 < r := by positivity
    have hjs : (2 : ℝ) ^ k * ((j : ℝ) / 2 ^ k) = j := by field_simp
    refine ⟨e 0, e 0, e 0,
      N (ctr k (fun i => if i = 0 then (j : ℤ) - 1 else ⌊(2 : ℝ) ^ k * (1 / 3)⌋)),
      N (ctr k (fun i => if i = 0 then (j : ℤ) else ⌊(2 : ℝ) ^ k * (1 / 3)⌋)), r,
      norm_e 0, norm_e 0, norm_e 0, hr0, fun σ _ => ray_eq _ σ, fun σ _ => ray_eq _ σ,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx hneg
      rw [mem_ball, dist_eq_norm] at hx
      rw [inner_e_right, PiLp.sub_apply, ray_zero] at hneg
      have h := abs_apply_le_norm (x - ray ((j : ℝ) / 2 ^ k)) 0
      rw [PiLp.sub_apply, ray_zero] at h
      have hx0 : ⌊(2 : ℝ) ^ k * x 0⌋ = (j : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        have h1 : (2 : ℝ) ^ k * x 0 < j := by
          rw [← hjs]
          exact mul_lt_mul_of_pos_left (by linarith) hp
        have h2 : (j : ℝ) - 1 / 3 < 2 ^ k * x 0 := by
          have h3 : |x 0 - (j : ℝ) / 2 ^ k| < r := lt_of_le_of_lt h hx
          rw [abs_lt] at h3
          have h4 : (2 : ℝ) ^ k * r = 1 / 3 := by rw [hr]; field_simp
          nlinarith [h3.1]
        push_cast
        constructor <;> linarith
      exact hN _ _ ((idx_near_ray k x _ hx _ hx0).trans (idx_ctr k _).symm)
    · intro x hx hpos
      rw [mem_ball, dist_eq_norm] at hx
      rw [inner_e_right, PiLp.sub_apply, ray_zero] at hpos
      have h := abs_apply_le_norm (x - ray ((j : ℝ) / 2 ^ k)) 0
      rw [PiLp.sub_apply, ray_zero] at h
      have hx0 : ⌊(2 : ℝ) ^ k * x 0⌋ = (j : ℤ) := by
        rw [Int.floor_eq_iff]
        have h1 : (j : ℝ) < 2 ^ k * x 0 := by
          rw [← hjs]
          exact mul_lt_mul_of_pos_left (by linarith) hp
        have h2 : (2 : ℝ) ^ k * x 0 < j + 1 / 3 := by
          have h3 : |x 0 - (j : ℝ) / 2 ^ k| < r := lt_of_le_of_lt h hx
          rw [abs_lt] at h3
          have h4 : (2 : ℝ) ^ k * r = 1 / 3 := by rw [hr]; field_simp
          nlinarith [h3.2]
        push_cast
        constructor <;> linarith
      exact hN _ _ ((idx_near_ray k x _ hx _ hx0).trans (idx_ctr k _).symm)
    · rw [real_inner_self_eq_norm_sq, norm_e]
      norm_num
    · rw [real_inner_self_eq_norm_sq, norm_e]
      norm_num
    · exact ⟨_, (sub_smul _ _ _).symm⟩

lemma deriv_ray : deriv ray = fun _ => e 0 := funext fun σ => (hasDerivAt_ray σ).deriv

lemma contDiffOn_ray : ContDiffOn ℝ 2 ray (Ioo 0 1) := by
  have hfun : ray = fun σ => ray 0 + σ • e 0 :=
    funext fun σ => by rw [ray_eq 0 σ, sub_zero]
  rw [hfun]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

lemma norm_deriv_ray (s : ℝ) : ‖deriv ray s‖ = 1 := by
  rw [deriv_ray, norm_e]

/-! ## 9. Snell rays need not converge to rays (mo-500956) -/


/-- The smooth index. -/
def nIdx (x : E3) : ℝ := 2 + Real.sin (x 0 + x 1) / 2

lemma contDiff_nIdx : ContDiff ℝ ∞ nIdx := by
  unfold nIdx
  apply contDiff_const.add
  apply ContDiff.div_const
  apply Real.contDiff_sin.comp
  exact (EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3).contDiff.add
    (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3).contDiff

lemma nIdx_pos (x : E3) : 0 < nIdx x := by
  unfold nIdx
  linarith [Real.neg_one_le_sin (x 0 + x 1)]

lemma nIdx_le (x : E3) : nIdx x ≤ 3 := by
  unfold nIdx
  linarith [Real.sin_le_one (x 0 + x 1)]

lemma nIdx_lip (x y : E3) : |nIdx x - nIdx y| ≤ ‖x - y‖ := by
  have h0 := abs_apply_le_norm (x - y) 0
  have h1 := abs_apply_le_norm (x - y) 1
  simp only [PiLp.sub_apply] at h0 h1
  have hs := Real.abs_sin_sub_sin_le (x 0 + x 1) (y 0 + y 1)
  have ht : |x 0 + x 1 - (y 0 + y 1)| ≤ |x 0 - y 0| + |x 1 - y 1| := by
    rw [show x 0 + x 1 - (y 0 + y 1) = (x 0 - y 0) + (x 1 - y 1) by ring]
    exact abs_add_le _ _
  have hxy : nIdx x - nIdx y = (Real.sin (x 0 + x 1) - Real.sin (y 0 + y 1)) / 2 := by
    unfold nIdx; ring
  rw [hxy, abs_div, abs_two]
  linarith

/-- The derivative of the index. -/
def nDer (x : E3) : StrongDual ℝ E3 :=
  (Real.cos (x 0 + x 1) / 2) • ((EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3) +
    (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3))

lemma hasFDerivAt_nIdx (x : E3) : HasFDerivAt nIdx (nDer x) x := by
  have h1 : HasFDerivAt (fun y : E3 => y 0 + y 1)
      ((EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3) +
        (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3)) x :=
    (EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3).hasFDerivAt.add
      (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3).hasFDerivAt
  have h2 := (((Real.hasDerivAt_sin (x 0 + x 1)).comp_hasFDerivAt x h1).const_mul
    (1 / 2 : ℝ)).const_add 2
  have hf : nIdx = fun y => 2 + (1 / 2 : ℝ) * (Real.sin ∘ fun y : E3 => y 0 + y 1) y := by
    funext y
    simp only [nIdx, Function.comp]
    ring
  have hD : nDer x = (1 / 2 : ℝ) • (Real.cos (x 0 + x 1) •
      ((EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3) +
        (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3))) := by
    unfold nDer
    rw [smul_smul]
    congr 1
    ring
  rw [hf, hD]
  exact h2

lemma inner_gradient_nIdx_e_one (x : E3) : ⟪gradient nIdx x, e 1⟫ = Real.cos (x 0 + x 1) / 2 := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_nIdx x).fderiv]
  simp [nDer, e]

lemma inner_gradient_nIdx_e_zero (x : E3) :
    ⟪gradient nIdx x, e 0⟫ = Real.cos (x 0 + x 1) / 2 := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_nIdx x).fderiv]
  simp [nDer, e]

lemma cos_ray_pos (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < Real.cos (s + 1 / 3) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, hs.1], by linarith [Real.pi_gt_three, hs.2]⟩

/-- The ray crosses the level surfaces of `n` transversally. -/
lemma transversal (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ⟪gradient nIdx (ray s), deriv ray s⟫ ≠ 0 := by
  rw [deriv_ray, inner_gradient_nIdx_e_zero, ray_zero, ray_one]
  exact (div_pos (cos_ray_pos s hs) two_pos).ne'

/-- The ray equation fails at `s = 1/2`: its transverse component is missing. -/
lemma not_rayEq :
    ¬ HasDerivAt (fun σ => nIdx (ray σ) • deriv ray σ) (gradient nIdx (ray (1 / 2))) (1 / 2) := by
  intro hd
  simp only [deriv_ray] at hd
  have hc : HasDerivAt (fun σ => nIdx (ray σ)) (nDer (ray (1 / 2)) (e 0)) (1 / 2) :=
    (hasFDerivAt_nIdx (ray (1 / 2))).comp_hasDerivAt (1 / 2) (hasDerivAt_ray (1 / 2))
  have heq := hd.unique (hc.smul_const (e 0))
  have h1 := congrArg (fun v => ⟪v, e 1⟫) heq
  rw [inner_gradient_nIdx_e_one, real_inner_smul_left, inner_e_right, e_apply] at h1
  simp only [ray_zero, ray_one] at h1
  have hcos := cos_ray_pos (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h1
  linarith


/-- mo-500956: the derivation of the ray equation from Snell's law fails. For
`n = 2 + sin(x₀ + x₁)/2`, the cell-centre step indices on the nested dyadic cube partitions converge
uniformly, the line `(s, 1/3, 1/3)` is a Snell ray of every one of them (normal incidence at every
crossing), it is a unit-speed line crossing the level surfaces of `n` transversally, and it does not
solve the ray equation of `n`. -/
theorem not_rayEquationFromSnell : ¬ RayEquationFromSnell := by
  intro hmain
  unfold RayEquationFromSnell at hmain
  have hlip : ∀ x y, |nIdx x - nIdx y| ≤ 1 * ‖x - y‖ := fun x y => by
    rw [one_mul]; exact nIdx_lip x y
  exact not_rayEq
    (hmain nIdx contDiff_nIdx nIdx_pos ⟨3, nIdx_le⟩ cells (fun k => cubeStep k nIdx)
      (fun k => 2 / 2 ^ k) (fun k => isStepMedium_cubeStep k nIdx) refines tendsto_mesh
      (tendstoUniformly_cubeStep nIdx 1 zero_le_one hlip) 1 1 (fun _ => ray) ray one_pos one_pos
      (fun k => isSnellRay_ray k _ (fun x y hxy => by simp only [cubeStep, hxy]))
      tendstoUniformlyOn_ray contDiffOn_ray (fun s _ => norm_deriv_ray s) transversal (1 / 2)
      ⟨by norm_num, by norm_num⟩)

/-! ## Examples -/

/-- Normal incidence: the ray goes straight on, whatever the two indices. -/
example (ν t : V) (hν : ‖ν‖ = 1) (h : IsRefraction 1 (3 / 2) ν ν t) : t = ν :=
  IsRefraction.eq_of_normal 1 (3 / 2) ν t hν (by norm_num) h

/-- Glass to air at 60 degrees (`cos θ = 1/2`, `n₁ sin θ = 3√3/4 > 1`): total internal reflection. -/
example (ν t : V) (hν : ‖ν‖ = 1) (ht : ‖t‖ = 1) (hc : ⟪t, ν⟫ = 1 / 2) :
    ¬ ∃ t₂ : V, ‖t₂‖ = 1 ∧ ∃ μ : ℝ, (1 : ℝ) • t₂ - (3 / 2 : ℝ) • t = μ • ν :=
  no_refraction_of_tir (3 / 2) 1 ν t hν ht (by rw [hc]; norm_num)

/-- Water to glass below the critical angle: a refracted ray exists. -/
example (ν t : V) (hν : ‖ν‖ = 1) (ht : ‖t‖ = 1) (hc : ⟪t, ν⟫ = 1 / 2) :
    ∃ t₂ : V, IsRefraction (4 / 3) (3 / 2) ν t t₂ :=
  (exists_isRefraction_iff (4 / 3) (3 / 2) ν t hν ht (by rw [hc]; norm_num) (by norm_num)
    (by norm_num)).2 (by rw [hc]; norm_num)

/-- In a stack of parallel slabs that returns to the first index the direction is unchanged. -/
example (ν : V) (t : ℕ → V) (hν : ‖ν‖ = 1) (ht0 : ‖t 0‖ = 1) (hc0 : 0 < ⟪t 0, ν⟫)
    (h0 : IsRefraction 1 (3 / 2) ν (t 0) (t 1)) (h1 : IsRefraction (3 / 2) 1 ν (t 1) (t 2)) :
    t 2 = t 0 := by
  have h := slabs_dir_eq (fun j => if j = 1 then (3 / 2 : ℝ) else 1) ν t 2 hν (by norm_num) ht0 hc0
    (by norm_num) (fun j hj => by
      interval_cases j
      · simpa using h0
      · simpa using h1) (by norm_num)
  exact h

end

end Refraction
