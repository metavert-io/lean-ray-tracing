/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib

/-!
# Rays, first hits, a pinhole camera and Möller–Trumbore

Rays and primitives in a real normed / inner product space and in `E3 = EuclideanSpace ℝ (Fin 3)`.
Only `import Mathlib` is needed. Built for mo-171439 (a light inside a polyhedron sees a part of positive
area of at least four faces); visibility uses Mathlib's `IsVisible` (`Mathlib/Analysis/Convex/Visible.lean`).

1. Rays (`ray X d`, `hitParams K X d`): `exists_first_hit` (a ray from `X ∉ S` that meets a closed set has a
   first hit `t > 0`), `isVisible_of_first_hit` (the first hit is visible: no point of `S` strictly between),
   `ray_meets_of_isBounded` (every ray from a point whose complementary component is bounded meets the set),
   `exists_first_hit_finset` (first hit on finitely many compact pieces), `ordConnected_hitParams` and
   `hitParams_convex_compact` (a ray meets a compact convex piece in a parameter interval `[a, b]`),
   `mem_ray_iff`, `segment_subset_ray`.
2. Planes (`plane n c`): `mem_plane_iff_param` (ray–plane intersection parameter), `line_parallel_plane`;
   `face_dirs` (directions from `X` to a compact planar piece lie in a closed cap `δ‖d‖ ≤ ⟪m, d⟫` when `X` is
   off the plane, in the great circle `⟪n, d⟫ = 0` when on it); `isOpen_caps`.
3. Directions in `ℝ³`: `exists_ne_zero_inner_nonpos` (at most three open half-spaces never contain all
   nonzero directions: some `d ≠ 0` has `⟪m i, d⟫ ≤ 0` for all three).
4. A pinhole camera (`persp X Y`, `camDir σ x`): `persp_camDir` (the camera inverts the ray through a screen
   point), `persp_lipschitzOn` (Lipschitz at depth `≥ c > 0` and distance `≤ R`), `exists_camDir_box` (an open
   set of directions contains the camera directions over a screen box), `inner_camDir`, `norm_camDir_le`.
5. Null sets on the screen: `volume_image_eq_zero` (Lipschitz images of `μH[2]`-null sets of `ℝ³` are
   Lebesgue-null in `Fin 2 → ℝ`), `volume_line_eq_zero`, `volume_box_pos`.
6. Headline: `four_lit_faces`: a light at a point off a surface made of finitely many compact planar pieces,
   whose complementary component is bounded, lights a part of positive area (`μH[2]`) of at least four
   pieces.
7. Triangles and Möller–Trumbore: `cross` (coordinates; `ofLp_cross` links Mathlib's `crossProduct`),
   `triangle a b c` with `mem_triangle_iff` (barycentric form), the Möller–Trumbore quantities
   `mtDet mtU mtV mtT`, `mtDet_eq` (`det = -⟪D, e₁ × e₂⟫`: zero iff the ray is parallel to the plane),
   `mt_solution` and `mt_unique` (Cramer's rule for `O + tD = v₀ + u e₁ + v e₂`), and the correctness
   theorem `mt_hit_iff`: when `det ≠ 0` the ray meets the triangle iff `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1`, `t ≥ 0`;
   `mt_hit_param` (the hit is at `t = mtT`).
-/

namespace Rays

open MeasureTheory Set Metric
open scoped RealInnerProductSpace

/-! ## Rays in a normed space -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First hit: if the ray from `X ∉ S` in direction `d` meets the closed set `S` at a parameter
`t₀ ≥ 0`, it has a first hit `t > 0`. -/
theorem exists_first_hit {S : Set E} (hS : IsClosed S) {X d : E} (hX : X ∉ S) {t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (hhit : X + t₀ • d ∈ S) :
    ∃ t : ℝ, 0 < t ∧ X + t • d ∈ S ∧ ∀ s : ℝ, 0 ≤ s → s < t → X + s • d ∉ S := by
  have hc : Continuous (fun t : ℝ => X + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hT : IsCompact (Icc 0 t₀ ∩ (fun t : ℝ => X + t • d) ⁻¹' S) :=
    isCompact_Icc.inter_right (hS.preimage hc)
  obtain ⟨t, ⟨⟨ht0, htt₀⟩, htS⟩, hleast⟩ := hT.exists_isLeast ⟨t₀, ⟨⟨ht₀, le_rfl⟩, hhit⟩⟩
  have htS' : X + t • d ∈ S := htS
  have htpos : 0 < t := by
    rcases ht0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h, zero_smul, add_zero] at htS'
      exact hX htS'
  refine ⟨t, htpos, htS', fun s hs hst hsS => ?_⟩
  have : t ≤ s := hleast ⟨⟨hs, hst.le.trans htt₀⟩, hsS⟩
  linarith

/-- A ray from a point whose complementary component is bounded meets the set. -/
theorem ray_meets_of_isBounded {S : Set E} {X d : E} (hd : d ≠ 0) (hX : X ∉ S)
    (hB : Bornology.IsBounded (connectedComponentIn Sᶜ X)) :
    ∃ t : ℝ, 0 ≤ t ∧ X + t • d ∈ S := by
  by_contra hcon
  have hcon' : ∀ t : ℝ, 0 ≤ t → X + t • d ∉ S := fun t ht h => hcon ⟨t, ht, h⟩
  have hc : Continuous (fun t : ℝ => X + t • d) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hRpre : IsPreconnected ((fun t : ℝ => X + t • d) '' Ici 0) :=
    isPreconnected_Ici.image _ hc.continuousOn
  have hXR : X ∈ (fun t : ℝ => X + t • d) '' Ici 0 := ⟨0, Set.mem_Ici.mpr le_rfl, by simp⟩
  have hRS : (fun t : ℝ => X + t • d) '' Ici 0 ⊆ Sᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hcon' t ht
  have hsub := hRpre.subset_connectedComponentIn hXR hRS
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp (hB.subset hsub)
  have hdn : 0 < ‖d‖ := norm_pos_iff.mpr hd
  have ht0 : 0 ≤ (|C| + ‖X‖ + 1) / ‖d‖ := by positivity
  have h1 := hC (X + ((|C| + ‖X‖ + 1) / ‖d‖) • d) ⟨_, ht0, rfl⟩
  have h2 : ‖((|C| + ‖X‖ + 1) / ‖d‖) • d‖ ≤ ‖X + ((|C| + ‖X‖ + 1) / ‖d‖) • d‖ + ‖X‖ := by
    calc ‖((|C| + ‖X‖ + 1) / ‖d‖) • d‖
        = ‖(X + ((|C| + ‖X‖ + 1) / ‖d‖) • d) - X‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖X + ((|C| + ‖X‖ + 1) / ‖d‖) • d‖ + ‖X‖ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg ht0, div_mul_cancel₀ _ hdn.ne'] at h2
  have := le_abs_self C
  linarith

/-- The first hit of a ray is visible from its origin (Mathlib's `IsVisible`). -/
theorem isVisible_of_first_hit {S : Set E} {X d : E} {t : ℝ} (ht : 0 < t)
    (hfirst : ∀ s : ℝ, 0 ≤ s → s < t → X + s • d ∉ S) :
    IsVisible ℝ S X (X + t • d) := by
  intro z hz hbtw
  obtain ⟨l, ⟨hl0, hl1⟩, rfl⟩ := hbtw.mem_image_Ioo
  have hline : AffineMap.lineMap X (X + t • d) l = X + (l * t) • d := by
    rw [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, add_sub_cancel_left, smul_smul,
      add_comm]
  rw [hline] at hz
  exact hfirst (l * t) (by positivity) (mul_lt_of_lt_one_left ht hl1) hz

end Normed

/-! ## Directions towards a compact planar piece -/

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Directions from `X` to a compact planar set `F ⊆ {⟪n, ·⟫ = c}`: if `X` is off the plane they
lie in a closed cap `δ ‖d‖ ≤ ⟪m, d⟫` with `δ > 0`; if `X` is on the plane they are orthogonal to
`n`. -/
theorem face_dirs {F : Set E} (hF : IsCompact F) {n : E} {c : ℝ}
    (hplane : ∀ p ∈ F, ⟪n, p⟫ = c) (X : E) :
    (∃ m : E, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → ∀ d : E, X + t • d ∈ F → δ * ‖d‖ ≤ ⟪m, d⟫) ∨
    (∀ t : ℝ, 0 < t → ∀ d : E, X + t • d ∈ F → ⟪n, d⟫ = 0) := by
  have key : ∀ t : ℝ, ∀ d : E, X + t • d ∈ F → t * ⟪n, d⟫ = c - ⟪n, X⟫ := by
    intro t d h
    have := hplane _ h
    rw [inner_add_right, real_inner_smul_right] at this
    linarith
  by_cases hX : ⟪n, X⟫ = c
  · right
    intro t ht d h
    have h' := key t d h
    rw [hX, sub_self] at h'
    rcases mul_eq_zero.mp h' with h'' | h''
    · exact absurd h'' ht.ne'
    · exact h''
  · left
    have ha0 : c - ⟪n, X⟫ ≠ 0 := sub_ne_zero.mpr (Ne.symm hX)
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hF.isBounded
    have hR : ∀ p ∈ F, ‖p - X‖ ≤ |C| + ‖X‖ + 1 := by
      intro p hp
      have h1 := hC p hp
      have h2 := norm_sub_le p X
      have h3 := le_abs_self C
      linarith
    have hRpos : 0 < |C| + ‖X‖ + 1 := by positivity
    have hapos : 0 < (c - ⟪n, X⟫) ^ 2 := by positivity
    refine ⟨(c - ⟪n, X⟫) • n, (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1), by positivity, ?_⟩
    intro t ht d h
    have hk := key t d h
    have htd : t * ‖d‖ ≤ |C| + ‖X‖ + 1 := by
      have := hR _ h
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.le] at this
    rw [real_inner_smul_left]
    have hδR : (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (|C| + ‖X‖ + 1) = (c - ⟪n, X⟫) ^ 2 :=
      div_mul_cancel₀ _ hRpos.ne'
    have hδ : 0 ≤ (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) := by positivity
    have e1 : (c - ⟪n, X⟫) * ⟪n, d⟫ * t = (c - ⟪n, X⟫) ^ 2 := by
      rw [mul_assoc, mul_comm ⟪n, d⟫ t, hk]
      ring
    have e2 : (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * ‖d‖ * t ≤ (c - ⟪n, X⟫) ^ 2 := by
      calc (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * ‖d‖ * t
          = (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (t * ‖d‖) := by ring
        _ ≤ (c - ⟪n, X⟫) ^ 2 / (|C| + ‖X‖ + 1) * (|C| + ‖X‖ + 1) :=
          mul_le_mul_of_nonneg_left htd hδ
        _ = (c - ⟪n, X⟫) ^ 2 := hδR
    exact le_of_mul_le_mul_right (e2.trans e1.ge) ht

/-- Finitely many strict cap conditions `⟪m i, d⟫ < δ i * ‖d‖` define an open set. -/
theorem isOpen_caps {ι : Type*} (G : Finset ι) (m : ι → E) (δ : ι → ℝ) :
    IsOpen {d : E | ∀ i ∈ G, ⟪m i, d⟫ < δ i * ‖d‖} := by
  have hset : {d : E | ∀ i ∈ G, ⟪m i, d⟫ < δ i * ‖d‖} =
      ⋂ i ∈ G, {d : E | ⟪m i, d⟫ < δ i * ‖d‖} := by
    ext d
    simp only [mem_iInter, Set.mem_ofPred_eq]
  rw [hset]
  exact isOpen_biInter_finset fun i _ =>
    isOpen_lt (continuous_const.inner continuous_id) (continuous_const.mul continuous_norm)

end Inner

/-! ## Three half-spaces in `ℝ³` -/

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace HelpC

theorem exists_orth {ι : Type*} (G : Finset ι) (hG : G.card ≤ 2) (m : ι → E3) :
    ∃ d : E3, d ≠ 0 ∧ ∀ i ∈ G, ⟪m i, d⟫ = 0 := by
  let f : E3 →ₗ[ℝ] (G → ℝ) :=
    { toFun := fun d i => ⟪m i, d⟫
      map_add' := fun x y => by
        funext i
        simp only [inner_add_right, Pi.add_apply]
      map_smul' := fun r x => by
        funext i
        simp only [real_inner_smul_right, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] }
  have hlt : Module.finrank ℝ (G → ℝ) < Module.finrank ℝ E3 := by
    rw [Module.finrank_pi, finrank_euclideanSpace_fin, Fintype.card_coe]
    omega
  obtain ⟨d, hd, hd0⟩ :=
    Submodule.exists_mem_ne_zero_of_ne_bot (LinearMap.ker_ne_bot_of_finrank_lt hlt)
  refine ⟨d, hd0, fun i hi => ?_⟩
  have hfd : f d = 0 := LinearMap.mem_ker.mp hd
  exact congrFun hfd ⟨i, hi⟩

end HelpC

/-- At most three open half-spaces `⟪m i, d⟫ > 0` never contain all nonzero directions of `ℝ³`. -/
theorem exists_ne_zero_inner_nonpos {ι : Type*} (G : Finset ι) (hG : G.card ≤ 3) (m : ι → E3) :
    ∃ d : E3, d ≠ 0 ∧ ∀ i ∈ G, ⟪m i, d⟫ ≤ 0 := by
  classical
  rcases G.eq_empty_or_nonempty with hG0 | ⟨j, hj⟩
  · obtain ⟨d, hd0, -⟩ := HelpC.exists_orth G (by rw [hG0]; simp) m
    exact ⟨d, hd0, fun i hi => by rw [hG0] at hi; simp at hi⟩
  · have hcard : (G.erase j).card ≤ 2 := by
      rw [Finset.card_erase_of_mem hj]
      omega
    obtain ⟨d, hd0, hd⟩ := HelpC.exists_orth (G.erase j) hcard m
    rcases le_or_gt ⟪m j, d⟫ 0 with hjd | hjd
    · refine ⟨d, hd0, fun i hi => ?_⟩
      by_cases hij : i = j
      · rw [hij]
        exact hjd
      · exact (hd i (Finset.mem_erase.mpr ⟨hij, hi⟩)).le
    · refine ⟨-d, neg_ne_zero.mpr hd0, fun i hi => ?_⟩
      rw [inner_neg_right]
      by_cases hij : i = j
      · rw [hij]
        linarith
      · rw [hd i (Finset.mem_erase.mpr ⟨hij, hi⟩), neg_zero]

/-! ## A pinhole camera -/

/-- The pinhole camera at `X` looking along the third axis:
`Y ↦ ((Y - X) 0 / (Y - X) 2, (Y - X) 1 / (Y - X) 2)`. -/
noncomputable def persp (X Y : E3) : Fin 2 → ℝ :=
  ![(Y - X) 0 / (Y - X) 2, (Y - X) 1 / (Y - X) 2]

/-- The ray direction through the screen point `x`, scaled by `σ`: `σ • (x 0, x 1, 1)`. -/
noncomputable def camDir (σ : ℝ) (x : Fin 2 → ℝ) : E3 := σ • !₂[x 0, x 1, 1]

theorem camDir_two (σ : ℝ) (x : Fin 2 → ℝ) : camDir σ x 2 = σ := by
  simp [camDir]

theorem persp_camDir (X : E3) {σ t : ℝ} (hσ : σ ≠ 0) (ht : t ≠ 0) (x : Fin 2 → ℝ) :
    persp X (X + t • camDir σ x) = x := by
  funext i
  fin_cases i
  · simp [persp, camDir]
    field_simp
  · simp [persp, camDir]
    field_simp

theorem norm_camDir_le (σ : ℝ) (x : Fin 2 → ℝ) :
    ‖camDir σ x‖ ≤ |σ| * (|x 0| + |x 1| + 1) := by
  unfold camDir
  rw [norm_smul, Real.norm_eq_abs]
  gcongr
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity)]
  simp [Fin.sum_univ_three]
  nlinarith [abs_nonneg (x 0), abs_nonneg (x 1), sq_abs (x 0), sq_abs (x 1), abs_mul_abs_self (x 0)]

theorem inner_camDir (m : E3) (σ : ℝ) (x : Fin 2 → ℝ) :
    ⟪m, camDir σ x⟫ = σ * (m 0 * x 0 + m 1 * x 1 + m 2) := by
  unfold camDir
  rw [inner_smul_right]
  congr 1
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- A nonempty open set of directions contains the camera directions over a small box. -/
theorem exists_camDir_box {U : Set E3} (hU : IsOpen U) {d₀ : E3} (hd₀ : d₀ ∈ U) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∃ x₀ : Fin 2 → ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ x : Fin 2 → ℝ, (∀ i, |x i - x₀ i| < ε) → camDir σ x ∈ U := by
  -- a point of `U` off the plane `v 2 = 0`
  obtain ⟨d₁, hd₁U, hd₁2⟩ : ∃ d₁ : E3, d₁ ∈ U ∧ d₁ 2 ≠ 0 := by
    by_cases h0 : d₀ 2 = 0
    · have hcont : Continuous fun t : ℝ => d₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
        fun_prop
      have hpre : IsOpen ((fun t : ℝ => d₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⁻¹' U) :=
        hU.preimage hcont
      have h0mem : (0 : ℝ) ∈ (fun t : ℝ => d₀ + t • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ⁻¹' U := by
        simpa using hd₀
      obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hpre 0 h0mem
      have hmem : η / 2 ∈ ball (0 : ℝ) η := by
        rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
        linarith
      refine ⟨d₀ + (η / 2) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), hball hmem, ?_⟩
      simp [h0]
      exact hη.ne'
    · exact ⟨d₀, hd₀, h0⟩
  set σ : ℝ := d₁ 2 with hσ
  set x₀ : Fin 2 → ℝ := ![d₁ 0 / σ, d₁ 1 / σ] with hx₀
  have hcam : camDir σ x₀ = d₁ := by
    ext i
    fin_cases i
    · simp [camDir, hx₀]
      field_simp
    · simp [camDir, hx₀]
      field_simp
    · simp [camDir, hσ]
  have hcont : Continuous (camDir σ) := by
    unfold camDir
    fun_prop
  have hpre : IsOpen (camDir σ ⁻¹' U) := hU.preimage hcont
  have hx₀mem : x₀ ∈ camDir σ ⁻¹' U := by
    rw [Set.mem_preimage, hcam]
    exact hd₁U
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hpre x₀ hx₀mem
  refine ⟨σ, hd₁2, x₀, ε, hε, fun x hx => ?_⟩
  have hxb : x ∈ ball x₀ ε := by
    rw [mem_ball, dist_pi_lt_iff hε]
    intro i
    rw [Real.dist_eq]
    exact hx i
  exact hball hxb

namespace HelpE

/-- A quotient estimate: `|p/q - p'/q'| ≤ (1/c + R/c²) D` when the denominators are at least `c`,
`|p'| ≤ R`, and numerators and denominators differ by at most `D`. -/
theorem div_sub_div_le {p q p' q' c R D : ℝ} (hc : 0 < c) (hq : c ≤ |q|) (hq' : c ≤ |q'|)
    (hp' : |p'| ≤ R) (hpp : |p - p'| ≤ D) (hqq : |q - q'| ≤ D) :
    |p / q - p' / q'| ≤ (1 / c + R / c ^ 2) * D := by
  have hq0 : q ≠ 0 := by
    intro h
    rw [h, abs_zero] at hq
    linarith
  have hq0' : q' ≠ 0 := by
    intro h
    rw [h, abs_zero] at hq'
    linarith
  have hD : 0 ≤ D := (abs_nonneg _).trans hpp
  have hR : 0 ≤ R := (abs_nonneg _).trans hp'
  have hqpos : 0 < |q| := lt_of_lt_of_le hc hq
  have hqpos' : 0 < |q'| := lt_of_lt_of_le hc hq'
  have heq : p / q - p' / q' = (p - p') / q + p' * (q' - q) / (q * q') := by
    field_simp
    ring
  have hqq' : |q' - q| ≤ D := by rw [abs_sub_comm]; exact hqq
  rw [heq]
  calc |(p - p') / q + p' * (q' - q) / (q * q')|
      ≤ |(p - p') / q| + |p' * (q' - q) / (q * q')| := abs_add_le _ _
    _ = |p - p'| / |q| + |p'| * |q' - q| / (|q| * |q'|) := by
        rw [abs_div, abs_div, abs_mul, abs_mul]
    _ ≤ D / c + R * D / (c * c) := by
        gcongr
    _ = (1 / c + R / c ^ 2) * D := by
        field_simp

end HelpE

/-- The camera is Lipschitz on points at depth at least `c > 0` and distance at most `R`. -/
theorem persp_lipschitzOn (X : E3) {c R : ℝ} (hc : 0 < c) :
    ∃ K : NNReal, LipschitzOnWith K (persp X) {Y | c ≤ |(Y - X) 2| ∧ ‖Y - X‖ ≤ R} := by
  refine ⟨⟨1 / c + max R 0 / c ^ 2, by positivity⟩, ?_⟩
  apply LipschitzOnWith.of_dist_le_mul
  intro Y hY Y' hY'
  obtain ⟨hY2, hYR⟩ := hY
  obtain ⟨hY2', hYR'⟩ := hY'
  have hD : ∀ j : Fin 3, |(Y - X) j - (Y' - X) j| ≤ dist Y Y' := by
    intro j
    have h1 : (Y - X) j - (Y' - X) j = (Y - Y') j := by
      simp only [PiLp.sub_apply]
      ring
    rw [h1, dist_eq_norm, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (Y - Y') j
  have hB : ∀ j : Fin 3, |(Y' - X) j| ≤ max R 0 := by
    intro j
    rw [← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (Y' - X) j).trans (hYR'.trans (le_max_left _ _))
  have hK : (0 : ℝ) ≤ (1 / c + max R 0 / c ^ 2) * dist Y Y' := by positivity
  change dist (persp X Y) (persp X Y') ≤ (1 / c + max R 0 / c ^ 2) * dist Y Y'
  rw [dist_pi_le_iff hK]
  intro i
  rw [Real.dist_eq]
  fin_cases i
  · exact HelpE.div_sub_div_le hc hY2 hY2' (hB 0) (hD 0) (hD 2)
  · exact HelpE.div_sub_div_le hc hY2 hY2' (hB 1) (hD 1) (hD 2)

/-! ## Null sets on the screen -/

/-- A Lipschitz image in the screen of an `μH[2]`-null set of `ℝ³` is Lebesgue-null. -/
theorem volume_image_eq_zero {A : Set E3} (hA : μH[2] A = 0) {f : E3 → (Fin 2 → ℝ)} {K : NNReal}
    (hf : LipschitzOnWith K f A) : volume (f '' A) = 0 := by
  have h1 := hf.hausdorffMeasure_image_le (d := 2) (by norm_num)
  rw [hA, mul_zero] at h1
  have h2 := MeasureTheory.hausdorffMeasure_pi_real (ι := Fin 2)
  rw [Fintype.card_fin, Nat.cast_ofNat] at h2
  rw [← h2]
  exact nonpos_iff_eq_zero.mp h1

/-- Lines in the screen are null. -/
theorem volume_line_eq_zero {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    volume {x : Fin 2 → ℝ | a * x 0 + b * x 1 = c} = 0 := by
  let s : AffineSubspace ℝ (Fin 2 → ℝ) :=
    { carrier := {x | a * x 0 + b * x 1 = c}
      smul_vsub_vadd_mem' := by
        intro k p1 p2 p3 h1 h2 h3
        simp only [Set.mem_ofPred_eq, vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply,
          Pi.sub_apply, smul_eq_mul] at *
        linear_combination k * h1 - k * h2 + h3 }
  have hs : s ≠ ⊤ := by
    intro htop
    rcases hab with ha | hb
    · have hmem : (![(c + 1) / a, 0] : Fin 2 → ℝ) ∈ s := by rw [htop]; exact AffineSubspace.mem_top _ _ _
      change a * ((c + 1) / a) + b * 0 = c at hmem
      field_simp at hmem
      linarith
    · have hmem : (![0, (c + 1) / b] : Fin 2 → ℝ) ∈ s := by rw [htop]; exact AffineSubspace.mem_top _ _ _
      change a * 0 + b * ((c + 1) / b) = c at hmem
      field_simp at hmem
      linarith
  exact MeasureTheory.Measure.addHaar_affineSubspace volume s hs

/-- Open boxes in the screen have positive measure. -/
theorem volume_box_pos (x₀ : Fin 2 → ℝ) {ε : ℝ} (hε : 0 < ε) :
    0 < volume {x : Fin 2 → ℝ | ∀ i, |x i - x₀ i| < ε} := by
  have hopen : IsOpen {x : Fin 2 → ℝ | ∀ i, |x i - x₀ i| < ε} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  exact hopen.measure_pos volume ⟨x₀, by simp [hε]⟩

/-! ## Four lit faces -/

/-- A light at a point `X` off a surface made of finitely many compact planar pieces, whose
complementary component is bounded, lights a part of positive area of at least four pieces. -/
theorem four_lit_faces (faces : Finset (Set E3))
    (hcpt : ∀ F ∈ faces, IsCompact F)
    (hplanar : ∀ F ∈ faces, ∃ n : E3, n ≠ 0 ∧ ∃ c : ℝ, ∀ p ∈ F, ⟪n, p⟫ = c)
    (X : E3) (hX : X ∉ ⋃ F ∈ faces, F)
    (hB : Bornology.IsBounded (connectedComponentIn (⋃ F ∈ faces, F)ᶜ X)) :
    4 ≤ Set.ncard {F | F ∈ faces ∧ 0 < μH[2] {Y ∈ F | IsVisible ℝ (⋃ F ∈ faces, F) X Y}} := by
  classical
  set S : Set E3 := ⋃ F ∈ faces, F with hS
  have hSc : IsCompact S := faces.isCompact_biUnion hcpt
  set G : Finset (Set E3) :=
    faces.filter (fun F => 0 < μH[2] {Y ∈ F | IsVisible ℝ S X Y}) with hG
  have hcard : Set.ncard {F | F ∈ faces ∧ 0 < μH[2] {Y ∈ F | IsVisible ℝ S X Y}} = G.card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext F
    simp [hG]
  rw [hcard]
  by_contra hlt
  have hG3 : G.card ≤ 3 := by omega
  -- every direction has a visible first hit on some face
  have hcover : ∀ d : E3, d ≠ 0 → ∃ t : ℝ, 0 < t ∧ ∃ F ∈ faces,
      X + t • d ∈ F ∧ IsVisible ℝ S X (X + t • d) := by
    intro d hd
    obtain ⟨t₀, ht₀, hhit⟩ := ray_meets_of_isBounded hd hX hB
    obtain ⟨t, ht, htS, hfirst⟩ := exists_first_hit hSc.isClosed hX ht₀ hhit
    obtain ⟨F, hF, hYF⟩ := Set.mem_iUnion₂.mp htS
    exact ⟨t, ht, F, hF, hYF, isVisible_of_first_hit ht hfirst⟩
  -- the surface stays at distance between `r > 0` and `R` from `X`
  obtain ⟨r, hr, hrS⟩ : ∃ r : ℝ, 0 < r ∧ ∀ Y ∈ S, r ≤ ‖Y - X‖ := by
    rcases S.eq_empty_or_nonempty with hSe | hSne
    · refine ⟨1, one_pos, fun Y hY => ?_⟩
      rw [hSe] at hY
      exact absurd hY (Set.notMem_empty Y)
    · refine ⟨Metric.infDist X S, (hSc.isClosed.notMem_iff_infDist_pos hSne).mp hX,
        fun Y hY => ?_⟩
      calc Metric.infDist X S ≤ dist X Y := Metric.infDist_le_dist_of_mem hY
        _ = ‖Y - X‖ := by rw [dist_comm, dist_eq_norm]
  obtain ⟨R, hRS⟩ : ∃ R : ℝ, ∀ Y ∈ S, ‖Y - X‖ ≤ R := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hSc.isBounded
    exact ⟨C + ‖X‖, fun Y hY => (norm_sub_le Y X).trans (by linarith [hC Y hY])⟩
  -- cap or flat data for every face
  obtain ⟨m, δ, hmδ⟩ : ∃ (m : Set E3 → E3) (δ : Set E3 → ℝ), ∀ F ∈ faces,
      (0 < δ F ∧ ∀ t : ℝ, 0 < t → ∀ d : E3, X + t • d ∈ F → δ F * ‖d‖ ≤ ⟪m F, d⟫) ∨
      (m F ≠ 0 ∧ δ F = 0 ∧ ∀ t : ℝ, 0 < t → ∀ d : E3, X + t • d ∈ F → ⟪m F, d⟫ = 0) := by
    have key : ∀ F : Set E3, ∃ (mm : E3) (dd : ℝ), F ∈ faces →
        ((0 < dd ∧ ∀ t : ℝ, 0 < t → ∀ d : E3, X + t • d ∈ F → dd * ‖d‖ ≤ ⟪mm, d⟫) ∨
        (mm ≠ 0 ∧ dd = 0 ∧ ∀ t : ℝ, 0 < t → ∀ d : E3, X + t • d ∈ F → ⟪mm, d⟫ = 0)) := by
      intro F
      by_cases hF : F ∈ faces
      · obtain ⟨n, hn, c, hnc⟩ := hplanar F hF
        rcases face_dirs (hcpt F hF) hnc X with ⟨mm, dd, hdd, hcap⟩ | hflat
        · exact ⟨mm, dd, fun _ => Or.inl ⟨hdd, hcap⟩⟩
        · exact ⟨n, 0, fun _ => Or.inr ⟨hn, rfl, hflat⟩⟩
      · exact ⟨0, 0, fun h => absurd h hF⟩
    choose mm dd hmm using key
    exact ⟨mm, dd, hmm⟩
  set Gc : Finset (Set E3) := G.filter (fun F => 0 < δ F) with hGc
  have hGc3 : Gc.card ≤ 3 := le_trans (Finset.card_filter_le _ _) hG3
  obtain ⟨d₀, hd₀, hd₀m⟩ := exists_ne_zero_inner_nonpos Gc hGc3 m
  set U : Set E3 := {d : E3 | ∀ F ∈ Gc, ⟪m F, d⟫ < δ F * ‖d‖} with hU
  have hUo : IsOpen U := isOpen_caps Gc m δ
  have hd₀U : d₀ ∈ U := by
    intro F hF
    have hδ : 0 < δ F := (Finset.mem_filter.mp hF).2
    calc ⟪m F, d₀⟫ ≤ 0 := hd₀m F hF
      _ < δ F * ‖d₀‖ := mul_pos hδ (norm_pos_iff.mpr hd₀)
  obtain ⟨σ, hσ, x₀, ε, hε, hbox⟩ := exists_camDir_box hUo hd₀U
  set M : ℝ := |σ| * (|x₀ 0| + |x₀ 1| + 2 * ε + 1) with hM
  have hMpos : 0 < M := by
    rw [hM]
    exact mul_pos (abs_pos.mpr hσ) (by positivity)
  set c : ℝ := r * |σ| / M with hc
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos (mul_pos hr (abs_pos.mpr hσ)) hMpos
  obtain ⟨K, hK⟩ := persp_lipschitzOn X (R := R) hcpos
  set Reg : Set E3 := {Y | c ≤ |(Y - X) 2| ∧ ‖Y - X‖ ≤ R} with hReg
  set B : Set (Fin 2 → ℝ) := {x : Fin 2 → ℝ | ∀ i, |x i - x₀ i| < ε} with hBdef
  -- the box is covered by lines (flat faces of `G`) and camera images of unlit faces
  have hsub : B ⊆ (⋃ F ∈ G.filter (fun F => ¬ 0 < δ F), {x : Fin 2 → ℝ | ⟪m F, camDir σ x⟫ = 0}) ∪
      ⋃ F ∈ faces.filter (fun F => F ∉ G),
        persp X '' ({Y ∈ F | IsVisible ℝ S X Y} ∩ Reg) := by
    intro x hx
    have hxB : ∀ i, |x i - x₀ i| < ε := hx
    obtain ⟨d, hd⟩ : ∃ d : E3, d = camDir σ x := ⟨_, rfl⟩
    have hd2 : d 2 = σ := by
      rw [hd]
      exact camDir_two σ x
    have hd0 : d ≠ 0 := by
      intro h
      have h2 := hd2
      rw [h, PiLp.zero_apply] at h2
      exact hσ h2.symm
    have hdU : ∀ F ∈ Gc, ⟪m F, d⟫ < δ F * ‖d‖ := by
      have h1 := hbox x hxB
      rw [← hd] at h1
      exact h1
    obtain ⟨t, ht, F, hF, hYF, hvis⟩ := hcover d hd0
    by_cases hFG : F ∈ G
    · by_cases hδF : 0 < δ F
      · exfalso
        have hFGc : F ∈ Gc := Finset.mem_filter.mpr ⟨hFG, hδF⟩
        rcases hmδ F hF with ⟨_, hcap⟩ | ⟨_, hδ0, _⟩
        · exact absurd (hcap t ht d hYF) (not_le.mpr (hdU F hFGc))
        · rw [hδ0] at hδF
          exact lt_irrefl 0 hδF
      · refine Set.mem_union_left _
          (Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hFG, hδF⟩, ?_⟩)
        rcases hmδ F hF with ⟨hδpos, _⟩ | ⟨_, _, hflat⟩
        · exact absurd hδpos hδF
        · show ⟪m F, camDir σ x⟫ = 0
          rw [← hd]
          exact hflat t ht d hYF
    · refine Set.mem_union_right _
        (Set.mem_iUnion₂.mpr ⟨F, Finset.mem_filter.mpr ⟨hF, hFG⟩, ?_⟩)
      have hYS : X + t • d ∈ S := Set.mem_iUnion₂.mpr ⟨F, hF, hYF⟩
      have hsubX : X + t • d - X = t • d := add_sub_cancel_left X (t • d)
      have hx0 : |x 0| ≤ |x₀ 0| + ε := by
        have h1 := hxB 0
        have h2 := abs_sub_abs_le_abs_sub (x 0) (x₀ 0)
        linarith
      have hx1 : |x 1| ≤ |x₀ 1| + ε := by
        have h1 := hxB 1
        have h2 := abs_sub_abs_le_abs_sub (x 1) (x₀ 1)
        linarith
      have hnormd : ‖d‖ ≤ M := by
        rw [hd]
        calc ‖camDir σ x‖ ≤ |σ| * (|x 0| + |x 1| + 1) := norm_camDir_le σ x
          _ ≤ |σ| * (|x₀ 0| + |x₀ 1| + 2 * ε + 1) := by
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg σ)
            linarith
      have hrt : r ≤ t * M := by
        have h1 := hrS _ hYS
        rw [hsubX, norm_smul, Real.norm_eq_abs, abs_of_pos ht] at h1
        calc r ≤ t * ‖d‖ := h1
          _ ≤ t * M := mul_le_mul_of_nonneg_left hnormd ht.le
      have htM : r / M ≤ t := by
        rw [div_le_iff₀ hMpos]
        exact hrt
      refine ⟨X + t • d, ⟨⟨hYF, hvis⟩, ?_, ?_⟩, ?_⟩
      · rw [hsubX, PiLp.smul_apply, smul_eq_mul, hd2, abs_mul, abs_of_pos ht]
        calc c = r / M * |σ| := by rw [hc]; ring
          _ ≤ t * |σ| := mul_le_mul_of_nonneg_right htM (abs_nonneg σ)
      · exact hRS _ hYS
      · rw [hd]
        exact persp_camDir X hσ ht.ne' x
  have hnull1 : ∀ F ∈ G.filter (fun F => ¬ 0 < δ F),
      volume {x : Fin 2 → ℝ | ⟪m F, camDir σ x⟫ = 0} = 0 := by
    intro F hF
    have hFG := Finset.mem_filter.mp hF
    have hFfaces : F ∈ faces := (Finset.mem_filter.mp hFG.1).1
    have hmF : m F ≠ 0 := by
      rcases hmδ F hFfaces with ⟨hδpos, _⟩ | ⟨hm0, _, _⟩
      · exact absurd hδpos hFG.2
      · exact hm0
    have hset : {x : Fin 2 → ℝ | ⟪m F, camDir σ x⟫ = 0} =
        {x : Fin 2 → ℝ | m F 0 * x 0 + m F 1 * x 1 = - m F 2} := by
      ext x
      rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, inner_camDir]
      constructor
      · intro h
        have h1 := (mul_eq_zero.mp h).resolve_left hσ
        linarith
      · intro h
        rw [show m F 0 * x 0 + m F 1 * x 1 + m F 2 = 0 by linarith, mul_zero]
    by_cases h01 : m F 0 ≠ 0 ∨ m F 1 ≠ 0
    · rw [hset]
      exact volume_line_eq_zero h01
    · push Not at h01
      have h2 : m F 2 ≠ 0 := by
        intro h2
        apply hmF
        ext i
        fin_cases i
        · simpa using h01.1
        · simpa using h01.2
        · simpa using h2
      have hempty : {x : Fin 2 → ℝ | ⟪m F, camDir σ x⟫ = 0} = ∅ := by
        ext x
        rw [Set.mem_ofPred_eq, inner_camDir, h01.1, h01.2]
        simp only [zero_mul, zero_add, Set.mem_empty_iff_false, iff_false]
        exact mul_ne_zero hσ h2
      rw [hempty, measure_empty]
  have hnull2 : ∀ F ∈ faces.filter (fun F => F ∉ G),
      volume (persp X '' ({Y ∈ F | IsVisible ℝ S X Y} ∩ Reg)) = 0 := by
    intro F hF
    have hF' := Finset.mem_filter.mp hF
    have hlit : μH[2] {Y ∈ F | IsVisible ℝ S X Y} = 0 := by
      have hnot : ¬ (0 < μH[2] {Y ∈ F | IsVisible ℝ S X Y}) := by
        intro hpos
        exact hF'.2 (Finset.mem_filter.mpr ⟨hF'.1, hpos⟩)
      exact nonpos_iff_eq_zero.mp (not_lt.mp hnot)
    have hA : μH[2] ({Y ∈ F | IsVisible ℝ S X Y} ∩ Reg) = 0 :=
      measure_mono_null Set.inter_subset_left hlit
    exact volume_image_eq_zero hA (hK.mono Set.inter_subset_right)
  have hBpos : 0 < volume B := volume_box_pos x₀ hε
  have hBnull : volume B = 0 := by
    apply measure_mono_null hsub
    apply measure_union_null
    · exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hnull1
    · exact (measure_biUnion_null_iff (Finset.countable_toSet _)).mpr hnull2
  exact absurd hBnull hBpos.ne'


/-! ## Primitives: rays, hit parameters, planes -/

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ray from `X` in direction `d`: the points `X + t • d` with `t ≥ 0`. -/
def ray (X d : E) : Set E := (fun t : ℝ => X + t • d) '' Ici 0

/-- The parameters `t` at which the line `X + t • d` lies in `K`. -/
def hitParams (K : Set E) (X d : E) : Set ℝ := {t : ℝ | X + t • d ∈ K}

theorem mem_ray_iff {X d p : E} : p ∈ ray X d ↔ ∃ t : ℝ, 0 ≤ t ∧ X + t • d = p := by
  exact Iff.rfl

theorem segment_subset_ray (X d : E) {t : ℝ} (ht : 0 ≤ t) : segment ℝ X (X + t • d) ⊆ ray X d := by
  rintro p ⟨a, b, ha, hb, hab, rfl⟩
  rw [mem_ray_iff]
  refine ⟨b * t, mul_nonneg hb ht, ?_⟩
  calc X + (b * t) • d = (a + b) • X + (b * t) • d := by rw [hab, one_smul]
    _ = a • X + b • (X + t • d) := by module

/-- A line meets a convex set in an interval of parameters. -/
theorem ordConnected_hitParams {K : Set E} (hK : Convex ℝ K) (X d : E) :
    OrdConnected (hitParams K X d) := by
  have hc : Convex ℝ (hitParams K X d) := by
    intro s hs t ht a b ha hb hab
    simp only [hitParams, Set.mem_ofPred_eq, smul_eq_mul] at hs ht ⊢
    have e : X + (a * s + b * t) • d = a • (X + s • d) + b • (X + t • d) := by
      calc X + (a * s + b * t) • d = (a + b) • X + (a * s + b * t) • d := by rw [hab, one_smul]
        _ = a • (X + s • d) + b • (X + t • d) := by module
    rw [e]
    exact hK hs ht ha hb hab
  exact hc.ordConnected

/-- A ray (with `d ≠ 0`) meets a compact convex set in a compact interval `[a, b]` of parameters
`t ≥ 0`, when it meets it at all. -/
theorem hitParams_convex_compact {K : Set E} (hK : Convex ℝ K) (hKc : IsCompact K) {X d : E}
    (hd : d ≠ 0) (hne : ∃ t : ℝ, 0 ≤ t ∧ X + t • d ∈ K) :
    ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ {t : ℝ | 0 ≤ t ∧ X + t • d ∈ K} = Icc a b := by
  set S : Set ℝ := {t : ℝ | 0 ≤ t ∧ X + t • d ∈ K} with hSdef
  have hconv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    obtain ⟨hx0, hxK⟩ := hx
    obtain ⟨hy0, hyK⟩ := hy
    refine ⟨by positivity, ?_⟩
    have hmem := hK hxK hyK ha hb hab
    convert hmem using 1
    obtain rfl : b = 1 - a := by linarith
    simp only [smul_eq_mul]
    module
  have hclosed : IsClosed S := by
    have hf : Continuous fun t : ℝ => X + t • d := by fun_prop
    exact IsClosed.inter (isClosed_le continuous_const continuous_id) (hKc.isClosed.preimage hf)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hKc.isBounded
  have hdpos : 0 < ‖d‖ := norm_pos_iff.2 hd
  have hsub : S ⊆ Icc 0 ((R + ‖X‖) / ‖d‖) := by
    intro t ht
    obtain ⟨ht0, htK⟩ := ht
    refine ⟨ht0, ?_⟩
    rw [le_div_iff₀ hdpos]
    have h1 : ‖X + t • d‖ ≤ R := by
      have hb := hR htK
      rwa [Metric.mem_closedBall, dist_zero_right] at hb
    have h2 : ‖t • d‖ ≤ ‖X + t • d‖ + ‖X‖ := by
      calc ‖t • d‖ = ‖(X + t • d) - X‖ := by rw [add_sub_cancel_left]
        _ ≤ ‖X + t • d‖ + ‖X‖ := norm_sub_le _ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0] at h2
    linarith
  have hcpt : IsCompact S := isCompact_Icc.of_isClosed_subset hclosed hsub
  have hSne : S.Nonempty := hne
  have hInf := hcpt.sInf_mem hSne
  have hSup := hcpt.sSup_mem hSne
  refine ⟨sInf S, sSup S, hInf.1, csInf_le_csSup hSne hcpt.bddBelow hcpt.bddAbove, ?_⟩
  ext t
  constructor
  · intro ht
    exact ⟨csInf_le hcpt.bddBelow ht, le_csSup hcpt.bddAbove ht⟩
  · intro ht
    exact hconv.ordConnected.out hInf hSup ht

/-- First hit on finitely many compact pieces: if the ray meets one of them, there is a first
parameter `t ≥ 0` and a piece containing `X + t • d`, and no piece meets the ray before `t`. -/
theorem exists_first_hit_finset {ι : Type*} (pieces : Finset ι) (K : ι → Set E)
    (hK : ∀ i ∈ pieces, IsCompact (K i)) {X d : E}
    (hhit : ∃ i ∈ pieces, ∃ t : ℝ, 0 ≤ t ∧ X + t • d ∈ K i) :
    ∃ i ∈ pieces, ∃ t : ℝ, 0 ≤ t ∧ X + t • d ∈ K i ∧
      ∀ j ∈ pieces, ∀ s : ℝ, 0 ≤ s → s < t → X + s • d ∉ K j := by
  obtain ⟨i₀, hi₀, t₀, ht₀, ht₀K⟩ := hhit
  have hf : Continuous fun t : ℝ => X + t • d := by fun_prop
  set T : Set ℝ := ⋃ i ∈ pieces, (Icc 0 t₀ ∩ (fun t : ℝ => X + t • d) ⁻¹' K i) with hT
  have hTc : IsCompact T := by
    refine pieces.isCompact_biUnion fun i hi => ?_
    exact isCompact_Icc.inter_right ((hK i hi).isClosed.preimage hf)
  have hTne : T.Nonempty := ⟨t₀, Set.mem_iUnion₂.2 ⟨i₀, hi₀, ⟨ht₀, le_rfl⟩, ht₀K⟩⟩
  obtain ⟨m, hmT, hmle⟩ := hTc.exists_isLeast hTne
  obtain ⟨i, hi, ⟨hm0, hmt₀⟩, hmK⟩ := Set.mem_iUnion₂.1 hmT
  refine ⟨i, hi, m, hm0, hmK, ?_⟩
  intro j hj s hs0 hsm hsK
  have hsT : s ∈ T := Set.mem_iUnion₂.2 ⟨j, hj, ⟨hs0, by linarith⟩, hsK⟩
  have hms := hmle hsT
  linarith

end Normed

section Inner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The plane `{p | ⟪n, p⟫ = c}`. -/
def plane (n : E) (c : ℝ) : Set E := {p | ⟪n, p⟫ = c}

/-- Ray–plane intersection: when `⟪n, d⟫ ≠ 0` the line meets the plane at exactly one parameter. -/
theorem mem_plane_iff_param {n X d : E} {c t : ℝ} (hnd : ⟪n, d⟫ ≠ 0) :
    X + t • d ∈ plane n c ↔ t = (c - ⟪n, X⟫) / ⟪n, d⟫ := by
  simp only [plane, Set.mem_ofPred_eq, inner_add_right, inner_smul_right]
  rw [eq_div_iff hnd]
  constructor <;> intro h <;> linarith

/-- A line parallel to a plane either lies in it or misses it. -/
theorem line_parallel_plane {n X d : E} {c : ℝ} (hnd : ⟪n, d⟫ = 0) (t : ℝ) :
    X + t • d ∈ plane n c ↔ X ∈ plane n c := by
  simp only [plane, Set.mem_ofPred_eq, inner_add_right, inner_smul_right, hnd, mul_zero, add_zero]

end Inner

/-! ## Triangles and Möller–Trumbore in `ℝ³` -/


/-- The cross product on `E3`, in coordinates. -/
noncomputable def cross (a b : E3) : E3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- The filled triangle with corners `a b c`. -/
def triangle (a b c : E3) : Set E3 := convexHull ℝ {a, b, c}

theorem cross_apply (a b : E3) :
    cross a b 0 = a 1 * b 2 - a 2 * b 1 ∧ cross a b 1 = a 2 * b 0 - a 0 * b 2 ∧
      cross a b 2 = a 0 * b 1 - a 1 * b 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [cross]

theorem inner_cross_self_left (a b : E3) : ⟪a, cross a b⟫ = 0 := by
  obtain ⟨h0, h1, h2⟩ := cross_apply a b
  simp only [PiLp.inner_apply, Fin.sum_univ_three, h0, h1, h2, Real.inner_apply]
  ring

theorem inner_cross_self_right (a b : E3) : ⟪b, cross a b⟫ = 0 := by
  obtain ⟨h0, h1, h2⟩ := cross_apply a b
  simp only [PiLp.inner_apply, Fin.sum_univ_three, h0, h1, h2, Real.inner_apply]
  ring

/-- The link to Mathlib's `crossProduct` on `Fin 3 → ℝ`. -/
theorem ofLp_cross (a b : E3) :
    WithLp.ofLp (cross a b) = crossProduct (WithLp.ofLp a) (WithLp.ofLp b) := by
  rw [_root_.cross_apply]
  rfl

/-- Barycentric form of a triangle. -/
theorem mem_triangle_iff {a b c p : E3} :
    p ∈ triangle a b c ↔
      ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ p = a + u • (b - a) + v • (c - a) := by
  constructor
  · intro hp
    have hsub : convexHull ℝ {a, b, c} ⊆
        {q : E3 | ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ q = a + u • (b - a) + v • (c - a)} := by
      apply convexHull_min
      · intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨0, 0, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨1, 0, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, le_rfl, zero_le_one, by norm_num, by simp⟩
      · intro x hx y hy α β hα hβ hαβ
        obtain ⟨u1, v1, hu1, hv1, huv1, rfl⟩ := hx
        obtain ⟨u2, v2, hu2, hv2, huv2, rfl⟩ := hy
        refine ⟨α * u1 + β * u2, α * v1 + β * v2, by positivity, by positivity, ?_, ?_⟩
        · nlinarith [mul_le_mul_of_nonneg_left huv1 hα, mul_le_mul_of_nonneg_left huv2 hβ]
        · obtain rfl : β = 1 - α := by linarith
          module
    exact hsub hp
  · rintro ⟨u, v, hu, hv, huv, rfl⟩
    have hconv : Convex ℝ (triangle a b c) := convex_convexHull ℝ _
    have hmem := hconv.sum_mem (t := Finset.univ) (w := ![1 - u - v, u, v]) (z := ![a, b, c])
      ?_ ?_ ?_
    · convert hmem using 1
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      module
    · intro i _
      fin_cases i <;> simp <;> linarith
    · simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    · intro i _
      fin_cases i <;> exact subset_convexHull ℝ _ (by simp)

/-- Möller–Trumbore determinant `⟪e₁, D × e₂⟫` for the ray `O + t • D` and the triangle
`(v₀, v₁, v₂)`, with `e₁ = v₁ - v₀`, `e₂ = v₂ - v₀`. -/
noncomputable def mtDet (D v0 v1 v2 : E3) : ℝ := ⟪v1 - v0, cross D (v2 - v0)⟫

/-- Möller–Trumbore barycentric coordinate `u = ⟪s, D × e₂⟫ / det`, `s = O - v₀`. -/
noncomputable def mtU (O D v0 v1 v2 : E3) : ℝ := ⟪O - v0, cross D (v2 - v0)⟫ / mtDet D v0 v1 v2

/-- Möller–Trumbore barycentric coordinate `v = ⟪D, s × e₁⟫ / det`. -/
noncomputable def mtV (O D v0 v1 v2 : E3) : ℝ := ⟪D, cross (O - v0) (v1 - v0)⟫ / mtDet D v0 v1 v2

/-- Möller–Trumbore ray parameter `t = ⟪e₂, s × e₁⟫ / det`. -/
noncomputable def mtT (O D v0 v1 v2 : E3) : ℝ :=
  ⟪v2 - v0, cross (O - v0) (v1 - v0)⟫ / mtDet D v0 v1 v2

/-- The determinant vanishes exactly when the ray is parallel to the triangle's plane:
`det = -⟪D, e₁ × e₂⟫`. -/
theorem mtDet_eq (D v0 v1 v2 : E3) : mtDet D v0 v1 v2 = -⟪D, cross (v1 - v0) (v2 - v0)⟫ := by
  unfold mtDet
  generalize v1 - v0 = e1
  generalize v2 - v0 = e2
  obtain ⟨h0, h1, h2⟩ := cross_apply D e2
  obtain ⟨k0, k1, k2⟩ := cross_apply e1 e2
  simp only [PiLp.inner_apply, Fin.sum_univ_three, h0, h1, h2, k0, k1, k2, Real.inner_apply]
  ring

/-- Möller–Trumbore solves the system (Cramer's rule): `O + t D = v₀ + u e₁ + v e₂`. -/
theorem mt_solution {O D v0 v1 v2 : E3} (h : mtDet D v0 v1 v2 ≠ 0) :
    O + mtT O D v0 v1 v2 • D =
      v0 + mtU O D v0 v1 v2 • (v1 - v0) + mtV O D v0 v1 v2 • (v2 - v0) := by
  rw [← smul_right_inj h]
  simp only [smul_add, smul_smul]
  unfold mtT mtU mtV
  rw [mul_div_cancel₀ _ h, mul_div_cancel₀ _ h, mul_div_cancel₀ _ h]
  ext i
  fin_cases i <;> simp [mtDet, cross, PiLp.inner_apply, Fin.sum_univ_three] <;> ring

/-- The solution is unique. -/
theorem mt_unique {O D v0 v1 v2 : E3} (h : mtDet D v0 v1 v2 ≠ 0) {t u v : ℝ}
    (huv : O + t • D = v0 + u • (v1 - v0) + v • (v2 - v0)) :
    t = mtT O D v0 v1 v2 ∧ u = mtU O D v0 v1 v2 ∧ v = mtV O D v0 v1 v2 := by
  have h0 := congrArg (fun w : E3 => w 0) huv
  have h1 := congrArg (fun w : E3 => w 1) huv
  have h2 := congrArg (fun w : E3 => w 2) huv
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul] at h0 h1 h2
  unfold mtT mtU mtV
  refine ⟨?_, ?_, ?_⟩ <;> rw [eq_div_iff h] <;>
    simp [mtDet, cross, PiLp.inner_apply, Fin.sum_univ_three]
  · linear_combination
      (-((v1 1 - v0 1) * (v2 2 - v0 2) - (v1 2 - v0 2) * (v2 1 - v0 1))) * h0 +
      (-((v1 2 - v0 2) * (v2 0 - v0 0) - (v1 0 - v0 0) * (v2 2 - v0 2))) * h1 +
      (-((v1 0 - v0 0) * (v2 1 - v0 1) - (v1 1 - v0 1) * (v2 0 - v0 0))) * h2
  · linear_combination
      (-(D 1 * (v2 2 - v0 2) - D 2 * (v2 1 - v0 1))) * h0 +
      (-(D 2 * (v2 0 - v0 0) - D 0 * (v2 2 - v0 2))) * h1 +
      (-(D 0 * (v2 1 - v0 1) - D 1 * (v2 0 - v0 0))) * h2
  · linear_combination
      (-((v1 1 - v0 1) * D 2 - (v1 2 - v0 2) * D 1)) * h0 +
      (-((v1 2 - v0 2) * D 0 - (v1 0 - v0 0) * D 2)) * h1 +
      (-((v1 0 - v0 0) * D 1 - (v1 1 - v0 1) * D 0)) * h2

/-- Correctness of the Möller–Trumbore test: when `det ≠ 0`, the ray `O + t D` (`t ≥ 0`) meets the
triangle iff `u ≥ 0`, `v ≥ 0`, `u + v ≤ 1` and `t ≥ 0`, and then it meets it at `t = mtT`. -/
theorem mt_hit_iff {O D v0 v1 v2 : E3} (h : mtDet D v0 v1 v2 ≠ 0) :
    (∃ t : ℝ, 0 ≤ t ∧ O + t • D ∈ triangle v0 v1 v2) ↔
      (0 ≤ mtU O D v0 v1 v2 ∧ 0 ≤ mtV O D v0 v1 v2 ∧ mtU O D v0 v1 v2 + mtV O D v0 v1 v2 ≤ 1 ∧
        0 ≤ mtT O D v0 v1 v2) := by
  constructor
  · rintro ⟨t, ht, hmem⟩
    obtain ⟨u, v, hu, hv, huv, heq⟩ := mem_triangle_iff.1 hmem
    obtain ⟨rfl, rfl, rfl⟩ := mt_unique h heq
    exact ⟨hu, hv, huv, ht⟩
  · rintro ⟨hu, hv, huv, ht⟩
    exact ⟨_, ht, mem_triangle_iff.2 ⟨_, _, hu, hv, huv, mt_solution h⟩⟩

/-- The hit parameter is unique when `det ≠ 0`. -/
theorem mt_hit_param {O D v0 v1 v2 : E3} (h : mtDet D v0 v1 v2 ≠ 0) {t : ℝ}
    (ht : O + t • D ∈ triangle v0 v1 v2) : t = mtT O D v0 v1 v2 := by
  obtain ⟨u, v, -, -, -, huv⟩ := mem_triangle_iff.mp ht
  exact (mt_unique h huv).1

/-- Example: `e₀ × e₁ = e₂`. -/
theorem cross_e0_e1 : cross !₂[1, 0, 0] !₂[0, 1, 0] = !₂[0, 0, 1] := by
  simp [cross]


end Rays

/-! ## Examples -/

section Examples

open Rays
open scoped RealInnerProductSpace

/-- Every ray from a point whose complementary component is bounded has a visible first hit. -/
example (S : Set E3) (hS : IsClosed S) (X d : E3) (hX : X ∉ S)
    (hB : Bornology.IsBounded (connectedComponentIn Sᶜ X)) (hd : d ≠ 0) :
    ∃ t : ℝ, 0 < t ∧ X + t • d ∈ S ∧ IsVisible ℝ S X (X + t • d) := by
  obtain ⟨t₀, ht₀, hhit⟩ := ray_meets_of_isBounded hd hX hB
  obtain ⟨t, ht, hmem, hfirst⟩ := exists_first_hit hS hX ht₀ hhit
  exact ⟨t, ht, hmem, isVisible_of_first_hit ht hfirst⟩

/-- The vertical ray from `(1/4, 1/4, -1)` meets the triangle `(0,0,0), (1,0,0), (0,1,0)`. -/
example : ∃ t : ℝ, 0 ≤ t ∧ (!₂[1/4, 1/4, -1] : E3) + t • !₂[0, 0, 1] ∈
    triangle !₂[0, 0, 0] !₂[1, 0, 0] !₂[0, 1, 0] := by
  refine ⟨1, by norm_num, ?_⟩
  rw [mem_triangle_iff]
  refine ⟨1/4, 1/4, by norm_num, by norm_num, by norm_num, ?_⟩
  ext i; fin_cases i <;> simp <;> norm_num

end Examples
