/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib
import RayTracing.Illumination

/-!
# Supporting normals and the illumination of convex bodies with few singular points

Toolkit for the illumination conjecture in `EuclideanSpace ℝ (Fin n)`, built on the covering
bridge of `RayTracing.Illumination` (its Part A: `Illumination.CoveredBy`,
`Illumination.Illuminates` and `Illumination.coveredBy_of_illuminates`), which this file imports.

Main results:
* `exists_outerNormal`: every point outside the interior of a convex set with nonempty interior
  has a nonzero outer normal (geometric Hahn–Banach plus the Riesz representation).
* `illuminates_iff`: a direction `d` illuminates a point `x` of a convex set exactly when
  `⟪u, d⟫ < 0` for every nonzero outer normal `u` at `x` (the normal-cone criterion).
* `IsSingular`, `singularSet`, `IsSmooth`: a boundary point is singular when it has two outer
  normals that are not positive multiples of each other.
* Hadwiger: `smooth_illuminated` (smooth bodies, `n + 1` fixed directions `simplexDir n`), with
  the matching lower bound `not_illuminated_of_le` (no body is illuminated by `n` directions), so
  `smooth_illumination_exact`.
* Boltyanski: `boltyanski` (at most `n` singular points: `n + 1` directions), and the sharp count
  `exists_illuminating_finset_le` (`m` singular points: `n + 1 + (m - n)` directions).
* `illuminated_of_encard_le_two_pow_sub_two`: `2 ^ n - 1` directions when there are at most
  `2 ^ n - 2` singular points (`n ≥ 2`); the weaker `illuminated_two_pow_sub_one`
  (`2 ^ n - n - 2` singular points) has a short proof with the fixed directions.
* The covering forms through the bridge: `smooth_coveredBy`, `boltyanski_coveredBy`,
  `coveredBy_two_pow_sub_one_of_le`, and others; Boltyanski's equivalence in every dimension
  (`coveredBy_iff_illuminated`), so no convex body is covered by `n` smaller homothets
  (`not_coveredBy_of_le`) and smooth bodies need exactly `n + 1` (`smooth_covering_exact`).

Hadwiger's and Boltyanski's theorems are stated as Theorems 1 and 2 of A. Kharazishvili, "Acute
triangles in the context of the illumination problem", Ann. Sofia Univ. Fac. Math. Inf. 103
(2016) 39–44, who cites V. G. Boltyanskii and I. Ts. Gokhberg, *Theorems and Problems of
Combinatorial Geometry* (Nauka, Moscow, 1965; in Russian).

No `sorry`. Unlike the other modules of this library, this one imports another module,
`RayTracing.Illumination`, besides `Mathlib`.
-/
open Set

namespace SmoothIllumination

open Illumination

variable {n : ℕ}

/-! ## Outer normals and the normal-cone criterion -/

/-- `u` is an outer normal of `K` at `x`: all of `K` lies in the closed half-space
`{y | ⟪u, y - x⟫ ≤ 0}`. -/
def IsOuterNormal (K : Set (EuclideanSpace ℝ (Fin n))) (x u : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∀ y ∈ K, inner ℝ u (y - x) ≤ 0

/-- A singular boundary point of `K`: a point of `K`, outside its interior, with two nonzero
outer normals that are not positive multiples of each other. -/
def IsSingular (K : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ K ∧ x ∉ interior K ∧ ∃ u v : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ v ≠ 0 ∧
    IsOuterNormal K x u ∧ IsOuterNormal K x v ∧ ∀ t : ℝ, 0 < t → v ≠ t • u

/-- The singular boundary points of `K`. -/
def singularSet (K : Set (EuclideanSpace ℝ (Fin n))) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | IsSingular K x}

/-- `K` is smooth: no boundary point is singular, so every boundary point has a single outer
normal direction. -/
def IsSmooth (K : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∀ x, ¬ IsSingular K x

theorem isOuterNormal_smul {K : Set (EuclideanSpace ℝ (Fin n))}
    {x u : EuclideanSpace ℝ (Fin n)} (h : IsOuterNormal K x u) {t : ℝ} (ht : 0 ≤ t) :
    IsOuterNormal K x (t • u) := by
  intro y hy
  rw [real_inner_smul_left]
  nlinarith [h y hy]

theorem inner_toDual_symm (f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)))
    (z : EuclideanSpace ℝ (Fin n)) :
    inner ℝ ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f) z = f z :=
  InnerProductSpace.toDual_symm_apply

theorem toDual_symm_ne_zero {f : StrongDual ℝ (EuclideanSpace ℝ (Fin n))} (hf : f ≠ 0) :
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm f ≠ 0 := by
  intro h
  apply hf
  ext z
  have hz := inner_toDual_symm f z
  rw [h, inner_zero_left] at hz
  exact hz.symm

/-- **Supporting normals.** A point outside the interior of a convex set with nonempty interior
has a nonzero outer normal (geometric Hahn–Banach). -/
theorem exists_outerNormal {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ interior K) :
    ∃ u, u ≠ 0 ∧ IsOuterNormal K x u := by
  obtain ⟨f, hf0, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point hK hx hKi
  refine ⟨_, toDual_symm_ne_zero hf0, fun y hy => ?_⟩
  rw [inner_toDual_symm, map_sub]
  linarith [hf y hy]

/-- If `d` does not illuminate `x ∈ K`, some nonzero outer normal at `x` makes a non-obtuse
angle with `d`: separate the open ray `x + t • d` (`t > 0`) from the interior of `K`. -/
theorem exists_outerNormal_of_not_illuminates {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) {x d : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ K) (h : ¬ Illuminates K d x) :
    ∃ u, u ≠ 0 ∧ IsOuterNormal K x u ∧ 0 ≤ inner ℝ u d := by
  let R : Set (EuclideanSpace ℝ (Fin n)) := {y | ∃ t : ℝ, 0 < t ∧ y = x + t • d}
  have hRc : Convex ℝ R := by
    rintro y ⟨s, hs, rfl⟩ z ⟨t, ht, rfl⟩ a b ha hb hab
    refine ⟨a * s + b * t, ?_, ?_⟩
    · rcases ha.eq_or_lt with ha0 | ha0
      · have hb1 : b = 1 := by linarith
        rw [← ha0, hb1]
        linarith
      · have h1 := mul_pos ha0 hs
        have h2 := mul_nonneg hb ht.le
        linarith
    · have hb' : b = 1 - a := by linarith
      subst hb'
      module
  have hdisj : Disjoint (interior K) R := by
    rw [Set.disjoint_left]
    rintro y hy ⟨t, ht, rfl⟩
    exact h ⟨t, ht, hy⟩
  have hRne : R.Nonempty := ⟨x + (1 : ℝ) • d, 1, one_pos, rfl⟩
  obtain ⟨f, c, hf0, hfK, hfR⟩ :=
    geometric_hahn_banach_of_nonempty_interior hK hRc hdisj hKi hRne
  have hray : ∀ t : ℝ, 0 < t → c ≤ f x + t * f d := by
    intro t ht
    have h1 := hfR (x + t • d) ⟨t, ht, rfl⟩
    rw [map_add, map_smul, smul_eq_mul] at h1
    exact h1
  have hxc : f x ≤ c := hfK x hx
  have hcx : c ≤ f x := by
    by_contra hlt
    rw [not_le] at hlt
    have hδ : 0 < c - f x := by linarith
    have hA : 0 < |f d| + 1 := by positivity
    set t : ℝ := (c - f x) / (2 * (|f d| + 1)) with ht
    have htpos : 0 < t := by positivity
    have h1 := hray t htpos
    have h2 : t * f d ≤ t * (|f d| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self (f d)]) htpos.le
    have h3 : t * (|f d| + 1) = (c - f x) / 2 := by
      rw [ht]
      field_simp
    linarith
  refine ⟨_, toDual_symm_ne_zero hf0, fun y hy => ?_, ?_⟩
  · rw [inner_toDual_symm, map_sub]
    linarith [hfK y hy]
  · rw [inner_toDual_symm]
    have h1 := hray 1 one_pos
    linarith

/-- A direction that illuminates `x` makes an obtuse angle with every nonzero outer normal at
`x`. -/
theorem inner_neg_of_illuminates {K : Set (EuclideanSpace ℝ (Fin n))}
    {x d u : EuclideanSpace ℝ (Fin n)} (h : Illuminates K d x) (hu : u ≠ 0)
    (hun : IsOuterNormal K x u) : inner ℝ u d < 0 := by
  obtain ⟨ε, hε, hz⟩ := h
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior _ hz
  have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hc : 0 < r / (2 * ‖u‖) := by positivity
  have hnorm : ‖(r / (2 * ‖u‖)) • u‖ = r / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc]
    field_simp
  have hyb : x + ε • d + (r / (2 * ‖u‖)) • u ∈ Metric.ball (x + ε • d) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm]
    linarith
  have h1 := hun _ (interior_subset (hball hyb))
  have h2 : x + ε • d + (r / (2 * ‖u‖)) • u - x = ε • d + (r / (2 * ‖u‖)) • u := by abel
  rw [h2, inner_add_right, real_inner_smul_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at h1
  have h3 : r / (2 * ‖u‖) * ‖u‖ ^ 2 = r * ‖u‖ / 2 := by
    field_simp
  rw [h3] at h1
  by_contra hcon
  rw [not_lt] at hcon
  have h4 := mul_nonneg hε.le hcon
  have h5 := mul_pos hr hu'
  linarith

/-- The illumination criterion, sufficient half: `d` illuminates `x ∈ K` if it makes an obtuse
angle with every nonzero outer normal at `x`. -/
theorem illuminates_of_forall_normal {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K)
    (h : ∀ u, u ≠ 0 → IsOuterNormal K x u → inner ℝ u d < 0) : Illuminates K d x := by
  by_contra hn
  obtain ⟨u, hu0, hun, hud⟩ := exists_outerNormal_of_not_illuminates hK hKi hx hn
  exact absurd (h u hu0 hun) (not_lt.2 hud)

/-- **The normal-cone criterion.** For a point `x` of a convex set with nonempty interior, `d`
illuminates `x` if and only if `⟪u, d⟫ < 0` for every nonzero outer normal `u` at `x`. -/
theorem illuminates_iff {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) :
    Illuminates K d x ↔ ∀ u, u ≠ 0 → IsOuterNormal K x u → inner ℝ u d < 0 :=
  ⟨fun h _ hu hun => inner_neg_of_illuminates h hu hun,
    illuminates_of_forall_normal hK hKi hx⟩

/-- At a point that is not singular, one nonzero outer normal `u` decides: every `d` with
`⟪u, d⟫ < 0` illuminates the point. -/
theorem illuminates_of_not_isSingular {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {x d u : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K)
    (hs : ¬ IsSingular K x) (hu : u ≠ 0) (hun : IsOuterNormal K x u)
    (hud : inner ℝ u d < 0) : Illuminates K d x := by
  by_cases hxi : x ∈ interior K
  · exact illuminates_of_mem_interior hxi d
  apply illuminates_of_forall_normal hK hKi hx
  intro v hv hvn
  have hpos : ∃ t : ℝ, 0 < t ∧ v = t • u := by
    by_contra hc
    exact hs ⟨hx, hxi, u, v, hu, hv, hun, hvn, fun t ht hvt => hc ⟨t, ht, hvt⟩⟩
  obtain ⟨t, ht, rfl⟩ := hpos
  rw [real_inner_smul_left]
  exact mul_neg_of_pos_of_neg ht hud

/-- A point of `K` is illuminated by the direction towards any interior point. -/
theorem illuminates_sub_of_mem_interior {K : Set (EuclideanSpace ℝ (Fin n))}
    {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ interior K) (x : EuclideanSpace ℝ (Fin n)) :
    Illuminates K (c - x) x :=
  ⟨1, one_pos, by simpa using hc⟩

/-! ## `n + 1` directions meeting every normal at an obtuse angle -/

/-- The `n` coordinate vectors, then minus their sum. -/
noncomputable def simplexDir (n : ℕ) (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) :=
  if h : (i : ℕ) < n then EuclideanSpace.single (⟨i, h⟩ : Fin n) (1 : ℝ)
  else -(∑ j : Fin n, EuclideanSpace.single j (1 : ℝ))

/-- Every nonzero vector makes an obtuse angle with one of the `n + 1` directions
`simplexDir n`. -/
theorem exists_simplexDir_inner_neg {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∃ i, inner ℝ u (simplexDir n i) < 0 := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have hcoord : ∀ j : Fin n, 0 ≤ u j := by
    intro j
    have h1 := hcon (Fin.castSucc j)
    simpa [simplexDir, EuclideanSpace.inner_single_right] using h1
  have hsum : ∑ j, u j ≤ 0 := by
    have h1 := hcon (Fin.last n)
    simpa [simplexDir, inner_sum, EuclideanSpace.inner_single_right] using h1
  have h0 : ∑ j, u j = 0 := le_antisymm hsum (Finset.sum_nonneg fun j _ => hcoord j)
  apply hu
  ext j
  have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hcoord j)).1 h0 j (Finset.mem_univ j)
  simp [hj]

/-! ## Counting directions -/

/-- A finite set of at most `N` vectors is the image of some `Fin N`-family. -/
theorem exists_fin_of_finset {D : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ}
    (hN : D.card ≤ N) : ∃ d : Fin N → EuclideanSpace ℝ (Fin n), ∀ a ∈ D, ∃ i, d i = a := by
  classical
  refine ⟨fun i => if h : (i : ℕ) < D.card then (D.equivFin.symm ⟨i, h⟩ : _) else 0, ?_⟩
  intro a ha
  refine ⟨Fin.castLE hN (D.equivFin ⟨a, ha⟩), ?_⟩
  have hlt : ((Fin.castLE hN (D.equivFin ⟨a, ha⟩) : Fin N) : ℕ) < D.card := by
    simp
  simp only [dif_pos hlt]
  simp

/-- **Few singular points.** A convex set with nonempty interior and at most `m` singular
boundary points has every point illuminated by one of at most `n + 1 + m` directions. -/
theorem exists_illuminating_finset {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {m : ℕ} (hS : (singularSet K).encard ≤ m) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin n)), D.card ≤ n + 1 + m ∧
      ∀ x ∈ K, ∃ d ∈ D, Illuminates K d x := by
  classical
  have hfin : (singularSet K).Finite := Set.finite_of_encard_le_coe hS
  obtain ⟨c, hc⟩ := hKi
  have hT : hfin.toFinset.card ≤ m := by
    rw [hfin.encard_eq_coe_toFinset_card] at hS
    exact_mod_cast hS
  refine ⟨Finset.univ.image (simplexDir n) ∪ hfin.toFinset.image (fun s => c - s), ?_, ?_⟩
  · calc (Finset.univ.image (simplexDir n) ∪ hfin.toFinset.image (fun s => c - s)).card
        ≤ (Finset.univ.image (simplexDir n)).card
          + (hfin.toFinset.image (fun s => c - s)).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin (n + 1))).card + hfin.toFinset.card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ n + 1 + m := by
          rw [Finset.card_univ, Fintype.card_fin]
          omega
  · intro x hx
    by_cases hxs : IsSingular K x
    · refine ⟨c - x, Finset.mem_union_right _ (Finset.mem_image.2 ⟨x, ?_, rfl⟩),
        illuminates_sub_of_mem_interior hc x⟩
      rw [Set.Finite.mem_toFinset]
      exact hxs
    · by_cases hxi : x ∈ interior K
      · exact ⟨simplexDir n 0, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)), illuminates_of_mem_interior hxi _⟩
      · obtain ⟨u, hu0, hun⟩ := exists_outerNormal hK ⟨c, hc⟩ hxi
        obtain ⟨i, hi⟩ := exists_simplexDir_inner_neg hu0
        exact ⟨simplexDir n i, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)),
          illuminates_of_not_isSingular hK ⟨c, hc⟩ hx hxs hu0 hun hi⟩

/-- A convex set with nonempty interior and at most `m` singular boundary points is
illuminated by any `N ≥ n + 1 + m` directions (suitably chosen). -/
theorem exists_illuminating_fin {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {m N : ℕ} (hS : (singularSet K).encard ≤ m)
    (hN : n + 1 + m ≤ N) :
    ∃ d : Fin N → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x := by
  obtain ⟨D, hD, hill⟩ := exists_illuminating_finset hK hKi hS
  obtain ⟨d, hd⟩ := exists_fin_of_finset (hD.trans hN)
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨δ, hδ, hxδ⟩ := hill x hx
  obtain ⟨i, rfl⟩ := hd δ hδ
  exact ⟨i, hxδ⟩

theorem singularSet_eq_empty {K : Set (EuclideanSpace ℝ (Fin n))} (h : IsSmooth K) :
    singularSet K = ∅ :=
  Set.eq_empty_iff_forall_notMem.2 fun x hx => h x hx

/-- **Smooth bodies** are illuminated by `n + 1` directions. -/
theorem smooth_illuminated {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) (h : IsSmooth K) :
    ∃ d : Fin (n + 1) → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x :=
  exists_illuminating_fin hK hKi (m := 0) (by simp [singularSet_eq_empty h]) (by omega)

theorem add_two_le_two_pow {n : ℕ} (hn : 2 ≤ n) : n + 2 ≤ 2 ^ n := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ]
    omega

/-- **`2 ^ n - 1` directions** illuminate a convex body in dimension `n ≥ 2` with at most
`2 ^ n - n - 2` singular boundary points. -/
theorem illuminated_two_pow_sub_one {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hn : 2 ≤ n)
    (hS : (singularSet K).encard ≤ ((2 ^ n - n - 2 : ℕ) : ℕ∞)) :
    ∃ d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x :=
  exists_illuminating_fin hK hKi hS (by have := add_two_le_two_pow hn; omega)

/-! ## Boltyanski: at most `n` singular points need no extra direction -/

/-- The directions that illuminate a point form an open set. -/
theorem isOpen_setOf_illuminates (K : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : IsOpen {d | Illuminates K d x} := by
  rw [isOpen_iff_mem_nhds]
  rintro d ⟨ε, hε, hd⟩
  have hc : Continuous (fun d' : EuclideanSpace ℝ (Fin n) => x + ε • d') := by fun_prop
  filter_upwards [hc.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hd)] with d' hd'
  exact ⟨ε, hε, hd'⟩

/-- In `ℝⁿ`, `n` nonempty open sets contain `n` linearly independent vectors, one in each. -/
theorem exists_linearIndependent_mem (O : Fin n → Set (EuclideanSpace ℝ (Fin n)))
    (hO : ∀ j, IsOpen (O j)) (hne : ∀ j, (O j).Nonempty) :
    ∃ d : Fin n → EuclideanSpace ℝ (Fin n), (∀ j, d j ∈ O j) ∧ LinearIndependent ℝ d := by
  have key : ∀ k (hk : k ≤ n), ∃ d : Fin k → EuclideanSpace ℝ (Fin n),
      (∀ j, d j ∈ O (Fin.castLE hk j)) ∧ LinearIndependent ℝ d := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j => j.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      intro hk
      obtain ⟨d, hdO, hd⟩ := ih (Nat.le_of_succ_le hk)
      have hVtop : Submodule.span ℝ (Set.range d) ≠ ⊤ := by
        intro htop
        have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range d)) ≤ Fintype.card (Fin k) :=
          finrank_range_le_card (R := ℝ) d
        rw [htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
        omega
      have hOV : ¬ (O ⟨k, hk⟩ ⊆
          (Submodule.span ℝ (Set.range d) : Set (EuclideanSpace ℝ (Fin n)))) := by
        intro hsub
        apply hVtop
        apply Submodule.eq_top_of_nonempty_interior'
        obtain ⟨p, hp⟩ := hne ⟨k, hk⟩
        exact ⟨p, interior_maximal hsub (hO _) hp⟩
      obtain ⟨v, hvO, hvV⟩ := Set.not_subset.1 hOV
      refine ⟨Fin.snoc d v, fun j => ?_, hd.finSnoc hvV⟩
      induction j using Fin.lastCases with
      | last =>
        have h1 : Fin.castLE hk (Fin.last k) = ⟨k, hk⟩ := Fin.ext (by simp)
        rw [Fin.snoc_last, h1]
        exact hvO
      | cast i =>
        have h1 : Fin.castLE hk (Fin.castSucc i) = Fin.castLE (Nat.le_of_succ_le hk) i :=
          Fin.ext (by simp)
        rw [Fin.snoc_castSucc, h1]
        exact hdO i
  obtain ⟨d, hdO, hd⟩ := key n le_rfl
  refine ⟨d, fun j => ?_, hd⟩
  have h1 : Fin.castLE (le_refl n) j = j := Fin.ext (by simp)
  have h2 := hdO j
  rwa [h1] at h2

/-- `n` vectors followed by minus their sum. -/
noncomputable def extDir (d : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) :
    EuclideanSpace ℝ (Fin n) :=
  if h : (i : ℕ) < n then d ⟨i, h⟩ else -(∑ j, d j)

theorem extDir_castSucc (d : Fin n → EuclideanSpace ℝ (Fin n)) (j : Fin n) :
    extDir d (Fin.castSucc j) = d j := by
  simp [extDir]

/-- A basis of `ℝⁿ` followed by minus its sum: every nonzero vector makes an obtuse angle with one
of these `n + 1` vectors. -/
theorem exists_extDir_inner_neg {d : Fin n → EuclideanSpace ℝ (Fin n)}
    (hd : LinearIndependent ℝ d) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∃ i, inner ℝ u (extDir d i) < 0 := by
  by_contra hcon
  simp only [not_exists, not_lt] at hcon
  have h1 : ∀ j : Fin n, 0 ≤ inner ℝ u (d j) := by
    intro j
    have h := hcon (Fin.castSucc j)
    rwa [extDir_castSucc] at h
  have h2 : ∑ j, inner ℝ u (d j) ≤ 0 := by
    have h := hcon (Fin.last n)
    simp only [extDir, Fin.val_last, lt_self_iff_false, dite_false, inner_neg_right,
      inner_sum] at h
    linarith
  have h0 : ∀ j, inner ℝ u (d j) = 0 := by
    have hs : ∑ j, inner ℝ u (d j) = 0 := le_antisymm h2 (Finset.sum_nonneg fun j _ => h1 j)
    intro j
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => h1 j)).1 hs j (Finset.mem_univ j)
  have htop : Submodule.span ℝ (Set.range d) = ⊤ :=
    hd.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  have hle : Submodule.span ℝ (Set.range d) ≤ (Submodule.span ℝ {u})ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.2 (h0 j)
  have hu' : u ∈ (Submodule.span ℝ {u})ᗮ := hle (htop ▸ Submodule.mem_top)
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hu'
  exact hu hu'

/-- **Boltyanski's construction.** For any `k ≤ n` points `t j` of a convex set with nonempty
interior, `n + 1` directions illuminate those points and every point of `K` that is not
singular: pick a basis with one vector illuminating each `t j`, then add minus its sum. -/
theorem exists_illuminating_of_le {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {k : ℕ} (hk : k ≤ n) (t : Fin k → EuclideanSpace ℝ (Fin n)) :
    ∃ e : Fin (n + 1) → EuclideanSpace ℝ (Fin n),
      (∀ x ∈ K, ¬ IsSingular K x → ∃ i, Illuminates K (e i) x) ∧
      ∀ j, ∃ i, Illuminates K (e i) (t j) := by
  obtain ⟨c, hc⟩ := hKi
  let O : Fin n → Set (EuclideanSpace ℝ (Fin n)) := fun j =>
    if h : (j : ℕ) < k then {d | Illuminates K d (t ⟨j, h⟩)} else univ
  have hO : ∀ j, IsOpen (O j) := by
    intro j
    by_cases h : (j : ℕ) < k
    · simp only [O, dif_pos h]
      exact isOpen_setOf_illuminates K _
    · simp only [O, dif_neg h]
      exact isOpen_univ
  have hne : ∀ j, (O j).Nonempty := by
    intro j
    by_cases h : (j : ℕ) < k
    · simp only [O, dif_pos h]
      exact ⟨c - t ⟨j, h⟩, illuminates_sub_of_mem_interior hc _⟩
    · simp only [O, dif_neg h]
      exact univ_nonempty
  obtain ⟨d, hdO, hd⟩ := exists_linearIndependent_mem O hO hne
  refine ⟨extDir d, fun x hx hxs => ?_, fun j => ?_⟩
  · by_cases hxi : x ∈ interior K
    · exact ⟨0, illuminates_of_mem_interior hxi _⟩
    obtain ⟨u, hu0, hun⟩ := exists_outerNormal hK ⟨c, hc⟩ hxi
    obtain ⟨i, hi⟩ := exists_extDir_inner_neg hd hu0
    exact ⟨i, illuminates_of_not_isSingular hK ⟨c, hc⟩ hx hxs hu0 hun hi⟩
  · refine ⟨Fin.castSucc (Fin.castLE hk j), ?_⟩
    rw [extDir_castSucc]
    have h3 : ((Fin.castLE hk j : Fin n) : ℕ) < k := by simp
    have h2 := hdO (Fin.castLE hk j)
    simp only [O, dif_pos h3] at h2
    have h4 : (⟨((Fin.castLE hk j : Fin n) : ℕ), h3⟩ : Fin k) = j := Fin.ext (by simp)
    rw [h4] at h2
    exact h2

/-- A finite set of illuminating directions, listed as a `Fin N`-family. -/
theorem exists_fin_of_illuminating_finset {K : Set (EuclideanSpace ℝ (Fin n))}
    {D : Finset (EuclideanSpace ℝ (Fin n))} {N : ℕ} (hD : D.card ≤ N)
    (hill : ∀ x ∈ K, ∃ d ∈ D, Illuminates K d x) :
    ∃ d : Fin N → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x := by
  obtain ⟨d, hd⟩ := exists_fin_of_finset hD
  refine ⟨d, fun x hx => ?_⟩
  obtain ⟨δ, hδ, hxδ⟩ := hill x hx
  obtain ⟨i, rfl⟩ := hd δ hδ
  exact ⟨i, hxδ⟩

/-- **Few singular points, sharp form.** A convex set with nonempty interior and at most `m`
singular boundary points is illuminated by at most `n + 1 + (m - n)` directions: `n + 1` when
`m ≤ n` (Boltyanski), `m + 1` when `m ≥ n`. -/
theorem exists_illuminating_finset_le {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {m : ℕ} (hS : (singularSet K).encard ≤ m) :
    ∃ D : Finset (EuclideanSpace ℝ (Fin n)), D.card ≤ n + 1 + (m - n) ∧
      ∀ x ∈ K, ∃ d ∈ D, Illuminates K d x := by
  classical
  have hfin : (singularSet K).Finite := Set.finite_of_encard_le_coe hS
  obtain ⟨c, hc⟩ := hKi
  have hT : hfin.toFinset.card ≤ m := by
    rw [hfin.encard_eq_coe_toFinset_card] at hS
    exact_mod_cast hS
  set T := hfin.toFinset with hT_def
  let s : Fin T.card → EuclideanSpace ℝ (Fin n) := fun i => (T.equivFin.symm i : _)
  have hs : ∀ x, IsSingular K x → ∃ i, s i = x := by
    intro x hx
    have hxT : x ∈ T := by
      rw [hT_def, Set.Finite.mem_toFinset]
      exact hx
    exact ⟨T.equivFin ⟨x, hxT⟩, by simp [s]⟩
  obtain ⟨e, he, het⟩ := exists_illuminating_of_le hK ⟨c, hc⟩ (min_le_right T.card n)
    (fun j => s (Fin.castLE (min_le_left T.card n) j))
  let r : Fin (T.card - n) → EuclideanSpace ℝ (Fin n) := fun i =>
    c - s ⟨n + i, by have := i.isLt; omega⟩
  refine ⟨Finset.univ.image e ∪ Finset.univ.image r, ?_, ?_⟩
  · calc (Finset.univ.image e ∪ Finset.univ.image r).card
        ≤ (Finset.univ.image e).card + (Finset.univ.image r).card := Finset.card_union_le _ _
      _ ≤ (Finset.univ : Finset (Fin (n + 1))).card
          + (Finset.univ : Finset (Fin (T.card - n))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
      _ ≤ n + 1 + (m - n) := by
          simp only [Finset.card_univ, Fintype.card_fin]
          omega
  · intro x hx
    by_cases hxs : IsSingular K x
    · obtain ⟨i, rfl⟩ := hs x hxs
      by_cases hin : (i : ℕ) < n
      · obtain ⟨i', hi'⟩ := het ⟨i, lt_min i.isLt hin⟩
        refine ⟨e i', Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        have h1 : Fin.castLE (min_le_left T.card n) ⟨(i : ℕ), lt_min i.isLt hin⟩ = i :=
          Fin.ext rfl
        rw [h1] at hi'
        exact hi'
      · have hlt : (i : ℕ) - n < T.card - n := by have := i.isLt; omega
        refine ⟨r ⟨(i : ℕ) - n, hlt⟩, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)), ?_⟩
        have h1 : r ⟨(i : ℕ) - n, hlt⟩ = c - s i := by
          simp only [r]
          congr 2
          apply Fin.ext
          simp only []
          omega
        rw [h1]
        exact illuminates_sub_of_mem_interior hc _
    · obtain ⟨i, hi⟩ := he x hx hxs
      exact ⟨e i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)), hi⟩

/-- **Boltyanski's theorem.** A convex set with nonempty interior and at most `n` singular
boundary points is illuminated by `n + 1` directions. -/
theorem boltyanski {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) (hS : (singularSet K).encard ≤ n) :
    ∃ d : Fin (n + 1) → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x := by
  obtain ⟨D, hD, hill⟩ := exists_illuminating_finset_le hK hKi hS
  exact exists_fin_of_illuminating_finset (hD.trans (by omega)) hill

/-- **`2 ^ n - 1` directions** illuminate a convex body in dimension `n ≥ 2` with at most
`2 ^ n - 2` singular boundary points. -/
theorem illuminated_of_encard_le_two_pow_sub_two {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (hn : 2 ≤ n)
    (hS : (singularSet K).encard ≤ ((2 ^ n - 2 : ℕ) : ℕ∞)) :
    ∃ d : Fin (2 ^ n - 1) → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x := by
  obtain ⟨D, hD, hill⟩ := exists_illuminating_finset_le hK hKi hS
  have h2 := add_two_le_two_pow hn
  exact exists_fin_of_illuminating_finset (hD.trans (by omega)) hill

/-! ## At least `n + 1` directions are needed -/

/-- Directions that illuminate every point of a nonempty compact set make an obtuse angle with
every nonzero vector `u`: look at a point of `K` where `⟪u, ·⟫` is largest. -/
theorem exists_inner_neg_of_illuminating {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hKne : K.Nonempty) {m : ℕ} {d : Fin m → EuclideanSpace ℝ (Fin n)}
    (hd : ∀ x ∈ K, ∃ i, Illuminates K (d i) x) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    ∃ i, inner ℝ u (d i) < 0 := by
  have hc : Continuous (fun y : EuclideanSpace ℝ (Fin n) => inner ℝ u y) :=
    continuous_const.inner continuous_id
  obtain ⟨x, hx, hmax⟩ := hKc.exists_isMaxOn hKne hc.continuousOn
  obtain ⟨i, hi⟩ := hd x hx
  refine ⟨i, inner_neg_of_illuminates hi hu fun y hy => ?_⟩
  rw [inner_sub_right]
  have h := isMaxOn_iff.1 hmax y hy
  linarith

/-- At most `n` vectors in `ℝⁿ` (`n ≥ 1`): some nonzero vector makes a non-obtuse angle with each
of them. -/
theorem exists_inner_nonneg_of_le {m : ℕ} (hm : m ≤ n) (hn : 0 < n)
    (d : Fin m → EuclideanSpace ℝ (Fin n)) :
    ∃ u : EuclideanSpace ℝ (Fin n), u ≠ 0 ∧ ∀ i, 0 ≤ inner ℝ u (d i) := by
  classical
  by_cases htop : Submodule.span ℝ (Set.range d) = ⊤
  · have hcard : Fintype.card (Fin m) = Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
      have h1 : Module.finrank ℝ (Submodule.span ℝ (Set.range d)) ≤ Fintype.card (Fin m) :=
        finrank_range_le_card (R := ℝ) d
      rw [htop, finrank_top, finrank_euclideanSpace_fin, Fintype.card_fin] at h1
      rw [Fintype.card_fin, finrank_euclideanSpace_fin]
      omega
    have hli : LinearIndependent ℝ d :=
      linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge hcard
    have : Nonempty (Fin m) := ⟨⟨0, by
      rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
      omega⟩⟩
    let b := basisOfLinearIndependentOfCardEqFinrank hli hcard
    let g : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := LinearMap.toContinuousLinearMap b.sumCoords
    have hg : ∀ i, g (d i) = 1 := by
      intro i
      have h1 : b i = d i := by simp [b]
      rw [← h1]
      simp only [g, LinearMap.coe_toContinuousLinearMap']
      exact b.sumCoords_self_apply i
    obtain ⟨i0⟩ := ‹Nonempty (Fin m)›
    refine ⟨(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm g,
      toDual_symm_ne_zero ?_, fun i => ?_⟩
    · intro h0
      have h1 := hg i0
      rw [h0] at h1
      simp at h1
    · rw [inner_toDual_symm, hg]
      exact zero_le_one
  · have hne : (Submodule.span ℝ (Set.range d))ᗮ ≠ ⊥ := by
      rwa [Ne, Submodule.orthogonal_eq_bot_iff]
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).1 hne
    refine ⟨u, hu0, fun i => ?_⟩
    have h1 := (Submodule.mem_orthogonal' _ _).1 hu (d i) (Submodule.subset_span ⟨i, rfl⟩)
    rw [h1]

/-- **At least `n + 1` directions.** No `m ≤ n` directions illuminate a compact set with nonempty
interior in `ℝⁿ`. -/
theorem not_illuminated_of_le {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) {m : ℕ} (hm : m ≤ n) (d : Fin m → EuclideanSpace ℝ (Fin n)) :
    ¬ ∀ x ∈ K, ∃ i, Illuminates K (d i) x := by
  intro hd
  have hKne : K.Nonempty := hKi.mono interior_subset
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hm0 : m = 0 := by omega
    subst hm0
    obtain ⟨x, hx⟩ := hKne
    obtain ⟨i, -⟩ := hd x hx
    exact i.elim0
  · obtain ⟨u, hu0, hu⟩ := exists_inner_nonneg_of_le hm hn d
    obtain ⟨i, hi⟩ := exists_inner_neg_of_illuminating hKc hKne hd hu0
    exact absurd (hu i) (not_le.2 hi)

/-- **Smooth bodies need exactly `n + 1` directions** (Hadwiger, with the lower bound valid for
every convex body). -/
theorem smooth_illumination_exact {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (h : IsSmooth K) :
    (∃ d : Fin (n + 1) → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x) ∧
      ∀ m ≤ n, ∀ d : Fin m → EuclideanSpace ℝ (Fin n), ¬ ∀ x ∈ K, ∃ i, Illuminates K (d i) x :=
  ⟨smooth_illuminated hK hKi h, fun _ hm d => not_illuminated_of_le hKc hKi hm d⟩

/-! ## Covering by smaller homothets -/

theorem coveredBy_of_encard_singularSet_le {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hK : Convex ℝ K) (hKi : (interior K).Nonempty) {m : ℕ}
    (hS : (singularSet K).encard ≤ m) : CoveredBy K (n + 1 + m) := by
  obtain ⟨d, hd⟩ := exists_illuminating_fin hK hKi hS le_rfl
  exact coveredBy_of_illuminates hKc hK hKi d hd

/-- Smooth convex bodies are covered by `n + 1` smaller homothetic copies. -/
theorem smooth_coveredBy {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (h : IsSmooth K) :
    CoveredBy K (n + 1) := by
  obtain ⟨d, hd⟩ := smooth_illuminated hK hKi h
  exact coveredBy_of_illuminates hKc hK hKi d hd

/-- Convex bodies with at most `2 ^ n - n - 2` singular boundary points (`n ≥ 2`) are covered by
`2 ^ n - 1` smaller homothetic copies. -/
theorem coveredBy_two_pow_sub_one {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (hn : 2 ≤ n)
    (hS : (singularSet K).encard ≤ ((2 ^ n - n - 2 : ℕ) : ℕ∞)) :
    CoveredBy K (2 ^ n - 1) := by
  obtain ⟨d, hd⟩ := illuminated_two_pow_sub_one hK hKi hn hS
  exact coveredBy_of_illuminates hKc hK hKi d hd

/-- Bodies with at most `n` singular boundary points are covered by `n + 1` smaller homothetic
copies (Boltyanski). -/
theorem boltyanski_coveredBy {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (hS : (singularSet K).encard ≤ n) :
    CoveredBy K (n + 1) := by
  obtain ⟨d, hd⟩ := boltyanski hK hKi hS
  exact coveredBy_of_illuminates hKc hK hKi d hd

/-- Convex bodies with at most `2 ^ n - 2` singular boundary points (`n ≥ 2`) are covered by
`2 ^ n - 1` smaller homothetic copies. -/
theorem coveredBy_two_pow_sub_one_of_le {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (hn : 2 ≤ n)
    (hS : (singularSet K).encard ≤ ((2 ^ n - 2 : ℕ) : ℕ∞)) :
    CoveredBy K (2 ^ n - 1) := by
  obtain ⟨d, hd⟩ := illuminated_of_encard_le_two_pow_sub_two hK hKi hn hS
  exact coveredBy_of_illuminates hKc hK hKi d hd

/-- The other half of Boltyanski's equivalence: if `m` smaller homothets `s i • K + v i` cover `K`,
the `m` directions `(1 - s i) • c - v i` (for an interior point `c`) illuminate `K`. -/
theorem exists_illuminating_of_coveredBy {K : Set (EuclideanSpace ℝ (Fin n))} (hK : Convex ℝ K)
    (hKi : (interior K).Nonempty) {m : ℕ} (h : CoveredBy K m) :
    ∃ d : Fin m → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x := by
  obtain ⟨c, hc⟩ := hKi
  obtain ⟨s, v, hs, hcov⟩ := h
  refine ⟨fun i => (1 - s i) • c - v i, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hcov hx)
  obtain ⟨y, hy, rfl⟩ := hi
  refine ⟨i, 1, one_pos, ?_⟩
  have h1 : s i • y + v i + (1 : ℝ) • ((1 - s i) • c - v i) = s i • y + (1 - s i) • c := by
    module
  rw [h1]
  exact hK.combo_self_interior_mem_interior hy hc (hs i).1.le (by linarith [(hs i).2]) (by ring)

/-- **Boltyanski's equivalence** in every dimension: a compact convex set with nonempty interior
is covered by `m` smaller homothetic copies exactly when `m` directions illuminate it. -/
theorem coveredBy_iff_illuminated {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) {m : ℕ} :
    CoveredBy K m ↔
      ∃ d : Fin m → EuclideanSpace ℝ (Fin n), ∀ x ∈ K, ∃ i, Illuminates K (d i) x :=
  ⟨exists_illuminating_of_coveredBy hK hKi, fun ⟨d, hd⟩ => coveredBy_of_illuminates hKc hK hKi d hd⟩

/-- No convex body in `ℝⁿ` is covered by `n` (or fewer) smaller homothetic copies of itself. -/
theorem not_coveredBy_of_le {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) {m : ℕ} (hm : m ≤ n) : ¬ CoveredBy K m := by
  intro h
  obtain ⟨d, hd⟩ := exists_illuminating_of_coveredBy hK hKi h
  exact not_illuminated_of_le hKc hKi hm d hd

/-- Smooth convex bodies: `n + 1` smaller homothets cover, `n` do not. -/
theorem smooth_covering_exact {K : Set (EuclideanSpace ℝ (Fin n))} (hKc : IsCompact K)
    (hK : Convex ℝ K) (hKi : (interior K).Nonempty) (h : IsSmooth K) :
    CoveredBy K (n + 1) ∧ ¬ CoveredBy K n :=
  ⟨smooth_coveredBy hKc hK hKi h, not_coveredBy_of_le hKc hK hKi le_rfl⟩

end SmoothIllumination
