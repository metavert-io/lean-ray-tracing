/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib

/-!
# Discrepancy: Schmidt's lower bound in the unit square (Halász's proof), on a dyadic grid

Toolkit for low-discrepancy sampling (built for mo-332167).
Companion: `Halton.lean` (radical inverse, Halton/van der Corput upper bounds).

Headline: `schmidt_anchored`. Among any `N ≥ 1` points of the plane, some anchored box `[0, x] × [0, y]`
with `0 < x, y < 1` has counting discrepancy `|#points in box − N x y| ≥ (log₂ N + 3)/3072`
(W. M. Schmidt 1972; the proof is Halász's 1981 Riesz-product argument). Together with the Hammersley set
(`Halton.halton_discrepancy`, `s = 1`) this gives the order `log N / N` of the best rectangle discrepancy
of `N` points in `[0, 1]²` (`proofs/mo_332167.lean`).

Method, all finite sums (no integrals): choose `n` with `2N ≤ 2^n ≤ 4N` (`pow_bracket`). Cells `i, j < 2^(n+1)`
with midpoints `u n i = (2i+1)/2^(n+2)`. `D p n i j` = #points in `[0, u i] × [0, u j]` minus `N · u i · u j`.
Level `k ≤ n` dyadic rectangles have size `2^-k × 2^-(n-k)`; cell `(i, j)` lies in the level-`k` rectangle with
indices `(i / 2^(n+1-k), j / 2^(k+1))`. `hs c i` is the Haar sign (bit `c` of `i`). The test function `f k` is
`-(Haar product)` on unoccupied level-`k` rectangles and `0` on occupied ones; `F S = ∏_{k ∈ S} f k`; the Riesz
product is `Phi = ∏_k (1 + f k / 4) ≥ 0` with grid sum `4^(n+1)` (`gsum_Phi`). On a block of
`2^(n - max S + 1) × 2^(min S + 1)` cells, `F S` is a corner constant times one Haar product (`F_block`); a block
where it is nonzero is empty (`F_corner_ne_zero`), and against an empty block's Haar product the discrepancy sums
to `-N · (…)(…)` (`block_D_haar`), because the midpoint rule is exact for `x` and the counting part
factorizes. Hence `gsum (D f_k) = N/4 · #empty` (`gsum_D_f`, `nEmpty_ge`), `|gsum (D F_S)| ≤ N 2^n/4 · 2^-(spread)`
(`gsum_D_F_le`), and a powerset estimate (`comb_bound`) gives `gsum (D (Phi − 1)) ≥ (n+1) N 2^n/96`
(`T_lower`), while `|D| < m` everywhere would give `< 2 · 4^(n+1) m` (`T_upper`): `exists_big_D`.

Reusable pieces: `sum_range_mul'` (block splitting of `range (m * L)`), `gsum_blocks`, the one-dimensional
Haar block sums `hs_sum_zero`, `hs_sum_u`, `hs_sum_ind`, `hs_const`, `div_block`, `prod_expand`
(`∏ (1 + γ g k) = ∑_S γ^|S| ∏_S g`), `comb_bound`. `import Mathlib` only; no `sorry`. The same argument, with the
same lemma names, is part A of `proofs/mo_332167.lean`.
-/

open Finset

namespace Discrepancy

/-! ## Definitions -/

/-- Midpoint of cell `i` at resolution `2^(n+1)`: `(2i+1)/2^(n+2)`. -/
noncomputable def u (n i : ℕ) : ℝ := (2 * (i : ℝ) + 1) / 2 ^ (n + 2)

/-- Haar sign read off bit `c` of `i`: `+1` on the left half of each block of `2^(c+1)` cells,
`-1` on the right half. -/
noncomputable def hs (c i : ℕ) : ℝ := if (i / 2 ^ c) % 2 = 0 then 1 else -1

/-- The level-`k` dyadic rectangle with indices `(a, b)`, of size `2^-k × 2^-(n-k)`, contains a point. -/
def occ {N : ℕ} (p : Fin N → ℝ × ℝ) (n k a b : ℕ) : Prop :=
  ∃ t, (a : ℝ) / 2 ^ k ≤ (p t).1 ∧ (p t).1 < ((a : ℝ) + 1) / 2 ^ k ∧
    (b : ℝ) / 2 ^ (n - k) ≤ (p t).2 ∧ (p t).2 < ((b : ℝ) + 1) / 2 ^ (n - k)

open Classical in
/-- The level-`k` test function at cell `(i, j)`. -/
noncomputable def f {N : ℕ} (p : Fin N → ℝ × ℝ) (n k i j : ℕ) : ℝ :=
  if occ p n k (i / 2 ^ (n + 1 - k)) (j / 2 ^ (k + 1)) then 0 else -(hs (n - k) i * hs k j)

open Classical in
/-- Counting discrepancy of the anchored closed box `[0, u i] × [0, u j]` (points with nonnegative
coordinates are the relevant case). -/
noncomputable def D {N : ℕ} (p : Fin N → ℝ × ℝ) (n i j : ℕ) : ℝ :=
  ((univ.filter (fun t => (p t).1 ≤ u n i ∧ (p t).2 ≤ u n j)).card : ℝ) - N * (u n i * u n j)

/-- Product of the test functions over the levels in `S`. -/
noncomputable def F {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (i j : ℕ) : ℝ :=
  ∏ k ∈ S, f p n k i j

/-- The Riesz product `∏_{k ≤ n} (1 + f k / 4)`. -/
noncomputable def Phi {N : ℕ} (p : Fin N → ℝ × ℝ) (n i j : ℕ) : ℝ :=
  ∏ k ∈ range (n + 1), (1 + (1 / 4 : ℝ) * f p n k i j)

/-- Sum over the `2^(n+1) × 2^(n+1)` grid. -/
noncomputable def gsum (n : ℕ) (g : ℕ → ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (2 ^ (n + 1)), ∑ j ∈ range (2 ^ (n + 1)), g i j

/-- `2^-(max S - min S)` (and `1` for the empty set). -/
noncomputable def spreadW (S : Finset ℕ) : ℝ :=
  if h : S.Nonempty then (1 / 2 : ℝ) ^ (S.max' h - S.min' h) else 1

open Classical in
/-- Number of unoccupied level-`k` rectangles. -/
noncomputable def nEmpty {N : ℕ} (p : Fin N → ℝ × ℝ) (n k : ℕ) : ℕ :=
  ((range (2 ^ k) ×ˢ range (2 ^ (n - k))).filter (fun ab => ¬ occ p n k ab.1 ab.2)).card

/-! ## One-dimensional block sums -/

theorem sum_range_mul' (m L : ℕ) (g : ℕ → ℝ) :
    ∑ i ∈ range (m * L), g i = ∑ α ∈ range m, ∑ r ∈ range L, g (α * L + r) := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ih]

theorem hs_corner (c α : ℕ) : hs c (α * 2 ^ (c + 1)) = 1 := by
  unfold hs
  rw [pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm,
    Nat.mul_div_cancel _ (by positivity)]
  simp

theorem hs_sq (c i : ℕ) : hs c i * hs c i = 1 := by
  unfold hs
  split_ifs <;> norm_num

theorem hs_sum_zero (c α : ℕ) : ∑ r ∈ range (2 ^ (c + 1)), hs c (α * 2 ^ (c + 1) + r) = 0 := by
  have hp : 0 < 2 ^ c := by positivity
  have hdiv (t r : ℕ) (hr : r < 2 ^ c) :
      (t * 2 ^ c + r) / 2 ^ c = t := by
    rw [Nat.mul_comm t (2 ^ c), Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
  have hleft (r : ℕ) (hr : r < 2 ^ c) :
      hs c (α * 2 ^ (c + 1) + r) = 1 := by
    have he : α * 2 ^ (c + 1) + r = (α * 2) * 2 ^ c + r := by
      rw [pow_succ]
      ring
    simp [hs, he, hdiv _ _ hr]
  have hright (r : ℕ) (hr : r < 2 ^ c) :
      hs c (α * 2 ^ (c + 1) + (2 ^ c + r)) = -1 := by
    have he : α * 2 ^ (c + 1) + (2 ^ c + r) = (α * 2 + 1) * 2 ^ c + r := by
      rw [pow_succ]
      ring
    simp [hs, he, hdiv _ _ hr, Nat.add_mod]
  have hlen : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by
    rw [pow_succ]
    omega
  calc
    _ = ∑ r ∈ range (2 ^ c + 2 ^ c), hs c (α * 2 ^ (c + 1) + r) := by
      rw [← hlen]
    _ = (∑ r ∈ range (2 ^ c), (1 : ℝ)) + ∑ r ∈ range (2 ^ c), (-1 : ℝ) := by
      rw [Finset.sum_range_add]
      congr 1
      · apply Finset.sum_congr rfl
        intro r hr
        exact hleft r (Finset.mem_range.mp hr)
      · apply Finset.sum_congr rfl
        intro r hr
        exact hright r (Finset.mem_range.mp hr)
    _ = 0 := by simp

theorem hs_sum_u (n c α : ℕ) :
    ∑ r ∈ range (2 ^ (c + 1)), u n (α * 2 ^ (c + 1) + r) * hs c (α * 2 ^ (c + 1) + r)
      = -((2 : ℝ) ^ (c + 1)) ^ 2 / 2 ^ (n + 3) := by
  have hp : 0 < 2 ^ c := by positivity
  have hl (r : ℕ) (hr : r < 2 ^ c) :
      hs c (α * 2 ^ (c + 1) + r) = 1 := by
    have he : α * 2 ^ (c + 1) + r = r + (α * 2) * 2 ^ c := by
      rw [pow_succ]
      ring
    rw [hs, he, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr]
    simp
  have hr (r : ℕ) (hr : r < 2 ^ c) :
      hs c (α * 2 ^ (c + 1) + (2 ^ c + r)) = -1 := by
    have he : α * 2 ^ (c + 1) + (2 ^ c + r) = r + (α * 2 + 1) * 2 ^ c := by
      rw [pow_succ]
      ring
    rw [hs, he, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt hr]
    simp
  have hlen : 2 ^ (c + 1) = 2 ^ c + 2 ^ c := by
    rw [pow_succ]
    omega
  rw [hlen, Finset.sum_range_add, ← Finset.sum_add_distrib]
  have hpair (r : ℕ) (h : r ∈ range (2 ^ c)) :
      u n (α * (2 ^ c + 2 ^ c) + r) * hs c (α * (2 ^ c + 2 ^ c) + r) +
        u n (α * (2 ^ c + 2 ^ c) + (2 ^ c + r)) *
          hs c (α * (2 ^ c + 2 ^ c) + (2 ^ c + r)) =
      -(2 * (2 : ℝ) ^ c) / 2 ^ (n + 2) := by
    rw [← hlen, hl r (mem_range.mp h), hr r (mem_range.mp h)]
    simp only [u, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    ring
  rw [Finset.sum_congr rfl hpair]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [show n + 3 = (n + 2) + 1 by omega, pow_succ, pow_succ]
  ring

theorem hs_sum_ind (n c α : ℕ) (x : ℝ)
    (hx : ¬ ((α : ℝ) * 2 ^ (c + 1) / 2 ^ (n + 1) ≤ x ∧
      x < ((α : ℝ) + 1) * 2 ^ (c + 1) / 2 ^ (n + 1))) :
    ∑ r ∈ range (2 ^ (c + 1)), (if x ≤ u n (α * 2 ^ (c + 1) + r) then (1 : ℝ) else 0) *
      hs c (α * 2 ^ (c + 1) + r) = 0 := by
  classical
  have hd : 0 < (2 : ℝ) ^ (n + 1) := by positivity
  have hu (r : ℕ) :
      u n (α * 2 ^ (c + 1) + r) =
        ((α : ℝ) * 2 ^ (c + 1) + (r : ℝ) + 1 / 2) / 2 ^ (n + 1) := by
    simp only [u, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    ring
  by_cases hl : (α : ℝ) * 2 ^ (c + 1) / 2 ^ (n + 1) ≤ x
  · have hx' : ((α : ℝ) + 1) * 2 ^ (c + 1) / 2 ^ (n + 1) ≤ x :=
      le_of_not_gt (fun h => hx ⟨hl, h⟩)
    apply Finset.sum_eq_zero
    intro r hr
    have hr' : (r : ℝ) + 1 ≤ (2 : ℝ) ^ (c + 1) := by
      exact_mod_cast Nat.succ_le_of_lt (Finset.mem_range.mp hr)
    have hb : u n (α * 2 ^ (c + 1) + r) <
        ((α : ℝ) + 1) * 2 ^ (c + 1) / 2 ^ (n + 1) := by
      rw [hu]
      apply (div_lt_div_iff_of_pos_right hd).2
      nlinarith
    simp [if_neg (not_le_of_gt (lt_of_lt_of_le hb hx'))]
  · have hx' : x < (α : ℝ) * 2 ^ (c + 1) / 2 ^ (n + 1) := lt_of_not_ge hl
    calc
      _ = ∑ r ∈ range (2 ^ (c + 1)), hs c (α * 2 ^ (c + 1) + r) := by
        apply Finset.sum_congr rfl
        intro r hr
        have hb : (α : ℝ) * 2 ^ (c + 1) / 2 ^ (n + 1) <
            u n (α * 2 ^ (c + 1) + r) := by
          rw [hu]
          apply (div_lt_div_iff_of_pos_right hd).2
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg r
          linarith
        simp [if_pos (le_of_lt (lt_trans hx' hb))]
      _ = 0 := hs_sum_zero c α

theorem hs_const (c c' α r : ℕ) (hcc : c < c') (hr : r < 2 ^ (c + 1)) :
    hs c' (α * 2 ^ (c + 1) + r) = hs c' (α * 2 ^ (c + 1)) := by
  have hp : (2 : ℕ) ^ c' = 2 ^ (c + 1) * 2 ^ (c' - (c + 1)) := by
    calc
      2 ^ c' = 2 ^ ((c + 1) + (c' - (c + 1))) := by
        congr 1
        omega
      _ = _ := pow_add _ _ _
  have hpos : 0 < (2 : ℕ) ^ (c + 1) := by positivity
  have hd : (α * 2 ^ (c + 1) + r) / 2 ^ (c + 1) = α := by
    rw [Nat.mul_comm α (2 ^ (c + 1)), Nat.mul_add_div hpos,
      Nat.div_eq_of_lt hr, Nat.add_zero]
  unfold hs
  rw [hp, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hd,
    Nat.mul_div_cancel _ hpos]

theorem div_block (c e α r : ℕ) (hce : c + 1 ≤ e) (hr : r < 2 ^ (c + 1)) :
    (α * 2 ^ (c + 1) + r) / 2 ^ e = α * 2 ^ (c + 1) / 2 ^ e := by
  have hp : 0 < (2 : ℕ) ^ (c + 1) := by positivity
  have he : (2 : ℕ) ^ e = 2 ^ (c + 1) * 2 ^ (e - (c + 1)) := by
    rw [← pow_add]
    congr 1
    omega
  rw [he, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul]
  congr 1
  simp [Nat.add_comm, Nat.add_mul_div_right, Nat.div_eq_of_lt hr, hp]

/-! ## Blocks of the grid -/

theorem gsum_blocks (n cx cy : ℕ) (hx : cx ≤ n) (hy : cy ≤ n) (g : ℕ → ℕ → ℝ) :
    gsum n g = ∑ α ∈ range (2 ^ (n - cx)), ∑ β ∈ range (2 ^ (n - cy)),
      ∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
        g (α * 2 ^ (cx + 1) + r) (β * 2 ^ (cy + 1) + q) := by
  have hxpow : 2 ^ (n + 1) = 2 ^ (n - cx) * 2 ^ (cx + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hypow : 2 ^ (n + 1) = 2 ^ (n - cy) * 2 ^ (cy + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hj (i : ℕ) :
      (∑ j ∈ range (2 ^ (n + 1)), g i j) =
        ∑ β ∈ range (2 ^ (n - cy)), ∑ q ∈ range (2 ^ (cy + 1)),
          g i (β * 2 ^ (cy + 1) + q) := by
    rw [hypow, sum_range_mul']
  calc
    gsum n g = ∑ α ∈ range (2 ^ (n - cx)), ∑ r ∈ range (2 ^ (cx + 1)),
        ∑ j ∈ range (2 ^ (n + 1)), g (α * 2 ^ (cx + 1) + r) j := by
      unfold gsum
      simpa only [← hxpow] using
        (sum_range_mul' (2 ^ (n - cx)) (2 ^ (cx + 1))
          (fun i => ∑ j ∈ range (2 ^ (n + 1)), g i j))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro α hα
      simp_rw [hj]
      rw [Finset.sum_comm]

theorem f_abs_le {N : ℕ} (p : Fin N → ℝ × ℝ) (n k i j : ℕ) : |f p n k i j| ≤ 1 := by
  unfold f hs
  split_ifs <;> norm_num

theorem F_abs_le {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (i j : ℕ) :
    |F p n S i j| ≤ 1 := by
  unfold F
  rw [Finset.abs_prod]
  exact Finset.prod_le_one (fun k _ => abs_nonneg (f p n k i j))
    (fun k _ => f_abs_le p n k i j)

/-- On a block of `2^(n - max S + 1) × 2^(min S + 1)` cells, `F S` is its value at the corner times the
two Haar signs of the block. -/
theorem F_block {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n + 1))
    (hne : S.Nonempty) (α β r q : ℕ)
    (hr : r < 2 ^ (n - S.max' hne + 1)) (hq : q < 2 ^ (S.min' hne + 1)) :
    F p n S (α * 2 ^ (n - S.max' hne + 1) + r) (β * 2 ^ (S.min' hne + 1) + q) =
      F p n S (α * 2 ^ (n - S.max' hne + 1)) (β * 2 ^ (S.min' hne + 1)) *
        (hs (n - S.max' hne) (α * 2 ^ (n - S.max' hne + 1) + r) *
          hs (S.min' hne) (β * 2 ^ (S.min' hne + 1) + q)) := by
  classical
  let a := S.min' hne
  let b := S.max' hne
  have ha : a ∈ S := Finset.min'_mem S hne
  have hb : b ∈ S := Finset.max'_mem S hne
  have hbn : b ≤ n := by
    have := Finset.mem_range.mp (hS hb)
    omega
  let i := α * 2 ^ (n - b + 1) + r
  let j := β * 2 ^ (a + 1) + q
  let i₀ := α * 2 ^ (n - b + 1)
  let j₀ := β * 2 ^ (a + 1)
  change F p n S i j = F p n S i₀ j₀ * (hs (n - b) i * hs a j)
  have hf : ∀ k ∈ S, f p n k i j = f p n k i₀ j₀ *
      (if k = b then hs (n - b) i else 1) * (if k = a then hs a j else 1) := by
    intro k hk
    have hak : a ≤ k := Finset.min'_le S k hk
    have hkb : k ≤ b := Finset.le_max' S k hk
    have hkn : k ≤ n := le_trans hkb hbn
    have hi : i / 2 ^ (n + 1 - k) = i₀ / 2 ^ (n + 1 - k) :=
      div_block (n - b) (n + 1 - k) α r (by omega) hr
    have hj : j / 2 ^ (k + 1) = j₀ / 2 ^ (k + 1) :=
      div_block a (k + 1) β q (by omega) hq
    have hx : hs (n - k) i = hs (n - k) i₀ *
        (if k = b then hs (n - b) i else 1) := by
      by_cases h : k = b
      · subst k
        have hc : hs (n - b) i₀ = 1 := hs_corner (n - b) α
        simp [hc]
      · have hc : hs (n - k) i = hs (n - k) i₀ :=
          hs_const (n - b) (n - k) α r (by omega) hr
        simp [h, hc]
    have hy : hs k j = hs k j₀ * (if k = a then hs a j else 1) := by
      by_cases h : k = a
      · subst k
        have hc : hs a j₀ = 1 := hs_corner a β
        simp [hc]
      · have hc : hs k j = hs k j₀ := hs_const a k β q (by omega) hq
        simp [h, hc]
    by_cases ho : occ p n k (i₀ / 2 ^ (n + 1 - k)) (j₀ / 2 ^ (k + 1))
    · simp [f, hi, hj, ho]
    · simp only [f, hi, hj, ho, if_false]
      rw [hx, hy]
      ring
  unfold F
  calc
    (∏ k ∈ S, f p n k i j) = ∏ k ∈ S, (f p n k i₀ j₀ *
        (if k = b then hs (n - b) i else 1) * (if k = a then hs a j else 1)) :=
      Finset.prod_congr rfl hf
    _ = (∏ k ∈ S, f p n k i₀ j₀) * (hs (n - b) i * hs a j) := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp [Finset.prod_ite_eq', ha, hb, mul_assoc]

/-- If `F S` is nonzero at the corner of a block, the block's rectangle contains no point. -/
theorem F_corner_ne_zero {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n + 1))
    (hne : S.Nonempty) (α β : ℕ)
    (hF : F p n S (α * 2 ^ (n - S.max' hne + 1)) (β * 2 ^ (S.min' hne + 1)) ≠ 0) (t : Fin N) :
    ¬ ((α : ℝ) * 2 ^ (n - S.max' hne + 1) / 2 ^ (n + 1) ≤ (p t).1 ∧
        (p t).1 < ((α : ℝ) + 1) * 2 ^ (n - S.max' hne + 1) / 2 ^ (n + 1) ∧
        (β : ℝ) * 2 ^ (S.min' hne + 1) / 2 ^ (n + 1) ≤ (p t).2 ∧
        (p t).2 < ((β : ℝ) + 1) * 2 ^ (S.min' hne + 1) / 2 ^ (n + 1)) := by
  classical
  set a := S.min' hne
  set b := S.max' hne
  have haS : a ∈ S := S.min'_mem hne
  have hab : a ≤ b := S.le_max' a haS
  have hbn : b ≤ n := Nat.le_of_lt_succ (mem_range.mp (hS (S.max'_mem hne)))
  have han : a ≤ n := hab.trans hbn
  rw [F] at hF
  have hfa := (Finset.prod_ne_zero_iff.mp hF) a haS
  have hno : ¬ occ p n a
      (α * 2 ^ (n - b + 1) / 2 ^ (n + 1 - a))
      (β * 2 ^ (a + 1) / 2 ^ (a + 1)) := by
    intro ho
    apply hfa
    simp only [f, if_pos ho]
  have hi : α * 2 ^ (n - b + 1) / 2 ^ (n + 1 - a) = α / 2 ^ (b - a) := by
    have he : n + 1 - a = (b - a) + (n - b + 1) := by omega
    rw [he, pow_add (2 : ℕ) (b - a) (n - b + 1)]
    exact Nat.mul_div_mul_right _ _ (by positivity)
  have hj : β * 2 ^ (a + 1) / 2 ^ (a + 1) = β := by
    exact Nat.mul_div_cancel _ (by positivity)
  rw [hi, hj] at hno
  have hxpow : (2 : ℝ) ^ (n + 1) = 2 ^ b * 2 ^ (n - b + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hypow : (2 : ℝ) ^ (n + 1) = 2 ^ (n - a) * 2 ^ (a + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hx (z : ℝ) : z * 2 ^ (n - b + 1) / 2 ^ (n + 1) = z / 2 ^ b := by
    rw [hxpow]
    field_simp
  have hy (z : ℝ) : z * 2 ^ (a + 1) / 2 ^ (n + 1) = z / 2 ^ (n - a) := by
    rw [hypow]
    field_simp
  rintro ⟨hxl, hxu, hyl, hyu⟩
  rw [hx] at hxl hxu
  rw [hy] at hyl hyu
  have hlo : ((α / 2 ^ (b - a) : ℕ) : ℝ) * 2 ^ (b - a) ≤ (α : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self α (2 ^ (b - a))
  have hup : (α : ℝ) + 1 ≤ 2 ^ (b - a) * (((α / 2 ^ (b - a) : ℕ) : ℝ) + 1) := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_mul_div_succ α (show 0 < 2 ^ (b - a) by positivity))
  have hpow : (2 : ℝ) ^ b = 2 ^ (b - a) * 2 ^ a := by
    rw [← pow_add, Nat.sub_add_cancel hab]
  have hleft : ((α / 2 ^ (b - a) : ℕ) : ℝ) / 2 ^ a ≤ (α : ℝ) / 2 ^ b := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_right hlo (show 0 ≤ (2 : ℝ) ^ a by positivity)]
  have hright : ((α : ℝ) + 1) / 2 ^ b ≤ (((α / 2 ^ (b - a) : ℕ) : ℝ) + 1) / 2 ^ a := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    rw [hpow]
    nlinarith [mul_le_mul_of_nonneg_right hup (show 0 ≤ (2 : ℝ) ^ a by positivity)]
  exact hno ⟨t, hleft.trans hxl, hxu.trans_le hright, hyl, hyu⟩

/-- The discrepancy integrated against the Haar product of an empty block. -/
theorem block_D_haar {N : ℕ} (p : Fin N → ℝ × ℝ) (n cx cy α β : ℕ)
    (hemp : ∀ t : Fin N, ¬ ((α : ℝ) * 2 ^ (cx + 1) / 2 ^ (n + 1) ≤ (p t).1 ∧
        (p t).1 < ((α : ℝ) + 1) * 2 ^ (cx + 1) / 2 ^ (n + 1) ∧
        (β : ℝ) * 2 ^ (cy + 1) / 2 ^ (n + 1) ≤ (p t).2 ∧
        (p t).2 < ((β : ℝ) + 1) * 2 ^ (cy + 1) / 2 ^ (n + 1))) :
    ∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
      D p n (α * 2 ^ (cx + 1) + r) (β * 2 ^ (cy + 1) + q) *
        (hs cx (α * 2 ^ (cx + 1) + r) * hs cy (β * 2 ^ (cy + 1) + q))
      = -(N : ℝ) * (((2 : ℝ) ^ (cx + 1)) ^ 2 / 2 ^ (n + 3)) *
          (((2 : ℝ) ^ (cy + 1)) ^ 2 / 2 ^ (n + 3)) := by
  classical
  let ix : ℕ → ℕ := fun r => α * 2 ^ (cx + 1) + r
  let iy : ℕ → ℕ := fun q => β * 2 ^ (cy + 1) + q
  have hd (i j : ℕ) :
      D p n i j =
        (∑ t : Fin N, (if (p t).1 ≤ u n i then (1 : ℝ) else 0) *
          (if (p t).2 ≤ u n j then (1 : ℝ) else 0)) -
        (N : ℝ) * (u n i * u n j) := by
    unfold D
    congr 1
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_congr rfl
    intro t ht
    split_ifs <;> simp_all
  have hz (t : Fin N) :
      (∑ r ∈ range (2 ^ (cx + 1)),
        (if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) * hs cx (ix r)) *
      (∑ q ∈ range (2 ^ (cy + 1)),
        (if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0) * hs cy (iy q)) = 0 := by
    by_cases hx : (α : ℝ) * 2 ^ (cx + 1) / 2 ^ (n + 1) ≤ (p t).1 ∧
        (p t).1 < ((α : ℝ) + 1) * 2 ^ (cx + 1) / 2 ^ (n + 1)
    · have hy : ¬ ((β : ℝ) * 2 ^ (cy + 1) / 2 ^ (n + 1) ≤ (p t).2 ∧
          (p t).2 < ((β : ℝ) + 1) * 2 ^ (cy + 1) / 2 ^ (n + 1)) := by
        intro hy
        exact hemp t ⟨hx.1, hx.2, hy.1, hy.2⟩
      change _ * (∑ q ∈ range (2 ^ (cy + 1)),
        (if (p t).2 ≤ u n (β * 2 ^ (cy + 1) + q) then (1 : ℝ) else 0) *
          hs cy (β * 2 ^ (cy + 1) + q)) = 0
      rw [hs_sum_ind n cy β (p t).2 hy, mul_zero]
    · change (∑ r ∈ range (2 ^ (cx + 1)),
        (if (p t).1 ≤ u n (α * 2 ^ (cx + 1) + r) then (1 : ℝ) else 0) *
          hs cx (α * 2 ^ (cx + 1) + r)) * _ = 0
      rw [hs_sum_ind n cx α (p t).1 hx, zero_mul]
  have hc : (∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
      (∑ t : Fin N, (if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) *
        (if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0)) *
        (hs cx (ix r) * hs cy (iy q))) = 0 := by
    calc
      _ = ∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
          ∑ t : Fin N,
            ((if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) * hs cx (ix r)) *
            ((if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0) * hs cy (iy q)) := by
        apply Finset.sum_congr rfl
        intro r hr
        apply Finset.sum_congr rfl
        intro q hq
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro t ht
        ring
      _ = ∑ r ∈ range (2 ^ (cx + 1)), ∑ t : Fin N,
          ∑ q ∈ range (2 ^ (cy + 1)),
            ((if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) * hs cx (ix r)) *
            ((if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0) * hs cy (iy q)) := by
        apply Finset.sum_congr rfl
        intro r hr
        exact Finset.sum_comm
      _ = ∑ t : Fin N, ∑ r ∈ range (2 ^ (cx + 1)),
          ∑ q ∈ range (2 ^ (cy + 1)),
            ((if (p t).1 ≤ u n (ix r) then (1 : ℝ) else 0) * hs cx (ix r)) *
            ((if (p t).2 ≤ u n (iy q) then (1 : ℝ) else 0) * hs cy (iy q)) :=
        Finset.sum_comm
      _ = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [← Finset.sum_mul_sum]
        exact hz t
  have hv : (∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
      (N : ℝ) * (u n (ix r) * u n (iy q)) * (hs cx (ix r) * hs cy (iy q))) =
      (N : ℝ) *
        (∑ r ∈ range (2 ^ (cx + 1)), u n (ix r) * hs cx (ix r)) *
        (∑ q ∈ range (2 ^ (cy + 1)), u n (iy q) * hs cy (iy q)) := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r hr
    apply Finset.sum_congr rfl
    intro q hq
    ring
  change (∑ r ∈ range (2 ^ (cx + 1)), ∑ q ∈ range (2 ^ (cy + 1)),
    D p n (ix r) (iy q) * (hs cx (ix r) * hs cy (iy q))) = _
  simp_rw [hd, sub_mul, Finset.sum_sub_distrib]
  rw [hc, hv]
  dsimp only [ix, iy]
  rw [hs_sum_u, hs_sum_u]
  ring

/-! ## The three grid sums -/

theorem gsum_F_eq_zero {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ)
    (hS : S ⊆ range (n + 1)) (hne : S.Nonempty) : gsum n (F p n S) = 0 := by
  have hmin : S.min' hne ≤ n :=
    Nat.le_of_lt_succ (mem_range.mp (hS (min'_mem S hne)))
  rw [gsum_blocks n (n - S.max' hne) (S.min' hne) (Nat.sub_le _ _) hmin]
  apply Finset.sum_eq_zero
  intro α hα
  apply Finset.sum_eq_zero
  intro β hβ
  apply Finset.sum_eq_zero
  intro r hr
  calc
    (∑ q ∈ range (2 ^ (S.min' hne + 1)),
        F p n S (α * 2 ^ (n - S.max' hne + 1) + r)
          (β * 2 ^ (S.min' hne + 1) + q)) =
        ∑ q ∈ range (2 ^ (S.min' hne + 1)),
          (F p n S (α * 2 ^ (n - S.max' hne + 1))
            (β * 2 ^ (S.min' hne + 1)) *
            hs (n - S.max' hne) (α * 2 ^ (n - S.max' hne + 1) + r)) *
            hs (S.min' hne) (β * 2 ^ (S.min' hne + 1) + q) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [F_block p n S hS hne α β r q (mem_range.mp hr) (mem_range.mp hq)]
      exact (mul_assoc _ _ _).symm
    _ = 0 := by
      rw [← Finset.mul_sum, hs_sum_zero, mul_zero]

theorem gsum_D_f {N : ℕ} (p : Fin N → ℝ × ℝ) (n k : ℕ) (hk : k ≤ n) :
    gsum n (fun i j => D p n i j * f p n k i j) = (N : ℝ) / 4 * nEmpty p n k := by
  classical
  have hnk : n - (n - k) = k := by omega
  have hstep : n + 1 - k = n - k + 1 := by omega
  have hS : ({k} : Finset ℕ) ⊆ range (n + 1) := by
    simpa using Nat.lt_succ_of_le hk
  have hc (α β : ℕ) :
      f p n k (α * 2 ^ (n - k + 1)) (β * 2 ^ (k + 1)) =
        if occ p n k α β then 0 else -1 := by
    simp [f, hstep, hs_corner]
  have hb (α β r q : ℕ) (hr : r < 2 ^ (n - k + 1))
      (hq : q < 2 ^ (k + 1)) :
      f p n k (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q) =
        f p n k (α * 2 ^ (n - k + 1)) (β * 2 ^ (k + 1)) *
          (hs (n - k) (α * 2 ^ (n - k + 1) + r) *
            hs k (β * 2 ^ (k + 1) + q)) := by
    simpa [F] using F_block p n {k} hS (singleton_nonempty k) α β r q
      (by simpa using hr) (by simpa using hq)
  have hcoef :
      (((2 : ℝ) ^ (n - k + 1)) ^ 2 / 2 ^ (n + 3)) *
        (((2 : ℝ) ^ (k + 1)) ^ 2 / 2 ^ (n + 3)) = 1 / 4 := by
    have hp : (2 : ℝ) ^ (n - k + 1) * 2 ^ (k + 1) = 2 ^ (n + 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hd : (2 : ℝ) ^ (n + 3) = 2 ^ (n + 2) * 2 := by
      rw [show n + 3 = (n + 2) + 1 by omega, pow_succ]
    rw [div_mul_div_comm, ← mul_pow, hp, hd]
    field_simp
    <;> ring
  have hblock (α β : ℕ) :
      (∑ r ∈ range (2 ^ (n - k + 1)), ∑ q ∈ range (2 ^ (k + 1)),
        D p n (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q) *
          f p n k (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q)) =
        if ¬ occ p n k α β then (N : ℝ) / 4 else 0 := by
    have hfactor :
        (∑ r ∈ range (2 ^ (n - k + 1)), ∑ q ∈ range (2 ^ (k + 1)),
          D p n (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q) *
            f p n k (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q)) =
        f p n k (α * 2 ^ (n - k + 1)) (β * 2 ^ (k + 1)) *
          (∑ r ∈ range (2 ^ (n - k + 1)), ∑ q ∈ range (2 ^ (k + 1)),
            D p n (α * 2 ^ (n - k + 1) + r) (β * 2 ^ (k + 1) + q) *
              (hs (n - k) (α * 2 ^ (n - k + 1) + r) *
                hs k (β * 2 ^ (k + 1) + q))) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro r hr
      rw [mul_sum]
      apply sum_congr rfl
      intro q hq
      rw [hb α β r q (mem_range.mp hr) (mem_range.mp hq)]
      ring
    rw [hfactor]
    by_cases ho : occ p n k α β
    · simp [hc, ho]
    · have hempty := F_corner_ne_zero p n {k} hS (singleton_nonempty k) α β
        (by simpa [F, hc, ho])
      simp only [max'_singleton, min'_singleton] at hempty
      rw [block_D_haar p n (n - k) k α β hempty, hc]
      simp only [ho, if_false, not_false_eq_true, if_true]
      calc
        -1 * (-(N : ℝ) * (((2 : ℝ) ^ (n - k + 1)) ^ 2 / 2 ^ (n + 3)) *
            (((2 : ℝ) ^ (k + 1)) ^ 2 / 2 ^ (n + 3))) =
          N * ((((2 : ℝ) ^ (n - k + 1)) ^ 2 / 2 ^ (n + 3)) *
            (((2 : ℝ) ^ (k + 1)) ^ 2 / 2 ^ (n + 3))) := by ring
        _ = (N : ℝ) / 4 := by rw [hcoef]; ring
  rw [gsum_blocks n (n - k) k (Nat.sub_le n k) hk, hnk]
  simp_rw [hblock]
  rw [← sum_product']
  simp [nEmpty, sum_ite, mul_comm]

theorem nEmpty_ge {N : ℕ} (p : Fin N → ℝ × ℝ) (n k : ℕ) (hk : k ≤ n) :
    (2 : ℝ) ^ n - N ≤ nEmpty p n k := by
  classical
  let R := range (2 ^ k) ×ˢ range (2 ^ (n - k))
  let idx : Fin N → ℕ × ℕ := fun t =>
    (⌊(p t).1 * (2 : ℝ) ^ k⌋₊, ⌊(p t).2 * (2 : ℝ) ^ (n - k)⌋₊)
  have hfloor (a m : ℕ) (x : ℝ)
      (hlo : (a : ℝ) / 2 ^ m ≤ x)
      (hhi : x < ((a : ℝ) + 1) / 2 ^ m) :
      ⌊x * (2 : ℝ) ^ m⌋₊ = a := by
    have hpos : (0 : ℝ) < 2 ^ m := by positivity
    have hl : (a : ℝ) ≤ x * 2 ^ m := (div_le_iff₀ hpos).mp hlo
    have hu : x * 2 ^ m < (a : ℝ) + 1 := (lt_div_iff₀ hpos).mp hhi
    exact (Nat.floor_eq_iff ((Nat.cast_nonneg a).trans hl)).mpr ⟨hl, hu⟩
  have hsub : R.filter (fun ab => occ p n k ab.1 ab.2) ⊆ univ.image idx := by
    intro ab hab
    obtain ⟨t, hxl, hxu, hyl, hyu⟩ := (mem_filter.mp hab).2
    apply mem_image.mpr
    refine ⟨t, mem_univ t, ?_⟩
    apply Prod.ext
    · exact hfloor ab.1 k (p t).1 hxl hxu
    · exact hfloor ab.2 (n - k) (p t).2 hyl hyu
  have hocc : (R.filter (fun ab => occ p n k ab.1 ab.2)).card ≤ N := by
    calc
      _ ≤ (univ.image idx).card := card_le_card hsub
      _ ≤ (univ : Finset (Fin N)).card := card_image_le
      _ = N := by simp
  have hcard : R.card = 2 ^ n := by
    dsimp [R]
    rw [card_product, card_range, card_range, ← pow_add, Nat.add_sub_of_le hk]
  have hsum : (R.filter (fun ab => occ p n k ab.1 ab.2)).card +
      nEmpty p n k = 2 ^ n := by
    rw [← hcard]
    exact card_filter_add_card_filter_not (s := R) (fun ab : ℕ × ℕ => occ p n k ab.1 ab.2)
  have hsumR : ((R.filter (fun ab => occ p n k ab.1 ab.2)).card : ℝ) +
      (nEmpty p n k : ℝ) = (2 : ℝ) ^ n := by
    exact_mod_cast hsum
  have hoccR : ((R.filter (fun ab => occ p n k ab.1 ab.2)).card : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast hocc
  linarith

namespace CodexW68190

theorem powers (N n a b : ℕ) (hab : a ≤ b) (hbn : b ≤ n) :
    (2 : ℝ) ^ b * (2 ^ (n - a) *
      ((N : ℝ) * (((2 : ℝ) ^ (n - b + 1)) ^ 2 / 2 ^ (n + 3)) *
        (((2 : ℝ) ^ (a + 1)) ^ 2 / 2 ^ (n + 3)))) =
      (N : ℝ) * 2 ^ n / 4 * (1 / 2 : ℝ) ^ (b - a) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hbn
  have hsub : a + s + d - a = s + d := by omega
  simp only [hsub, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
    pow_add, pow_one, div_pow, one_pow]
  field_simp
  <;> ring

end CodexW68190

theorem gsum_D_F_le {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range (n + 1))
    (hne : S.Nonempty) :
    |gsum n (fun i j => D p n i j * F p n S i j)| ≤ (N : ℝ) * 2 ^ n / 4 * spreadW S := by
  classical
  let a := S.min' hne
  let b := S.max' hne
  have hab : a ≤ b := Finset.min'_le S _ (Finset.max'_mem S hne)
  have hb : b ≤ n := by
    have h := hS (Finset.max'_mem S hne)
    simp only [Finset.mem_range] at h
    dsimp [b]
    omega
  have ha : a ≤ n := hab.trans hb
  let C : ℝ := (N : ℝ) * (((2 : ℝ) ^ (n - b + 1)) ^ 2 / 2 ^ (n + 3)) *
    (((2 : ℝ) ^ (a + 1)) ^ 2 / 2 ^ (n + 3))
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hblock (α β : ℕ) :
      |∑ r ∈ range (2 ^ (n - b + 1)), ∑ q ∈ range (2 ^ (a + 1)),
        D p n (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q) *
          F p n S (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q)| ≤ C := by
    have heq :
        (∑ r ∈ range (2 ^ (n - b + 1)), ∑ q ∈ range (2 ^ (a + 1)),
          D p n (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q) *
            F p n S (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q)) =
        F p n S (α * 2 ^ (n - b + 1)) (β * 2 ^ (a + 1)) *
          (∑ r ∈ range (2 ^ (n - b + 1)), ∑ q ∈ range (2 ^ (a + 1)),
            D p n (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q) *
              (hs (n - b) (α * 2 ^ (n - b + 1) + r) *
                hs a (β * 2 ^ (a + 1) + q))) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro q hq
      rw [F_block p n S hS hne α β r q (Finset.mem_range.mp hr) (Finset.mem_range.mp hq)]
      ring
    rw [heq]
    by_cases hF : F p n S (α * 2 ^ (n - b + 1)) (β * 2 ^ (a + 1)) = 0
    · simpa only [hF, zero_mul, abs_zero] using hC
    · rw [block_D_haar p n (n - b) a α β (F_corner_ne_zero p n S hS hne α β hF)]
      have hv : -(N : ℝ) * (((2 : ℝ) ^ (n - b + 1)) ^ 2 / 2 ^ (n + 3)) *
          (((2 : ℝ) ^ (a + 1)) ^ 2 / 2 ^ (n + 3)) = -C := by
        dsimp [C]
        ring
      rw [hv, abs_mul, abs_neg, abs_of_nonneg hC]
      exact mul_le_of_le_one_left hC (F_abs_le p n S _ _)
  rw [gsum_blocks n (n - b) a (Nat.sub_le n b) ha]
  calc
    _ ≤ ∑ α ∈ range (2 ^ (n - (n - b))), ∑ β ∈ range (2 ^ (n - a)),
        |∑ r ∈ range (2 ^ (n - b + 1)), ∑ q ∈ range (2 ^ (a + 1)),
          D p n (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q) *
            F p n S (α * 2 ^ (n - b + 1) + r) (β * 2 ^ (a + 1) + q)| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro α hα
      exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ α ∈ range (2 ^ (n - (n - b))), ∑ β ∈ range (2 ^ (n - a)), C := by
      apply Finset.sum_le_sum
      intro α hα
      apply Finset.sum_le_sum
      intro β hβ
      exact hblock α β
    _ = (N : ℝ) * 2 ^ n / 4 * spreadW S := by
      have hnb : n - (n - b) = b := by omega
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, hnb]
      rw [spreadW, dif_pos hne]
      exact CodexW68190.powers N n a b hab hb

/-! ## Combinatorics of the expansion -/

theorem prod_expand (g : ℕ → ℝ) (γ : ℝ) (s : Finset ℕ) :
    ∏ k ∈ s, (1 + γ * g k) = ∑ S ∈ s.powerset, γ ^ S.card * ∏ k ∈ S, g k := by
  simpa only [Finset.prod_mul_distrib, Finset.prod_const] using
    (Finset.prod_one_add (f := fun k => γ * g k) s)

namespace CodexW1302

noncomputable def a (γ : ℝ) (n : ℕ) (S : Finset ℕ) : ℝ :=
  if h : S.Nonempty then γ ^ S.card * (1 / 2 : ℝ) ^ (n - S.min' h) else 0

noncomputable def b (γ : ℝ) (S : Finset ℕ) : ℝ :=
  if 2 ≤ S.card then γ ^ S.card * spreadW S else 0

lemma a_step (γ : ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) :
    a γ (n + 1) S = (1 / 2 : ℝ) * a γ n S := by
  classical
  by_cases h : S.Nonempty
  · have hm : S.min' h < n := mem_range.mp (hS (S.min'_mem h))
    have he : n + 1 - S.min' h = (n - S.min' h) + 1 := by omega
    simp only [a, dif_pos h, he, pow_succ]
    ring
  · simp [a, h]

lemma a_insert (γ : ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) :
    a γ (n + 1) (insert n S) =
      γ / 2 * a γ n S + if S = ∅ then γ / 2 else 0 := by
  classical
  have hn : n ∉ S := fun h => (notMem_range_self (n := n)) (hS h)
  by_cases h : S.Nonempty
  · have hm : S.min' h < n := mem_range.mp (hS (S.min'_mem h))
    have he : n + 1 - S.min' h = (n - S.min' h) + 1 := by omega
    have hmin : (insert n S).min' (insert_nonempty n S) = S.min' h := by
      rw [min'_insert n S h, min_eq_right (by omega)]
    simp only [a, dif_pos (insert_nonempty n S), dif_pos h, card_insert_of_notMem hn,
      hmin, he, pow_succ, if_neg h.ne_empty, add_zero]
    ring
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp h
    subst S
    simp [a, pow_one]
    ring

lemma b_insert (γ : ℝ) (n : ℕ) (S : Finset ℕ) (hS : S ⊆ range n) :
    b γ (insert n S) = γ * a γ n S := by
  classical
  have hn : n ∉ S := fun h => (notMem_range_self (n := n)) (hS h)
  by_cases h : S.Nonempty
  · have hm : S.min' h < n := mem_range.mp (hS (S.min'_mem h))
    have hx : S.max' h < n := mem_range.mp (hS (S.max'_mem h))
    have hc : 2 ≤ (insert n S).card := by
      rw [card_insert_of_notMem hn]
      have := h.card_pos
      omega
    have hmin : (insert n S).min' (insert_nonempty n S) = S.min' h := by
      rw [min'_insert n S h, min_eq_right (by omega)]
    have hmax : (insert n S).max' (insert_nonempty n S) = n := by
      rw [max'_insert n S h, max_eq_left (by omega)]
    rw [b, if_pos hc]
    simp only [spreadW, dif_pos (insert_nonempty n S), hmin, hmax,
      card_insert_of_notMem hn, a, dif_pos h, pow_succ]
    ring
  · have he : S = ∅ := not_nonempty_iff_eq_empty.mp h
    subst S
    simp [a, b]

lemma sums (n : ℕ) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    (∑ S ∈ (range n).powerset, a γ n S) ≤ γ / (1 - γ) ∧
    (∑ S ∈ (range n).powerset, b γ S) ≤ (n : ℝ) * γ ^ 2 / (1 - γ) := by
  classical
  have hd : 0 < 1 - γ := by linarith
  induction n with
  | zero =>
      simp only [range_zero, powerset_empty, sum_singleton, a, Finset.not_nonempty_empty,
        dite_false, b, card_empty, show ¬ 2 ≤ (0 : ℕ) by omega, if_false,
        Nat.cast_zero, zero_mul, zero_div, le_refl, and_true]
      exact div_nonneg h0 hd.le
  | succ n ih =>
      have ha : (∑ S ∈ (range (n + 1)).powerset, a γ (n + 1) S) =
          (1 + γ) / 2 * (∑ S ∈ (range n).powerset, a γ n S) + γ / 2 := by
        rw [range_add_one, sum_powerset_insert (notMem_range_self (n := n))]
        have hleft : (∑ S ∈ (range n).powerset, a γ (n + 1) S) =
            (1 / 2 : ℝ) * (∑ S ∈ (range n).powerset, a γ n S) := by
          rw [mul_sum]
          apply sum_congr rfl
          intro S hS
          exact a_step γ n S (mem_powerset.mp hS)
        have hright : (∑ S ∈ (range n).powerset, a γ (n + 1) (insert n S)) =
            γ / 2 * (∑ S ∈ (range n).powerset, a γ n S) + γ / 2 := by
          calc
            _ = ∑ S ∈ (range n).powerset,
                (γ / 2 * a γ n S + if S = ∅ then γ / 2 else 0) := by
                  apply sum_congr rfl
                  intro S hS
                  exact a_insert γ n S (mem_powerset.mp hS)
            _ = _ := by rw [sum_add_distrib, ← mul_sum]; simp
        rw [hleft, hright]
        ring
      have hb : (∑ S ∈ (range (n + 1)).powerset, b γ S) =
          (∑ S ∈ (range n).powerset, b γ S) +
            γ * (∑ S ∈ (range n).powerset, a γ n S) := by
        rw [range_add_one, sum_powerset_insert (notMem_range_self (n := n)), mul_sum]
        congr 1
        apply sum_congr rfl
        intro S hS
        exact b_insert γ n S (mem_powerset.mp hS)
      constructor
      · rw [ha]
        calc
          _ ≤ (1 + γ) / 2 * (γ / (1 - γ)) + γ / 2 := by
            gcongr
            exact ih.1
          _ = γ / (1 - γ) := by field_simp; ring
      · rw [hb]
        calc
          _ ≤ (n : ℝ) * γ ^ 2 / (1 - γ) + γ * (γ / (1 - γ)) := by
            exact add_le_add ih.2 (mul_le_mul_of_nonneg_left ih.1 h0)
          _ = ((n + 1 : ℕ) : ℝ) * γ ^ 2 / (1 - γ) := by
            push_cast
            ring

end CodexW1302

theorem comb_bound (n : ℕ) (γ : ℝ) (h0 : 0 ≤ γ) (h1 : γ < 1) :
    ∑ S ∈ (range (n + 1)).powerset.filter (fun S => 2 ≤ S.card), γ ^ S.card * spreadW S
      ≤ (n + 1) * γ ^ 2 / (1 - γ) := by
  classical
  simpa only [CodexW1302.b, sum_filter, Nat.cast_add, Nat.cast_one] using
    (CodexW1302.sums (n + 1) γ h0 h1).2

/-! ## Assembly -/

theorem Phi_nonneg {N : ℕ} (p : Fin N → ℝ × ℝ) (n i j : ℕ) : 0 ≤ Phi p n i j := by
  unfold Phi
  apply Finset.prod_nonneg
  intro k hk
  have h := (abs_le.mp (f_abs_le p n k i j)).1
  linarith

theorem gsum_Phi {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) : gsum n (Phi p n) = 4 ^ (n + 1) := by
  classical
  have hexp (i j : ℕ) : Phi p n i j =
      ∑ S ∈ (range (n + 1)).powerset, (1 / 4 : ℝ) ^ S.card * F p n S i j := by
    exact prod_expand (fun k => f p n k i j) (1 / 4) (range (n + 1))
  calc
    gsum n (Phi p n) =
        ∑ S ∈ (range (n + 1)).powerset,
          (1 / 4 : ℝ) ^ S.card * gsum n (F p n S) := by
      simp only [gsum, hexp, Finset.mul_sum]
      simp_rw [Finset.sum_comm (s := range (2 ^ (n + 1)))
        (t := (range (n + 1)).powerset)]
    _ = (1 / 4 : ℝ) ^ (∅ : Finset ℕ).card * gsum n (F p n ∅) := by
      apply Finset.sum_eq_single ∅
      · intro S hS hne
        rw [gsum_F_eq_zero p n S (Finset.mem_powerset.mp hS)
          (Finset.nonempty_iff_ne_empty.mpr hne), mul_zero]
      · simp
    _ = 4 ^ (n + 1) := by
      simp only [Finset.card_empty, pow_zero, one_mul, F, Finset.prod_empty,
        gsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
        Nat.cast_pow, Nat.cast_ofNat, mul_one]
      rw [← mul_pow]
      norm_num

namespace CodexW93042

theorem split_sum (s : Finset ℕ) (v : Finset ℕ → ℝ) :
    (∑ S ∈ s.powerset, v S) = v ∅ + (∑ k ∈ s, v {k}) +
      ∑ S ∈ s.powerset.filter (fun S => 2 ≤ S.card), v S := by
  classical
  have hone : s.powerset.filter (fun S => S.card = 1) = s.powersetCard 1 := by
    ext S
    simp
  have he : (∑ S ∈ s.powerset, if S = ∅ then v S else 0) = v ∅ := by
    simp
  have hsingle : (∑ S ∈ s.powerset, if S.card = 1 then v S else 0) =
      ∑ k ∈ s, v {k} := by
    rw [← Finset.sum_filter, hone, Finset.powersetCard_one]
    simp
  rw [← he, ← hsingle, Finset.sum_filter, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S hS
  by_cases hzero : S = ∅
  · simp [hzero]
  · by_cases hcard : S.card = 1
    · simp [hzero, hcard]
    · have htwo : 2 ≤ S.card := by
        have := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hzero)
        omega
      simp [hzero, hcard, htwo]

theorem grid_sum (n : ℕ) (s : Finset (Finset ℕ))
    (c : Finset ℕ → ℝ) (g : Finset ℕ → ℕ → ℕ → ℝ) :
    gsum n (fun i j => ∑ S ∈ s, c S * g S i j) =
      ∑ S ∈ s, c S * gsum n (g S) := by
  unfold gsum
  calc
    _ = ∑ i ∈ range (2 ^ (n + 1)), ∑ S ∈ s,
        ∑ j ∈ range (2 ^ (n + 1)), c S * g S i j := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Finset.sum_comm
    _ = ∑ S ∈ s, ∑ i ∈ range (2 ^ (n + 1)),
        ∑ j ∈ range (2 ^ (n + 1)), c S * g S i j := Finset.sum_comm
    _ = _ := by simp_rw [← Finset.mul_sum]

end CodexW93042

theorem T_lower {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (h2 : 2 * N ≤ 2 ^ n) :
    ((n : ℝ) + 1) * N * 2 ^ n / 96 ≤ gsum n (fun i j => D p n i j * (Phi p n i j - 1)) := by
  classical
  let v : Finset ℕ → ℝ := fun S =>
    (1 / 4 : ℝ) ^ S.card * gsum n (fun i j => D p n i j * F p n S i j)
  have hexpand : gsum n (fun i j => D p n i j * Phi p n i j) =
      ∑ S ∈ (range (n + 1)).powerset, v S := by
    have hpoint (i j : ℕ) : D p n i j * Phi p n i j =
        ∑ S ∈ (range (n + 1)).powerset,
          (1 / 4 : ℝ) ^ S.card * (D p n i j * F p n S i j) := by
      unfold Phi
      rw [prod_expand, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro S hS
      unfold F
      ring
    simp_rw [hpoint]
    exact CodexW93042.grid_sum n _ _ _
  have htotal : gsum n (fun i j => D p n i j * (Phi p n i j - 1)) =
      (∑ k ∈ range (n + 1), v {k}) +
        ∑ S ∈ (range (n + 1)).powerset.filter (fun S => 2 ≤ S.card), v S := by
    have hempty : v ∅ = gsum n (D p n) := by simp [v, F]
    have hsub : gsum n (fun i j => D p n i j * (Phi p n i j - 1)) =
        gsum n (fun i j => D p n i j * Phi p n i j) - gsum n (D p n) := by
      simp [gsum, mul_sub, Finset.sum_sub_distrib]
    rw [hsub, hexpand, CodexW93042.split_sum, hempty]
    ring
  have h2r : 2 * (N : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast h2
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hsingle : ((n : ℝ) + 1) * N * 2 ^ n / 32 ≤
      ∑ k ∈ range (n + 1), v {k} := by
    have heach (k : ℕ) (hk : k ∈ range (n + 1)) :
        (N : ℝ) * 2 ^ n / 32 ≤ v {k} := by
      have hkn : k ≤ n := by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hk)
      have he := nEmpty_ge p n k hkn
      have hmul := mul_le_mul_of_nonneg_left he hN
      have hmul2 := mul_le_mul_of_nonneg_left h2r hN
      simp only [v, Finset.card_singleton, pow_one, F, Finset.prod_singleton]
      rw [gsum_D_f p n k hkn]
      nlinarith
    have hh := Finset.sum_le_sum heach
    simpa [Finset.sum_const, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      mul_assoc, mul_div_assoc] using hh
  have htail : -(((n : ℝ) + 1) * N * 2 ^ n / 48) ≤
      ∑ S ∈ (range (n + 1)).powerset.filter (fun S => 2 ≤ S.card), v S := by
    have heach (S : Finset ℕ)
        (hS : S ∈ (range (n + 1)).powerset.filter (fun S => 2 ≤ S.card)) :
        -((N : ℝ) * 2 ^ n / 4) * ((1 / 4 : ℝ) ^ S.card * spreadW S) ≤ v S := by
      obtain ⟨hsub, hcard⟩ := Finset.mem_filter.mp hS
      have hne : S.Nonempty := Finset.card_pos.mp (by omega)
      have habs := gsum_D_F_le p n S (Finset.mem_powerset.mp hsub) hne
      have hlow := (abs_le.mp habs).1
      have hmul := mul_le_mul_of_nonneg_left hlow
        (show 0 ≤ (1 / 4 : ℝ) ^ S.card by positivity)
      dsimp [v]
      nlinarith
    have hh := Finset.sum_le_sum heach
    rw [← Finset.mul_sum] at hh
    have hc := comb_bound n (1 / 4 : ℝ) (by norm_num) (by norm_num)
    have hm := mul_le_mul_of_nonpos_left hc
      (show -((N : ℝ) * 2 ^ n / 4) ≤ 0 from neg_nonpos.mpr (by positivity))
    calc
      _ = -((N : ℝ) * 2 ^ n / 4) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ 2 / (1 - 1 / 4)) := by ring
      _ ≤ _ := hm
      _ ≤ _ := hh
  rw [htotal]
  linarith

theorem T_upper {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (m : ℝ)
    (hm : ∀ i ∈ range (2 ^ (n + 1)), ∀ j ∈ range (2 ^ (n + 1)), |D p n i j| < m) :
    gsum n (fun i j => D p n i j * (Phi p n i j - 1)) < 2 * 4 ^ (n + 1) * m := by
  have hne : (range (2 ^ (n + 1))).Nonempty := by
    exact ⟨0, mem_range.mpr (by positivity)⟩
  have hcell : ∀ i ∈ range (2 ^ (n + 1)), ∀ j ∈ range (2 ^ (n + 1)),
      D p n i j * (Phi p n i j - 1) < m * (Phi p n i j + 1) := by
    intro i hi j hj
    have hphi := Phi_nonneg p n i j
    have habs : |Phi p n i j - 1| ≤ Phi p n i j + 1 := by
      apply abs_le.mpr
      constructor <;> linarith
    calc
      D p n i j * (Phi p n i j - 1)
          ≤ |D p n i j * (Phi p n i j - 1)| := le_abs_self _
      _ = |D p n i j| * |Phi p n i j - 1| := abs_mul _ _
      _ ≤ |D p n i j| * (Phi p n i j + 1) :=
        mul_le_mul_of_nonneg_left habs (abs_nonneg _)
      _ < m * (Phi p n i j + 1) :=
        mul_lt_mul_of_pos_right (hm i hi j hj) (by linarith)
  have hcount : gsum n (fun _ _ => (1 : ℝ)) = 4 ^ (n + 1) := by
    simp only [gsum, sum_const, card_range, nsmul_eq_mul, mul_one,
      Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_pow]
    norm_num
  calc
    gsum n (fun i j => D p n i j * (Phi p n i j - 1))
        < gsum n (fun i j => m * (Phi p n i j + 1)) := by
      apply Finset.sum_lt_sum_of_nonempty hne
      intro i hi
      exact Finset.sum_lt_sum_of_nonempty hne (fun j hj => hcell i hi j hj)
    _ = m * (gsum n (Phi p n) + gsum n (fun _ _ => (1 : ℝ))) := by
      simp only [gsum, mul_add, sum_add_distrib, mul_sum, mul_one]
    _ = 2 * 4 ^ (n + 1) * m := by
      rw [gsum_Phi, hcount]
      ring

/-- Halász's form of Schmidt's theorem on the grid: some anchored box has counting discrepancy at
least `(n + 1)/3072`. -/
theorem exists_big_D {N : ℕ} (p : Fin N → ℝ × ℝ) (n : ℕ) (h2 : 2 * N ≤ 2 ^ n)
    (h4 : 2 ^ n ≤ 4 * N) :
    ∃ i ∈ range (2 ^ (n + 1)), ∃ j ∈ range (2 ^ (n + 1)), ((n : ℝ) + 1) / 3072 ≤ |D p n i j| := by
  by_contra h
  push Not at h
  have hl := T_lower p n h2
  have hu := T_upper p n (((n : ℝ) + 1) / 3072) h
  have hp : (4 : ℝ) ^ (n + 1) = 4 * (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
    rw [pow_succ, show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
    ring
  rw [hp] at hu
  have h4r : (2 : ℝ) ^ n ≤ 4 * (N : ℝ) := by
    exact_mod_cast h4
  have hm := mul_le_mul_of_nonneg_left h4r
    (show 0 ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ n by positivity)
  nlinarith

/-! ## Headline: Schmidt's theorem for anchored boxes -/

theorem pow_bracket (N : ℕ) (hN : 1 ≤ N) :
    2 * N ≤ 2 ^ (Nat.log 2 N + 2) ∧ 2 ^ (Nat.log 2 N + 2) ≤ 4 * N := by
  have hlo := Nat.pow_log_le_self 2 (show N ≠ 0 by omega)
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) N
  simp only [Nat.succ_eq_add_one, pow_succ] at hhi
  rw [show Nat.log 2 N + 2 = (Nat.log 2 N + 1) + 1 by omega]
  simp only [pow_succ]
  constructor <;> omega

theorem u_pos_lt (n i : ℕ) (hi : i < 2 ^ (n + 1)) : 0 < u n i ∧ u n i < 1 := by
  have hi' : (i : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast (Nat.succ_le_of_lt hi)
  unfold u
  constructor
  · positivity
  · apply (div_lt_one (by positivity : (0 : ℝ) < 2 ^ (n + 2))).2
    rw [show n + 2 = (n + 1) + 1 by omega, pow_succ]
    linarith

open Classical in
/-- **Schmidt's theorem** (Halász's proof). Among any `N ≥ 1` points of the plane, some anchored box
`[0, x] × [0, y]` with `0 < x, y < 1` has counting discrepancy at least `(log₂ N + 3)/3072`. -/
theorem schmidt_anchored {N : ℕ} (p : Fin N → ℝ × ℝ) (hN : 1 ≤ N) :
    ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      ((Nat.log 2 N : ℝ) + 3) / 3072 ≤
        |((univ.filter (fun t => (p t).1 ≤ x ∧ (p t).2 ≤ y)).card : ℝ) - N * (x * y)| := by
  obtain ⟨h2, h4⟩ := pow_bracket N hN
  obtain ⟨i, hi, j, hj, hD⟩ := exists_big_D p (Nat.log 2 N + 2) h2 h4
  rw [Finset.mem_range] at hi hj
  obtain ⟨hx0, hx1⟩ := u_pos_lt _ i hi
  obtain ⟨hy0, hy1⟩ := u_pos_lt _ j hj
  refine ⟨u (Nat.log 2 N + 2) i, u (Nat.log 2 N + 2) j, hx0, hx1, hy0, hy1, ?_⟩
  have hcast : ((Nat.log 2 N + 2 : ℕ) : ℝ) + 1 = (Nat.log 2 N : ℝ) + 3 := by push_cast; ring
  rw [← hcast]
  exact hD

/-! ## Examples -/

/-- The Haar sign of cell `1` at bit `0` is `-1`, and every block corner has sign `+1`. -/
example : hs 0 1 = -1 ∧ hs 3 (5 * 2 ^ 4) = 1 := by
  refine ⟨by norm_num [hs], hs_corner 3 5⟩

/-- Midpoint sums over a Haar block: cells `0, 1` at resolution `2` give `1/4 - 3/4 = -1/2`. -/
example : ∑ r ∈ Finset.range (2 ^ (0 + 1)), u 0 (0 * 2 ^ (0 + 1) + r) * hs 0 (0 * 2 ^ (0 + 1) + r) = -1 / 2 := by
  rw [hs_sum_u]; norm_num

/-- Ten points: some anchored box is off by at least `(3 + 3)/3072 = 1/512` points. -/
example (p : Fin 10 → ℝ × ℝ) : ∃ x y : ℝ, 0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
    ((Nat.log 2 10 : ℝ) + 3) / 3072 ≤
      |((Finset.univ.filter (fun t => (p t).1 ≤ x ∧ (p t).2 ≤ y)).card : ℝ) - (10 : ℕ) * (x * y)| :=
  schmidt_anchored p (by norm_num)

end Discrepancy
