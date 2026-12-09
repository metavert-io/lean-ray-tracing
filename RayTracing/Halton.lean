/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib

/-!
# Halton sequences: radical inverse, b-adic boxes, Halton's discrepancy bound

Toolkit for low-discrepancy sampling (quasi-Monte Carlo sample patterns).

* `radInv b n`: the base-`b` radical inverse `φ_b(n) = ∑ dⱼ b^(-j-1)` (digits of `n` reflected in the
  radix point), defined as `Nat.ofDigits (1/b) (Nat.digits b n) / b`, with the recursion `radInv_rec`,
  the range `[0, 1)`, the digit split `radInv_split`, injectivity, and `pow_mul_radInv_nat`
  (`b^j φ_b(m)` is the `j`-digit reversal of `m < b^j`, a natural number).
* `floor_radInv_eq_iff`: `φ_b(n)` lies in the `b`-adic interval `[c/b^j, (c+1)/b^j)` iff `n` lies in one
  residue class modulo `b^j`.
* Counting: residue classes in windows of `N` consecutive integers (`card_mod_window`), the Chinese
  remainder theorem in residue form (`crt_residue`), elementary boxes of a Halton sequence with pairwise
  coprime bases (`card_elementary_box`: count within 2 of `N · volume` in every window), slabs
  (`card_slab`), and the expansion of products of signed sums of elementary indicators (`prod_expand`).
* One-dimensional `b`-adic decomposition: `[0, β/b^m)` as at most `(b-1)m + 1` disjoint `b`-adic intervals
  (`digit_decomp`), its signed version for `[α, β)` (`coord_decomp`), and truncation errors
  (`ind_lt_approx`, `floor_div_approx`, `coord_error`).
* `abs_prod_sub_prod_le`: `|∏ f − ∏ g| ≤ ∑ |f − g|` for factors of absolute value at most 1.
* Halton's theorem (1960): `box_error` (explicit error `2 ∏ₖ 2((bₖ−1)mₖ+1) + 8s` at levels with
  `N ≤ bₖ^mₖ`) and `halton_discrepancy`: for pairwise coprime bases `bₖ ≥ 2`, every block of `N ≥ 2`
  consecutive Halton points and every box `∏ [lo k, hi k)` in `[0,1]^s` satisfy
  `|#/N − vol| ≤ constC b · (log N)^s / N` (extreme discrepancy, uniform in the starting index).

`import Mathlib` only; no `sorry`. A verbatim copy of this file is the first part of
`proofs/mo_332167.lean`, where `halton_discrepancy` (`s = 1`) gives the upper bound.
-/

namespace Halton

open Finset

/-! ## Radical inverse -/

/-- The radical inverse of `n` in base `b`: with digits `n = ∑ dⱼ bʲ`, it is `∑ dⱼ b^(-j-1)`. -/
noncomputable def radInv (b n : ℕ) : ℝ :=
  Nat.ofDigits ((b : ℝ)⁻¹) (Nat.digits b n) / b

theorem radInv_zero (b : ℕ) : radInv b 0 = 0 := by
  simp [radInv, Nat.ofDigits]

theorem radInv_rec {b : ℕ} (hb : 2 ≤ b) (n : ℕ) :
    radInv b n = (((n % b : ℕ) : ℝ) + radInv b (n / b)) / b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [radInv, Nat.ofDigits]
  · unfold radInv
    rw [Nat.digits_def' (by omega) hn]
    simp only [Nat.ofDigits]
    ring

theorem radInv_nonneg {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : 0 ≤ radInv b n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [radInv, Nat.ofDigits]
    · rw [radInv_rec hb]
      have h := ih (n / b) (Nat.div_lt_self hn (by omega))
      exact div_nonneg (add_nonneg (Nat.cast_nonneg _) h) (Nat.cast_nonneg _)

theorem radInv_lt_one {b : ℕ} (hb : 2 ≤ b) (n : ℕ) : radInv b n < 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [radInv, Nat.ofDigits]
    · rw [radInv_rec hb]
      have h1 := ih (n / b) (Nat.div_lt_self hn (by omega))
      have h3 : n % b + 1 ≤ b := Nat.mod_lt _ (by omega)
      have h2 : ((n % b : ℕ) : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h3
      have hb' : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      rw [div_lt_one hb']
      linarith

theorem radInv_split {b : ℕ} (hb : 2 ≤ b) (j n : ℕ) :
    radInv b n = radInv b (n % b ^ j) + radInv b (n / b ^ j) / (b : ℝ) ^ j := by
  induction j generalizing n with
  | zero => simp [Nat.mod_one, radInv_zero]
  | succ j ih =>
      have hmod : (n % b ^ (j + 1)) % b = n % b := by
        apply Nat.mod_mod_of_dvd
        exact ⟨b ^ j, pow_succ' b j⟩
      have hdiv : (n % b ^ (j + 1)) / b = (n / b) % b ^ j := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have hquot : n / b ^ (j + 1) = n / b / b ^ j := by
        rw [Nat.div_div_eq_div_mul, pow_succ']
      rw [radInv_rec hb n, radInv_rec hb (n % b ^ (j + 1)),
        hmod, hdiv, hquot, ih (n / b), pow_succ]
      ring

/-- For `m < b ^ j`, `b ^ j * radInv b m` is a natural number below `b ^ j`. -/
theorem pow_mul_radInv_nat {b : ℕ} (hb : 2 ≤ b) (j m : ℕ) (hm : m < b ^ j) :
    (b : ℝ) ^ j * radInv b m = (⌊(b : ℝ) ^ j * radInv b m⌋₊ : ℝ) ∧
      ⌊(b : ℝ) ^ j * radInv b m⌋₊ < b ^ j := by
  have hbpos : 0 < b := by omega
  have hbR : 0 < (b : ℝ) := by exact_mod_cast hbpos
  induction j generalizing m with
  | zero =>
      have hm0 : m = 0 := by simpa using hm
      subst m
      simp [radInv_zero]
  | succ j ih =>
      have hdiv : m / b < b ^ j := by
        apply (Nat.div_lt_iff_lt_mul hbpos).2
        simpa [pow_succ] using hm
      obtain ⟨hq, _⟩ := ih (m / b) hdiv
      let q : ℕ := b ^ j * (m % b) + ⌊(b : ℝ) ^ j * radInv b (m / b)⌋₊
      have heq : (b : ℝ) ^ (j + 1) * radInv b m = (q : ℝ) := by
        calc
          (b : ℝ) ^ (j + 1) * radInv b m =
              (b : ℝ) ^ j * (m % b : ℕ) +
                (b : ℝ) ^ j * radInv b (m / b) := by
                  rw [radInv_rec hb, pow_succ]
                  field_simp
                  <;> ring
          _ = (q : ℝ) := by
            simp only [q, Nat.cast_add, Nat.cast_mul, Nat.cast_pow]
            exact congrArg (fun x : ℝ => (b : ℝ) ^ j * (m % b : ℕ) + x) hq
      rw [heq, Nat.floor_natCast]
      refine ⟨rfl, ?_⟩
      have hlt := mul_lt_mul_of_pos_left (radInv_lt_one hb m) (pow_pos hbR (j + 1))
      have hqbound : (q : ℝ) < (b : ℝ) ^ (j + 1) := by
        simpa only [mul_one, heq] using hlt
      exact_mod_cast hqbound

theorem radInv_injective {b : ℕ} (hb : 2 ≤ b) : Function.Injective (radInv b) := by
  have hbpos : 0 < b := by omega
  have hbne : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hbpos)
  have hmul (n : ℕ) :
      (b : ℝ) * radInv b n = (n % b : ℕ) + radInv b (n / b) := by
    calc
      (b : ℝ) * radInv b n = radInv b n * b := mul_comm _ _
      _ = (n % b : ℕ) + radInv b (n / b) :=
        (eq_div_iff hbne).mp (radInv_rec hb n)
  have hfloor (n : ℕ) : ⌊(b : ℝ) * radInv b n⌋₊ = n % b := by
    apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg b) (radInv_nonneg hb n))).2
    rw [hmul n]
    constructor
    · linarith [radInv_nonneg hb (n / b)]
    · linarith [radInv_lt_one hb (n / b)]
  have hbound : ∀ j m m' : ℕ, m < b ^ j → m' < b ^ j →
      radInv b m = radInv b m' → m = m' := by
    intro j
    induction j with
    | zero =>
        intro m m' hm hm' heq
        simp only [pow_zero] at hm hm'
        omega
    | succ j ih =>
        intro m m' hm hm' heq
        have hmod : m % b = m' % b := by
          rw [← hfloor m, ← hfloor m', heq]
        have htail : radInv b (m / b) = radInv b (m' / b) := by
          have h := hmul m
          have h' := hmul m'
          rw [heq, hmod] at h
          linarith
        have hmdiv : m / b < b ^ j := by
          apply (Nat.div_lt_iff_lt_mul hbpos).2
          simpa only [pow_succ] using hm
        have hmdiv' : m' / b < b ^ j := by
          apply (Nat.div_lt_iff_lt_mul hbpos).2
          simpa only [pow_succ] using hm'
        have hdiv := ih (m / b) (m' / b) hmdiv hmdiv' htail
        have h := Nat.div_add_mod m b
        have h' := Nat.div_add_mod m' b
        rw [hdiv, hmod] at h
        omega
  intro m m' heq
  have hpow : m + m' + 1 < b ^ (m + m' + 1) := Nat.lt_pow_self (by omega)
  exact hbound (m + m' + 1) m m' (by omega) (by omega) heq

/-- The `b`-adic interval of level `j` and index `c < b ^ j` is hit by exactly one residue class
modulo `b ^ j`. -/
theorem floor_radInv_eq_iff {b : ℕ} (hb : 2 ≤ b) (j c : ℕ) (hc : c < b ^ j) :
    ∃ r < b ^ j, ∀ n : ℕ, ⌊(b : ℝ) ^ j * radInv b n⌋₊ = c ↔ n % b ^ j = r := by
  have hbpos : 0 < b := by omega
  have hpow : 0 < (b : ℝ) ^ j := pow_pos (by exact_mod_cast hbpos) j
  have hpowne : (b : ℝ) ^ j ≠ 0 := ne_of_gt hpow
  have hnatpow : 0 < b ^ j := pow_pos hbpos j
  let q : ℕ → ℕ := fun m => ⌊(b : ℝ) ^ j * radInv b m⌋₊
  have hq : ∀ m, m < b ^ j →
      (b : ℝ) ^ j * radInv b m = (q m : ℝ) ∧ q m < b ^ j := by
    intro m hm
    exact pow_mul_radInv_nat hb j m hm
  have hqi : ∀ m k, m < b ^ j → k < b ^ j → q m = q k → m = k := by
    intro m k hm hk hmk
    apply radInv_injective hb
    apply mul_left_cancel₀ hpowne
    calc
      (b : ℝ) ^ j * radInv b m = (q m : ℝ) := (hq m hm).1
      _ = (q k : ℝ) := by rw [hmk]
      _ = (b : ℝ) ^ j * radInv b k := (hq k hk).1.symm
  let f : Fin (b ^ j) → Fin (b ^ j) := fun m => ⟨q m, (hq m m.isLt).2⟩
  have hfi : Function.Injective f := by
    intro m k hmk
    apply Fin.ext
    exact hqi m k m.isLt k.isLt (congrArg Fin.val hmk)
  obtain ⟨r, hr⟩ := Finite.surjective_of_injective hfi ⟨c, hc⟩
  have hrc : q r = c := congrArg Fin.val hr
  refine ⟨r, r.isLt, ?_⟩
  intro n
  have hm : n % b ^ j < b ^ j := Nat.mod_lt n hnatpow
  have hsplit : (b : ℝ) ^ j * radInv b n =
      (b : ℝ) ^ j * radInv b (n % b ^ j) + radInv b (n / b ^ j) := by
    rw [radInv_split hb j n]
    field_simp
    <;> ring
  have hfloor : ⌊(b : ℝ) ^ j * radInv b n⌋₊ = q (n % b ^ j) := by
    apply (Nat.floor_eq_iff (mul_nonneg (le_of_lt hpow) (radInv_nonneg hb n))).2
    rw [hsplit, (hq (n % b ^ j) hm).1]
    have hzero := radInv_nonneg hb (n / b ^ j)
    have hone := radInv_lt_one hb (n / b ^ j)
    constructor <;> linarith
  rw [hfloor, ← hrc]
  constructor
  · exact hqi _ _ hm r.isLt
  · intro h
    rw [h]

/-! ## Counting residue classes -/

/-- A residue class in a window of `N` consecutive integers. -/
theorem card_mod_window {M : ℕ} (hM : 0 < M) {r : ℕ} (hr : r < M) (t N : ℕ) :
    |(((Ico t (t + N)).filter (fun i => i % M = r)).card : ℝ) - (N : ℝ) / M| ≤ 2 := by
  have hpos : (0 : ℚ) < M := by exact_mod_cast hM
  let a : ℚ := ((t : ℚ) - r) / M
  let b : ℚ := ((t + N : ℕ) - (r : ℚ)) / M
  have hab : a ≤ b := by
    dsimp [a, b]
    apply div_le_div_of_nonneg_right _ hpos.le
    exact sub_le_sub_right (by exact_mod_cast Nat.le_add_right t N) _
  have hc := Nat.Ico_filter_modEq_card t (t + N) hM r
  simp only [Nat.ModEq, Nat.mod_eq_of_lt hr] at hc
  have hceil : 0 ≤ ⌈b⌉ - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_mono hab)
  change (((Ico t (t + N)).filter (fun i => i % M = r)).card : ℤ) =
    max (⌈b⌉ - ⌈a⌉) 0 at hc
  rw [max_eq_left hceil] at hc
  have hcq : (((Ico t (t + N)).filter (fun i => i % M = r)).card : ℚ) =
      (⌈b⌉ : ℚ) - (⌈a⌉ : ℚ) := by exact_mod_cast hc
  have ha₁ := Int.le_ceil a
  have ha₂ := Int.ceil_lt_add_one a
  have hb₁ := Int.le_ceil b
  have hb₂ := Int.ceil_lt_add_one b
  have hdiff : b - a = (N : ℚ) / M := by
    dsimp [a, b]
    push_cast
    ring
  have hbound : |(((Ico t (t + N)).filter (fun i => i % M = r)).card : ℚ) -
      (N : ℚ) / M| ≤ 2 := by
    rw [hcq, abs_le]
    constructor <;> linarith
  have hreal := (Rat.cast_le (K := ℝ)).2 hbound
  simpa only [Rat.cast_abs, Rat.cast_sub, Rat.cast_natCast, Rat.cast_div,
    Rat.cast_ofNat] using hreal

/-- The Chinese remainder theorem in residue form. -/
theorem crt_residue {s : ℕ} (M : Fin s → ℕ) (hM : ∀ k, 0 < M k)
    (hcop : Pairwise (fun k l => Nat.Coprime (M k) (M l))) (r : Fin s → ℕ)
    (hr : ∀ k, r k < M k) :
    ∃ R < ∏ k, M k, ∀ n : ℕ, (∀ k, n % M k = r k) ↔ n % (∏ k, M k) = R := by
  classical
  let L := (Finset.univ : Finset (Fin s)).toList
  have hL : L.Pairwise (fun k l => Nat.Coprime (M k) (M l)) := by
    apply (Finset.nodup_toList _).pairwise_of_forall_ne
    intro k hk l hl hkl
    exact hcop hkl
  let R := Nat.chineseRemainderOfList r M L hL
  have hRlt : (R : ℕ) < ∏ k, M k := by
    have h := Nat.chineseRemainderOfList_lt_prod r M L hL
      (fun k _ => Nat.ne_of_gt (hM k))
    simpa [R, L, Finset.prod_map_toList] using h
  have hR : ∀ k, (R : ℕ) % M k = r k := by
    intro k
    have h := R.property k (by simp [L])
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt (hr k)] using h
  refine ⟨R, hRlt, ?_⟩
  intro n
  have hp : Nat.ModEq (∏ k, M k) n (R : ℕ) ↔
      ∀ k, Nat.ModEq (M k) n (R : ℕ) := by
    simpa [L, Finset.prod_map_toList] using
      (Nat.modEq_list_map_prod_iff (a := n) (b := (R : ℕ)) hL)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hRlt, hR] using hp.symm

/-- Elementary boxes: the count is within `2` of `N` times the volume. -/
theorem card_elementary_box {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k)
    (hcop : Pairwise (fun k l => Nat.Coprime (b k) (b l))) (j c : Fin s → ℕ)
    (hc : ∀ k, c k < b k ^ j k) (t N : ℕ) :
    |(((Ico t (t + N)).filter
        (fun i => ∀ k, ⌊(b k : ℝ) ^ j k * radInv (b k) i⌋₊ = c k)).card : ℝ)
      - N * ∏ k, ((b k : ℝ) ^ j k)⁻¹| ≤ 2 := by
  classical
  choose r hr heq using fun k => floor_radInv_eq_iff (hb k) (j k) (c k) (hc k)
  have hpos : ∀ k, 0 < b k ^ j k := by
    intro k
    exact pow_pos (lt_of_lt_of_le (by decide : 0 < 2) (hb k)) _
  have hpowcop : Pairwise (fun k l => Nat.Coprime (b k ^ j k) (b l ^ j l)) := by
    intro k l hkl
    exact (hcop hkl).pow _ _
  obtain ⟨R, hR, hcrt⟩ := crt_residue (fun k => b k ^ j k) hpos hpowcop r hr
  have hfilter :
      (Ico t (t + N)).filter
          (fun i => ∀ k, ⌊(b k : ℝ) ^ j k * radInv (b k) i⌋₊ = c k) =
        (Ico t (t + N)).filter (fun i => i % (∏ k, b k ^ j k) = R) := by
    apply Finset.filter_congr
    intro i hi
    exact (forall_congr' (fun k => heq k i)).trans (hcrt i)
  rw [hfilter]
  have hprod : 0 < ∏ k, b k ^ j k := Finset.prod_pos (fun k _ => hpos k)
  simpa only [Nat.cast_prod, Nat.cast_pow, div_eq_mul_inv, Finset.prod_inv_distrib]
    using card_mod_window hprod hR t N

/-- Expanding a product of signed sums of elementary indicators. -/
theorem prod_expand {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k)
    (hcop : Pairwise (fun k l => Nat.Coprime (b k) (b l))) {α : Type*} (F : Fin s → Finset α)
    (lev idx : α → ℕ) (wt : α → ℝ) (hwt : ∀ p, |wt p| ≤ 1)
    (hidx : ∀ k, ∀ p ∈ F k, idx p < b k ^ lev p) (t N : ℕ) :
    |(∑ i ∈ Ico t (t + N), ∏ k, ∑ p ∈ F k,
        wt p * (if ⌊(b k : ℝ) ^ lev p * radInv (b k) i⌋₊ = idx p then (1 : ℝ) else 0))
      - N * ∏ k, ∑ p ∈ F k, wt p * ((b k : ℝ) ^ lev p)⁻¹| ≤ 2 * ∏ k, ((F k).card : ℝ) := by
  classical
  let T := Fintype.piFinset F
  let W : (Fin s → α) → ℝ := fun x => ∏ k, wt (x k)
  let V : (Fin s → α) → ℝ := fun x => ∏ k, ((b k : ℝ) ^ lev (x k))⁻¹
  let C : (Fin s → α) → ℝ := fun x =>
    (((Ico t (t + N)).filter (fun i =>
      ∀ k, ⌊(b k : ℝ) ^ lev (x k) * radInv (b k) i⌋₊ = idx (x k))).card : ℝ)
  have hcount (x : Fin s → α) :
      (∑ i ∈ Ico t (t + N), ∏ k,
        if ⌊(b k : ℝ) ^ lev (x k) * radInv (b k) i⌋₊ = idx (x k)
        then (1 : ℝ) else 0) = C x := by
    simp only [Fintype.prod_boole, C, Finset.natCast_card_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : ∀ k, ⌊(b k : ℝ) ^ lev (x k) * radInv (b k) i⌋₊ = idx (x k)
    · simp [h]
    · simp [h]
  have hsum :
      (∑ i ∈ Ico t (t + N), ∏ k, ∑ p ∈ F k,
        wt p * (if ⌊(b k : ℝ) ^ lev p * radInv (b k) i⌋₊ = idx p
          then (1 : ℝ) else 0)) = ∑ x ∈ T, W x * C x := by
    simp_rw [Finset.prod_univ_sum, Finset.prod_mul_distrib]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro x hx
    rw [← Finset.mul_sum, hcount]
  have hvol :
      (∏ k, ∑ p ∈ F k, wt p * ((b k : ℝ) ^ lev p)⁻¹) =
        ∑ x ∈ T, W x * V x := by
    simp_rw [Finset.prod_univ_sum, Finset.prod_mul_distrib]
    rfl
  have hW (x : Fin s → α) : |W x| ≤ 1 := by
    dsimp [W]
    rw [Finset.abs_prod]
    exact Finset.prod_le_one (fun k _ => abs_nonneg _) (fun k _ => hwt (x k))
  have hC (x : Fin s → α) (hx : x ∈ T) : |C x - N * V x| ≤ 2 := by
    apply card_elementary_box b hb hcop (fun k => lev (x k)) (fun k => idx (x k))
    intro k
    exact hidx k (x k) (Fintype.mem_piFinset.mp hx k)
  rw [hsum, hvol]
  calc
    |(∑ x ∈ T, W x * C x) - N * ∑ x ∈ T, W x * V x| =
        |∑ x ∈ T, W x * (C x - N * V x)| := by
      congr 1
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ ≤ ∑ x ∈ T, |W x * (C x - N * V x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ T, (2 : ℝ) := by
      apply Finset.sum_le_sum
      intro x hx
      rw [abs_mul]
      calc
        |W x| * |C x - N * V x| ≤ 1 * 2 :=
          mul_le_mul (hW x) (hC x hx) (abs_nonneg _) (by norm_num)
        _ = 2 := by norm_num
    _ = 2 * ∏ k, ((F k).card : ℝ) := by
      simp [T, Fintype.card_piFinset, Nat.cast_prod, mul_comm]

/-! ## One-dimensional `b`-adic decomposition -/

theorem ind_lt_step (b q d T : ℕ) (hb : 0 < b) (hd : d < b) :
    (if T < b * q + d then (1 : ℝ) else 0) =
      (if T / b < q then (1 : ℝ) else 0) + ∑ e ∈ range d, if T = b * q + e then (1 : ℝ) else 0 := by
  have hdiv : T / b < q ↔ T < b * q := by
    rw [Nat.div_lt_iff_lt_mul hb, mul_comm]
  simp only [hdiv]
  generalize b * q = M
  by_cases h1 : T < M
  · rw [if_pos h1, if_pos (by omega : T < M + d), Finset.sum_eq_zero]
    · norm_num
    · intro e _
      rw [if_neg (by omega)]
  · rw [if_neg h1, zero_add]
    by_cases h2 : T < M + d
    · rw [if_pos h2, Finset.sum_eq_single (T - M)]
      · rw [if_pos (by omega)]
      · intro e _ he
        rw [if_neg (by omega)]
      · intro hne
        exact absurd (Finset.mem_range.2 (by omega)) hne
    · rw [if_neg h2, Finset.sum_eq_zero]
      intro e he
      have := Finset.mem_range.1 he
      rw [if_neg (by omega)]

theorem floor_pow_succ_div {b : ℕ} (hb : 0 < b) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ⌊(b : ℝ) ^ (m + 1) * x⌋₊ / b = ⌊(b : ℝ) ^ m * x⌋₊ := by
  have hb0 : (b : ℝ) ≠ 0 := by exact_mod_cast hb.ne'
  rw [← Nat.floor_div_natCast]
  congr 1
  rw [div_eq_iff hb0]
  ring

/-- The digit expansion of `[0, β / b ^ m)` into disjoint `b`-adic intervals. -/
theorem digit_decomp {b : ℕ} (hb : 2 ≤ b) (m β : ℕ) (hβ : β ≤ b ^ m) :
    ∃ D : Finset (ℕ × ℕ), D.card ≤ (b - 1) * m + 1 ∧ (∀ p ∈ D, p.1 ≤ m ∧ p.2 < b ^ p.1) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 →
        (if ⌊(b : ℝ) ^ m * x⌋₊ < β then (1 : ℝ) else 0) =
          ∑ p ∈ D, if ⌊(b : ℝ) ^ p.1 * x⌋₊ = p.2 then (1 : ℝ) else 0) ∧
      (β : ℝ) / (b : ℝ) ^ m = ∑ p ∈ D, ((b : ℝ) ^ p.1)⁻¹ := by
  classical
  have hb0 : 0 < b := by omega
  induction m generalizing β with
  | zero =>
      have hβ1 : β ≤ 1 := by simpa using hβ
      by_cases hz : β = 0
      · subst β
        refine ⟨∅, ?_, ?_, ?_, ?_⟩ <;> simp
      · have he : β = 1 := by omega
        subst β
        refine ⟨{(0, 0)}, ?_, ?_, ?_, ?_⟩
        · simp
        · simp
        · intro x hx hx1
          have hf : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr hx1
          rw [Finset.sum_singleton]
          simp [hf]
        · simp
  | succ m ih =>
      let q := β / b
      let d := β % b
      have hd : d < b := Nat.mod_lt β hb0
      have hβeq : β = b * q + d := (Nat.div_add_mod β b).symm
      have hq : q ≤ b ^ m := by
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul hb0).2
        rw [pow_succ] at hβ
        nlinarith
      obtain ⟨D, hcard, hidx, hind, hvol⟩ := ih q hq
      let E : Finset (ℕ × ℕ) := (range d).image (fun e => (m + 1, b * q + e))
      have hinj : Function.Injective (fun e : ℕ => (m + 1, b * q + e)) := by
        intro a c h
        have hs := congrArg Prod.snd h
        dsimp at hs
        omega
      have hdis : Disjoint D E := by
        apply Finset.disjoint_left.mpr
        intro p hp hpE
        obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hpE
        have hlev := (hidx _ hp).1
        dsimp at hlev
        omega
      refine ⟨D ∪ E, ?_, ?_, ?_, ?_⟩
      · have hE : E.card ≤ d := by
          exact (Finset.card_image_le).trans_eq (Finset.card_range d)
        have hc := Finset.card_union_le D E
        rw [Nat.mul_succ]
        omega
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · obtain ⟨hlev, hbound⟩ := hidx p hp
          exact ⟨by omega, hbound⟩
        · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
          have hed : e < d := Finset.mem_range.mp he
          constructor
          · exact le_rfl
          · dsimp
            omega
      · intro x hx hx1
        rw [Finset.sum_union hdis]
        simp only [E, Finset.sum_image (fun a ha c hc h => hinj h)]
        have hs := ind_lt_step b q d ⌊(b : ℝ) ^ (m + 1) * x⌋₊ hb0 hd
        rw [← hβeq, floor_pow_succ_div hb0 m hx, hind x hx hx1] at hs
        exact hs
      · rw [Finset.sum_union hdis]
        simp only [E, Finset.sum_image (fun a ha c hc h => hinj h),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [← hvol]
        have hr : (β : ℝ) = (b : ℝ) * (q : ℝ) + (d : ℝ) := by
          exact_mod_cast hβeq
        have hbR : (b : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb0)
        rw [hr, pow_succ]
        field_simp
        <;> ring

/-- Truncating `[0, u)` at level `m` changes the indicator only on one interval of level `m`. -/
theorem ind_lt_approx {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {u x : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x) :
    |(if x < u then (1 : ℝ) else 0) -
        (if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * u⌋₊ then 1 else 0)| ≤
      if ⌊(b : ℝ) ^ m * x⌋₊ = ⌊(b : ℝ) ^ m * u⌋₊ then 1 else 0 := by
  have hmono : Monotone (fun y : ℝ => ⌊(b : ℝ) ^ m * y⌋₊) := by
    intro y z hyz
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left hyz (by positivity))
  by_cases he : ⌊(b : ℝ) ^ m * x⌋₊ = ⌊(b : ℝ) ^ m * u⌋₊
  · by_cases hxu : x < u <;> simp [he, hxu]
  · by_cases hxu : x < u
    · have hf : ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * u⌋₊ :=
        lt_of_le_of_ne (hmono hxu.le) he
      simp [he, hxu, hf]
    · have hf : ¬ ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * u⌋₊ :=
        not_lt_of_ge (hmono (le_of_not_gt hxu))
      simp [he, hxu, hf]

theorem floor_div_approx {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ u - (⌊(b : ℝ) ^ m * u⌋₊ : ℝ) / (b : ℝ) ^ m ∧
      u - (⌊(b : ℝ) ^ m * u⌋₊ : ℝ) / (b : ℝ) ^ m < ((b : ℝ) ^ m)⁻¹ := by
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hB : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb0 m
  have h1 := Nat.floor_le (mul_nonneg hB.le hu)
  have h2 := Nat.lt_floor_add_one ((b : ℝ) ^ m * u)
  have e : u - (⌊(b : ℝ) ^ m * u⌋₊ : ℝ) / (b : ℝ) ^ m =
      ((b : ℝ) ^ m * u - ⌊(b : ℝ) ^ m * u⌋₊) / (b : ℝ) ^ m := by
    rw [sub_div, mul_div_cancel_left₀ u hB.ne']
  rw [e]
  constructor
  · exact div_nonneg (by linarith) hB.le
  · rw [div_lt_iff₀ hB, inv_mul_cancel₀ hB.ne']
    linarith

theorem floor_le_pow {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {u : ℝ} (hu1 : u ≤ 1) :
    ⌊(b : ℝ) ^ m * u⌋₊ ≤ b ^ m := by
  have hB : (0 : ℝ) ≤ (b : ℝ) ^ m := by positivity
  have h : (b : ℝ) ^ m * u ≤ ((b ^ m : ℕ) : ℝ) := by
    push_cast
    exact mul_le_of_le_one_right hB hu1
  calc ⌊(b : ℝ) ^ m * u⌋₊ ≤ ⌊((b ^ m : ℕ) : ℝ)⌋₊ := Nat.floor_mono h
    _ = b ^ m := Nat.floor_natCast _

/-- Points of a window whose coordinate lies in one interval of level `m`. -/
theorem card_slab {b : ℕ} (hb : 2 ≤ b) (m c t N : ℕ) :
    (((Ico t (t + N)).filter (fun i => ⌊(b : ℝ) ^ m * radInv b i⌋₊ = c)).card : ℝ) ≤
      (N : ℝ) / (b : ℝ) ^ m + 2 := by
  have hbpos : 0 < b := by omega
  have hpow : 0 < (b : ℝ) ^ m := pow_pos (by exact_mod_cast hbpos) _
  by_cases hc : c < b ^ m
  · obtain ⟨r, hr, hres⟩ := floor_radInv_eq_iff hb m c hc
    have hfilter :
        (Ico t (t + N)).filter (fun i => ⌊(b : ℝ) ^ m * radInv b i⌋₊ = c) =
          (Ico t (t + N)).filter (fun i => i % b ^ m = r) := by
      apply Finset.filter_congr
      intro i hi
      exact hres i
    rw [hfilter]
    have hcount := (abs_le.mp (card_mod_window (pow_pos hbpos m) hr t N)).2
    simp only [Nat.cast_pow] at hcount
    linarith
  · have hempty :
        (Ico t (t + N)).filter (fun i => ⌊(b : ℝ) ^ m * radInv b i⌋₊ = c) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro i hi heq
      have hlt : ⌊(b : ℝ) ^ m * radInv b i⌋₊ < b ^ m := by
        apply (Nat.floor_lt (mul_nonneg (le_of_lt hpow) (radInv_nonneg hb i))).mpr
        simpa only [Nat.cast_pow, mul_one] using
          (mul_lt_mul_of_pos_left (radInv_lt_one hb i) hpow)
      exact hc (heq ▸ hlt)
    rw [hempty]
    simp only [Finset.card_empty, Nat.cast_zero]
    positivity

theorem abs_prod_sub_prod_le {ι : Type*} (S : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ S, |f i| ≤ 1) (hg : ∀ i ∈ S, |g i| ≤ 1) :
    |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| ≤ ∑ i ∈ S, |f i - g i| := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hfa := hf a (Finset.mem_insert_self a S)
    have hga := hg a (Finset.mem_insert_self a S)
    have ih' := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (fun i hi => hg i (Finset.mem_insert_of_mem hi))
    have hP : |∏ i ∈ S, f i| ≤ 1 := by
      rw [Finset.abs_prod]
      exact Finset.prod_le_one (fun i _ => abs_nonneg _)
        (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    calc |f a * ∏ i ∈ S, f i - g a * ∏ i ∈ S, g i|
        = |(f a - g a) * ∏ i ∈ S, f i + g a * ((∏ i ∈ S, f i) - ∏ i ∈ S, g i)| := by
          congr 1
          ring
      _ ≤ |f a - g a| * |∏ i ∈ S, f i| + |g a| * |(∏ i ∈ S, f i) - ∏ i ∈ S, g i| := by
          rw [← abs_mul, ← abs_mul]
          exact abs_add_le _ _
      _ ≤ |f a - g a| * 1 + 1 * ∑ i ∈ S, |f i - g i| := by
          gcongr
      _ = |f a - g a| + ∑ i ∈ S, |f i - g i| := by ring

theorem log_bound {b N : ℕ} (hb : 2 ≤ b) (hN : 2 ≤ N) :
    ((Nat.log b N + 1 : ℕ) : ℝ) ≤ 2 / Real.log 2 * Real.log N := by
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb : Real.log 2 ≤ Real.log b :=
    Real.log_le_log (by norm_num) hbR
  have hlogN : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) hNR
  have hpow : (b : ℝ) ^ Nat.log b N ≤ N := by
    exact_mod_cast Nat.pow_log_le_self b (by omega : N ≠ 0)
  have hpowlog := Real.log_le_log (pow_pos (by linarith : (0 : ℝ) < b) _) hpow
  rw [Real.log_pow] at hpowlog
  have hmul : (Nat.log b N : ℝ) * Real.log 2 ≤ Real.log N :=
    (mul_le_mul_of_nonneg_left hlogb (Nat.cast_nonneg _)).trans hpowlog
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ htwo).2
  push_cast
  nlinarith

/-! ## Signed decomposition of `[α, β)` -/

/-- Level of an index (both summands carry a pair `(level, index)`). -/
def slev : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ := Sum.elim Prod.fst Prod.fst

/-- Index of an interval. -/
def sidx : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℕ := Sum.elim Prod.snd Prod.snd

/-- Sign: `+1` on the left summand, `-1` on the right one. -/
noncomputable def swt : (ℕ × ℕ) ⊕ (ℕ × ℕ) → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem coord_decomp {b : ℕ} (hb : 2 ≤ b) (m α β : ℕ) (hα : α ≤ b ^ m) (hβ : β ≤ b ^ m) :
    ∃ F : Finset ((ℕ × ℕ) ⊕ (ℕ × ℕ)), (F.card : ℝ) ≤ 2 * (((b - 1) * m + 1 : ℕ) : ℝ) ∧
      (∀ p ∈ F, sidx p < b ^ slev p) ∧
      (∀ x : ℝ, 0 ≤ x → x < 1 →
        (if ⌊(b : ℝ) ^ m * x⌋₊ < β then (1 : ℝ) else 0) -
            (if ⌊(b : ℝ) ^ m * x⌋₊ < α then (1 : ℝ) else 0) =
          ∑ p ∈ F, swt p * (if ⌊(b : ℝ) ^ slev p * x⌋₊ = sidx p then (1 : ℝ) else 0)) ∧
      ((β : ℝ) - α) / (b : ℝ) ^ m = ∑ p ∈ F, swt p * ((b : ℝ) ^ slev p)⁻¹ := by
  classical
  obtain ⟨Dβ, hcβ, hpβ, hiβ, hvβ⟩ := digit_decomp hb m β hβ
  obtain ⟨Dα, hcα, hpα, hiα, hvα⟩ := digit_decomp hb m α hα
  refine ⟨Dβ.disjSum Dα, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_disjSum, Nat.cast_add]
    have hcβ' : (Dβ.card : ℝ) ≤ (((b - 1) * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcβ
    have hcα' : (Dα.card : ℝ) ≤ (((b - 1) * m + 1 : ℕ) : ℝ) := by
      exact_mod_cast hcα
    linarith
  · intro p hp
    cases p with
    | inl p =>
      simpa [sidx, slev] using (hpβ p (Finset.inl_mem_disjSum.mp hp)).2
    | inr p =>
      simpa [sidx, slev] using (hpα p (Finset.inr_mem_disjSum.mp hp)).2
  · intro x hx hx1
    rw [hiβ x hx hx1, hiα x hx hx1, Finset.sum_disjSum]
    simp only [swt, slev, sidx, Sum.elim_inl, Sum.elim_inr, one_mul,
      neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
    rfl
  · rw [sub_div, hvβ, hvα, Finset.sum_disjSum]
    simp [swt, slev, Finset.sum_neg_distrib, sub_eq_add_neg]

/-! ## Boxes -/

theorem card_filter_eq_sum_prod {s : ℕ} (S : Finset ℕ) (P : Fin s → ℕ → Prop)
    [∀ k, DecidablePred (P k)] :
    (((S.filter (fun i => ∀ k, P k i)).card : ℕ) : ℝ) =
      ∑ i ∈ S, ∏ k, if P k i then (1 : ℝ) else 0 := by
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.prod_boole]
  simp

/-- One coordinate of a box `[lo, hi)` against its truncation `[⌊b^m lo⌋, ⌊b^m hi⌋)` at level `m`. -/
theorem coord_error {b : ℕ} (hb : 2 ≤ b) (m : ℕ) {lo hi x : ℝ} (hlo : 0 ≤ lo) (hlh : lo ≤ hi)
    (hx : 0 ≤ x) :
    |(if lo ≤ x ∧ x < hi then (1 : ℝ) else 0) -
        ((if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * hi⌋₊ then (1 : ℝ) else 0) -
          (if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * lo⌋₊ then (1 : ℝ) else 0))| ≤
      (if ⌊(b : ℝ) ^ m * x⌋₊ = ⌊(b : ℝ) ^ m * hi⌋₊ then (1 : ℝ) else 0) +
        (if ⌊(b : ℝ) ^ m * x⌋₊ = ⌊(b : ℝ) ^ m * lo⌋₊ then (1 : ℝ) else 0) ∧
    |(if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * hi⌋₊ then (1 : ℝ) else 0) -
        (if ⌊(b : ℝ) ^ m * x⌋₊ < ⌊(b : ℝ) ^ m * lo⌋₊ then (1 : ℝ) else 0)| ≤ 1 := by
  have hind : (if lo ≤ x ∧ x < hi then (1 : ℝ) else 0) =
      (if x < hi then (1 : ℝ) else 0) - (if x < lo then (1 : ℝ) else 0) := by
    by_cases hxl : x < lo
    · have hnl : ¬ lo ≤ x := not_le.mpr hxl
      have hxh : x < hi := lt_of_lt_of_le hxl hlh
      simp [hxl, hnl, hxh]
    · have hlx : lo ≤ x := le_of_not_gt hxl
      simp [hxl, hlx]
  have hhi := ind_lt_approx hb m (hlo.trans hlh) hx
  have hlow := ind_lt_approx hb m hlo hx
  constructor
  · rw [hind]
    obtain ⟨hhi₁, hhi₂⟩ := abs_le.mp hhi
    obtain ⟨hlo₁, hlo₂⟩ := abs_le.mp hlow
    apply abs_le.mpr
    constructor <;> linarith
  · split_ifs <;> norm_num

/-- The box error at levels `m k` with `N ≤ b k ^ m k`. -/
theorem box_error {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k)
    (hcop : Pairwise (fun k l => Nat.Coprime (b k) (b l))) (m : Fin s → ℕ) (t N : ℕ)
    (hN : ∀ k, N ≤ b k ^ m k) (lo hi : Fin s → ℝ)
    (hbox : ∀ k, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ 1) :
    |(((Ico t (t + N)).filter
        (fun i => ∀ k, lo k ≤ radInv (b k) i ∧ radInv (b k) i < hi k)).card : ℝ)
      - N * ∏ k, (hi k - lo k)| ≤ 2 * (∏ k, (2 * (((b k - 1) * m k + 1 : ℕ) : ℝ))) + 8 * s := by
  classical
  let A : Fin s → ℕ := fun k => ⌊(b k : ℝ) ^ m k * lo k⌋₊
  let B : Fin s → ℕ := fun k => ⌊(b k : ℝ) ^ m k * hi k⌋₊
  let T : Fin s → ℕ → ℕ := fun k i => ⌊(b k : ℝ) ^ m k * radInv (b k) i⌋₊
  let f : Fin s → ℕ → ℝ := fun k i =>
    if lo k ≤ radInv (b k) i ∧ radInv (b k) i < hi k then 1 else 0
  let g : Fin s → ℕ → ℝ := fun k i =>
    (if T k i < B k then 1 else 0) - (if T k i < A k then 1 else 0)
  let h : Fin s → ℕ → ℝ := fun k i =>
    (if T k i = B k then 1 else 0) + (if T k i = A k then 1 else 0)
  let v : Fin s → ℝ := fun k => hi k - lo k
  let w : Fin s → ℝ := fun k => ((B k : ℝ) - A k) / (b k : ℝ) ^ m k
  have hp (k : Fin s) : 0 < (b k : ℝ) ^ m k := by
    have : 0 < (b k : ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) (hb k))
    positivity
  have hn (k : Fin s) : (N : ℝ) ≤ (b k : ℝ) ^ m k := by
    exact_mod_cast hN k
  have hd (k : Fin s) : (N : ℝ) / (b k : ℝ) ^ m k ≤ 1 :=
    (div_le_one (hp k)).2 (hn k)
  have hA (k : Fin s) : A k ≤ b k ^ m k :=
    floor_le_pow (hb k) (m k) (le_trans (hbox k).2.1 (hbox k).2.2)
  have hB (k : Fin s) : B k ≤ b k ^ m k :=
    floor_le_pow (hb k) (m k) (hbox k).2.2
  have hAB (k : Fin s) : A k ≤ B k :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (hbox k).2.1 (le_of_lt (hp k)))
  have hfg (k : Fin s) (i : ℕ) : |f k i - g k i| ≤ h k i ∧ |g k i| ≤ 1 :=
    coord_error (hb k) (m k) (hbox k).1 (hbox k).2.1 (radInv_nonneg (hb k) i)
  have hf (k : Fin s) (i : ℕ) : |f k i| ≤ 1 := by
    dsimp [f]
    split_ifs <;> norm_num
  have hs (k : Fin s) : ∑ i ∈ Ico t (t + N), h k i ≤ 6 := by
    have h1 := card_slab (hb k) (m k) (B k) t N
    have h2 := card_slab (hb k) (m k) (A k) t N
    have heq : (∑ i ∈ Ico t (t + N), h k i) =
        (((Ico t (t + N)).filter (fun i => T k i = B k)).card : ℝ) +
        (((Ico t (t + N)).filter (fun i => T k i = A k)).card : ℝ) := by
      simp [h, Finset.sum_add_distrib]
    rw [heq]
    change (((Ico t (t + N)).filter (fun i => T k i = B k)).card : ℝ) ≤ _ at h1
    change (((Ico t (t + N)).filter (fun i => T k i = A k)).card : ℝ) ≤ _ at h2
    linarith [hd k]
  have hcount : |(∑ i ∈ Ico t (t + N), ∏ k, f k i) -
      ∑ i ∈ Ico t (t + N), ∏ k, g k i| ≤ 6 * (s : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i ∈ Ico t (t + N), |(∏ k, f k i) - ∏ k, g k i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Ico t (t + N), ∑ k, h k i := by
        apply Finset.sum_le_sum
        intro i hi
        exact (abs_prod_sub_prod_le univ (fun k => f k i) (fun k => g k i)
          (fun k _ => hf k i) (fun k _ => (hfg k i).2)).trans
          (Finset.sum_le_sum (fun k _ => (hfg k i).1))
      _ = ∑ k, ∑ i ∈ Ico t (t + N), h k i := Finset.sum_comm
      _ ≤ ∑ _k : Fin s, (6 : ℝ) := Finset.sum_le_sum (fun k _ => hs k)
      _ = 6 * (s : ℝ) := by simp; ring
  have hex (k : Fin s) := coord_decomp (hb k) (m k) (A k) (B k) (hA k) (hB k)
  choose F hFc hFi hFg hFw using hex
  have hweight : ∀ p, |swt p| ≤ 1 := by
    intro p
    cases p <;> simp [swt]
  have hgexp (k : Fin s) (i : ℕ) : g k i =
      ∑ p ∈ F k, swt p *
        (if ⌊(b k : ℝ) ^ slev p * radInv (b k) i⌋₊ = sidx p then (1 : ℝ) else 0) :=
    hFg k (radInv (b k) i) (radInv_nonneg (hb k) i) (radInv_lt_one (hb k) i)
  have hwexp (k : Fin s) : w k = ∑ p ∈ F k, swt p * ((b k : ℝ) ^ slev p)⁻¹ := hFw k
  have hexp : |(∑ i ∈ Ico t (t + N), ∏ k, g k i) - N * ∏ k, w k| ≤
      2 * (∏ k, (2 * (((b k - 1) * m k + 1 : ℕ) : ℝ))) := by
    calc
      _ = |(∑ i ∈ Ico t (t + N), ∏ k, ∑ p ∈ F k, swt p *
          (if ⌊(b k : ℝ) ^ slev p * radInv (b k) i⌋₊ = sidx p then (1 : ℝ) else 0)) -
          N * ∏ k, ∑ p ∈ F k, swt p * ((b k : ℝ) ^ slev p)⁻¹| := by
        simp_rw [hgexp, hwexp]
      _ ≤ 2 * ∏ k, ((F k).card : ℝ) := prod_expand b hb hcop F slev sidx swt hweight hFi t N
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Finset.prod_le_prod (fun k _ => Nat.cast_nonneg _) (fun k _ => hFc k)) (by norm_num)
  have hv (k : Fin s) : |v k| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr (hbox k).2.1)]
    linarith [(hbox k).1, (hbox k).2.2]
  have hw (k : Fin s) : |w k| ≤ 1 := by
    have hab : (A k : ℝ) ≤ B k := by exact_mod_cast hAB k
    have hbb : (B k : ℝ) ≤ (b k : ℝ) ^ m k := by exact_mod_cast hB k
    have hw0 : 0 ≤ w k := div_nonneg (sub_nonneg.mpr hab) (le_of_lt (hp k))
    rw [abs_of_nonneg hw0]
    apply (div_le_one (hp k)).2
    linarith [Nat.cast_nonneg (A k) (α := ℝ)]
  have hvw (k : Fin s) : |v k - w k| ≤ 2 / (b k : ℝ) ^ m k := by
    have hlo := floor_div_approx (hb k) (m k) (hbox k).1
    have hhi := floor_div_approx (hb k) (m k) (le_trans (hbox k).1 (hbox k).2.1)
    change 0 ≤ lo k - (A k : ℝ) / (b k : ℝ) ^ m k ∧
      lo k - (A k : ℝ) / (b k : ℝ) ^ m k < ((b k : ℝ) ^ m k)⁻¹ at hlo
    change 0 ≤ hi k - (B k : ℝ) / (b k : ℝ) ^ m k ∧
      hi k - (B k : ℝ) / (b k : ℝ) ^ m k < ((b k : ℝ) ^ m k)⁻¹ at hhi
    dsimp [v, w]
    rw [sub_div]
    apply abs_le.mpr
    simp only [div_eq_mul_inv] at hlo hhi ⊢
    constructor <;> linarith [inv_pos.mpr (hp k)]
  have hvol : |(N : ℝ) * (∏ k, v k) - N * ∏ k, w k| ≤ 2 * (s : ℝ) := by
    rw [← mul_sub, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
    calc
      _ ≤ (N : ℝ) * ∑ k, |v k - w k| :=
        mul_le_mul_of_nonneg_left
          (abs_prod_sub_prod_le univ v w (fun k _ => hv k) (fun k _ => hw k))
          (Nat.cast_nonneg N)
      _ = ∑ k, (N : ℝ) * |v k - w k| := Finset.mul_sum ..
      _ ≤ ∑ _k : Fin s, (2 : ℝ) := by
        apply Finset.sum_le_sum
        intro k hk
        calc
          (N : ℝ) * |v k - w k| ≤ N * (2 / (b k : ℝ) ^ m k) :=
            mul_le_mul_of_nonneg_left (hvw k) (Nat.cast_nonneg N)
          _ = 2 * ((N : ℝ) / (b k : ℝ) ^ m k) := by ring
          _ ≤ 2 := by linarith [hd k]
      _ = 2 * (s : ℝ) := by simp; ring
  rw [card_filter_eq_sum_prod]
  change |(∑ i ∈ Ico t (t + N), ∏ k, f k i) - N * ∏ k, v k| ≤ _
  have htri := abs_add_three
    ((∑ i ∈ Ico t (t + N), ∏ k, f k i) - ∑ i ∈ Ico t (t + N), ∏ k, g k i)
    ((∑ i ∈ Ico t (t + N), ∏ k, g k i) - N * ∏ k, w k)
    ((N : ℝ) * (∏ k, w k) - N * ∏ k, v k)
  rw [abs_sub_comm ((N : ℝ) * ∏ k, w k)] at htri
  have heq : ((∑ i ∈ Ico t (t + N), ∏ k, f k i) - ∑ i ∈ Ico t (t + N), ∏ k, g k i) +
      ((∑ i ∈ Ico t (t + N), ∏ k, g k i) - N * ∏ k, w k) +
      ((N : ℝ) * (∏ k, w k) - N * ∏ k, v k) =
      (∑ i ∈ Ico t (t + N), ∏ k, f k i) - N * ∏ k, v k := by ring
  rw [heq] at htri
  linarith

/-- The constant of the final bound. -/
noncomputable def constC {s : ℕ} (b : Fin s → ℕ) : ℝ :=
  2 * (∏ k, (4 * (b k : ℝ) / Real.log 2)) + 8 * s / Real.log 2 ^ s

theorem final_estimate {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k) {N : ℕ} (hN : 2 ≤ N) :
    2 * (∏ k, (2 * (((b k - 1) * (Nat.log (b k) N + 1) + 1 : ℕ) : ℝ))) + 8 * s ≤
      constC b * Real.log N ^ s := by
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogN : Real.log 2 ≤ Real.log N :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hfactor (k : Fin s) :
      2 * (((b k - 1) * (Nat.log (b k) N + 1) + 1 : ℕ) : ℝ) ≤
        (4 * (b k : ℝ) / Real.log 2) * Real.log N := by
    have hbase : b k - 1 + 1 = b k := Nat.sub_add_cancel (by have := hb k; omega)
    have hnat : (b k - 1) * (Nat.log (b k) N + 1) + 1 ≤
        b k * (Nat.log (b k) N + 1) := by
      nlinarith
    have hcast : (((b k - 1) * (Nat.log (b k) N + 1) + 1 : ℕ) : ℝ) ≤
        (b k : ℝ) * ((Nat.log (b k) N + 1 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    calc
      _ ≤ 2 * ((b k : ℝ) * ((Nat.log (b k) N + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcast (by norm_num)
      _ ≤ 2 * ((b k : ℝ) * (2 / Real.log 2 * Real.log N)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (log_bound (hb k) hN) (Nat.cast_nonneg _))
          (by norm_num)
      _ = _ := by ring
  have hprod :
      (∏ k, (2 * (((b k - 1) * (Nat.log (b k) N + 1) + 1 : ℕ) : ℝ))) ≤
        (∏ k, (4 * (b k : ℝ) / Real.log 2)) * Real.log N ^ s := by
    calc
      _ ≤ ∏ k, ((4 * (b k : ℝ) / Real.log 2) * Real.log N) :=
        Finset.prod_le_prod (by intros; positivity) (by intro k hk; exact hfactor k)
      _ = _ := by simp [Finset.prod_mul_distrib]
  have hp : Real.log 2 ^ s ≤ Real.log N ^ s :=
    pow_le_pow_left₀ (le_of_lt hlog) hlogN s
  have hc : 8 * (s : ℝ) ≤ (8 * s / Real.log 2 ^ s) * Real.log N ^ s := by
    calc
      _ = (8 * s / Real.log 2 ^ s) * Real.log 2 ^ s := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left hp (by positivity)
  calc
    _ ≤ 2 * ((∏ k, (4 * (b k : ℝ) / Real.log 2)) * Real.log N ^ s) +
        (8 * s / Real.log 2 ^ s) * Real.log N ^ s :=
      add_le_add (mul_le_mul_of_nonneg_left hprod (by norm_num)) hc
    _ = _ := by unfold constC; ring

/-- **Halton's bound** (extreme discrepancy, any window of `N ≥ 2` consecutive indices). -/
theorem halton_discrepancy {s : ℕ} (b : Fin s → ℕ) (hb : ∀ k, 2 ≤ b k)
    (hcop : Pairwise (fun k l => Nat.Coprime (b k) (b l))) (t N : ℕ) (hN : 2 ≤ N)
    (lo hi : Fin s → ℝ) (hbox : ∀ k, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ 1) :
    |(((Ico t (t + N)).filter
        (fun i => ∀ k, lo k ≤ radInv (b k) i ∧ radInv (b k) i < hi k)).card : ℝ) / N
      - ∏ k, (hi k - lo k)| ≤ constC b * Real.log N ^ s / N := by
  have hm : ∀ k, N ≤ b k ^ (Nat.log (b k) N + 1) := by
    intro k
    exact (Nat.lt_pow_succ_log_self (by have := hb k; omega) N).le
  have h := (box_error b hb hcop (fun k => Nat.log (b k) N + 1)
    t N hm lo hi hbox).trans (final_estimate b hb hN)
  let a : ℝ := (((Ico t (t + N)).filter
    (fun i => ∀ k, lo k ≤ radInv (b k) i ∧ radInv (b k) i < hi k)).card : ℝ)
  let v : ℝ := ∏ k, (hi k - lo k)
  change |a - (N : ℝ) * v| ≤ constC b * Real.log N ^ s at h
  change |a / (N : ℝ) - v| ≤ constC b * Real.log N ^ s / N
  have hNp : (0 : ℝ) < N := by
    exact_mod_cast (show 0 < N by omega)
  calc
    |a / (N : ℝ) - v| = |(a - (N : ℝ) * v) / N| := by
      congr 1
      field_simp
    _ = |a - (N : ℝ) * v| / N := by rw [abs_div, abs_of_pos hNp]
    _ ≤ constC b * Real.log N ^ s / N :=
      div_le_div_of_nonneg_right h hNp.le

/-! ## Examples -/

/-- `φ₂(1) = 1/2`. -/
example : radInv 2 1 = 1 / 2 := by
  rw [radInv_rec (le_refl 2)]
  norm_num [radInv_zero]

/-- `5 = 12` in base 3, so `φ₃(5) = 2/3 + 1/9 = 7/9`. -/
example : radInv 3 5 = 7 / 9 := by
  rw [radInv_rec (by norm_num : 2 ≤ 3), radInv_rec (by norm_num : 2 ≤ 3) (5 / 3)]
  norm_num [radInv_zero]

/-- The bases `2, 3` are pairwise coprime. -/
theorem pairwise_coprime_two_three :
    Pairwise (fun k l : Fin 2 => Nat.Coprime (![2, 3] k) (![2, 3] l)) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- In any window of `N` consecutive indices, the 2-D Halton points in bases `2, 3` in the elementary box
`[0, 1/2) × [0, 1/3)` number `N/6` up to an error of at most `2`. -/
example (t N : ℕ) :
    |(((Ico t (t + N)).filter (fun i => ∀ k : Fin 2,
        ⌊((![2, 3] k : ℕ) : ℝ) ^ (![1, 1] k) * radInv (![2, 3] k) i⌋₊ = ![0, 0] k)).card : ℝ)
      - N * ∏ k : Fin 2, (((![2, 3] k : ℕ) : ℝ) ^ (![1, 1] k))⁻¹| ≤ 2 :=
  card_elementary_box ![2, 3] (by decide) pairwise_coprime_two_three ![1, 1] ![0, 0] (by decide) t N

/-- Halton's bound for the first `N` points of the 2-D Halton sequence in bases `2, 3`. -/
example (N : ℕ) (hN : 2 ≤ N) (lo hi : Fin 2 → ℝ)
    (hbox : ∀ k, 0 ≤ lo k ∧ lo k ≤ hi k ∧ hi k ≤ 1) :
    |(((Ico 0 (0 + N)).filter
        (fun i => ∀ k, lo k ≤ radInv (![2, 3] k) i ∧ radInv (![2, 3] k) i < hi k)).card : ℝ) / N
      - ∏ k, (hi k - lo k)| ≤ constC ![2, 3] * Real.log N ^ 2 / N :=
  halton_discrepancy ![2, 3] (by decide) pairwise_coprime_two_three 0 N hN lo hi hbox

end Halton
