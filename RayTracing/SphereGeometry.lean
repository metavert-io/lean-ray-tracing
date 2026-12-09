/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib

/-!
# Geodesic drawings on the sphere: a separation invariant, Euler's bound, K₅ and K₃,₃

Vectors of `ℝ³` are functions `Fin 3 → ℝ` with the dot product `⬝ᵥ` and the cross product `⨯₃`; the unit
sphere is `S2 = {x | x ⬝ᵥ x = 1}`. The minor great-circle arc `sarc a b` consists of the unit vectors that
are positive multiples of points of the chord from `a` to `b`.

* Part 1. A separation invariant for closed spherical polygons. For unit `y, a, b` the complex number
  `zt y a b = (1 + y⬝a + a⬝b + b⬝y) + i det[y, a, b]` has argument half the signed area of the spherical
  triangle `y a b`; `areaSum E y` adds these arguments over the arcs of `E`. It is continuous wherever no
  arc contains `-y` (`continuousOn_areaSum`), and for a closed polygon all its values lie in one coset of
  `2πℤ` (`areaSum_mem`: the product of the `zt` has an argument independent of `y`, by a quaternion
  telescoping identity). So `x ↦ areaSum E (-x)` is constant on every preconnected set of the sphere that
  misses the polygon, and it jumps across each arc (`areaSum_jump`): the separation half of the Jordan
  curve theorem for spherical polygons.
* Part 2. Geodesic drawings of finite simple graphs on the sphere (`IsSphereDrawing`), faces next to
  edges, and Euler's bound `E + 2 ≤ V + F` for connected drawings (`euler_lower`).
* Part 3. Turning around faces in the tangent planes; `3F ≤ 2E`, and `4F ≤ 2E` without triangles.
* Part 4. `E ≤ 3V − 6`, `E ≤ 2V − 4` without triangles, a vertex of degree at most five; neither `K₅`
  nor `K₃,₃` has a geodesic drawing on the sphere; the spherical tetrahedron draws `K₄`.
* Part 5. A face inside a closed cap of an open hemisphere has three convex corners at three different vertices
  (`three_convexCorners`, by central projection and three extreme points of the hull); `corner_excess`.
* Part 6. Six pieces (`six_pieces`): if every face lies in such a cap and no vertex has degree one, then
  `6 + #(vertices with a straight passage) ≤ E`. This is the spherical core of Tóth–Urrutia–Viglietta's theorem that a
  point inside a polyhedron sees positive lengths of six edges.
* Part 7. The same without connectivity (`euler_lower_general`, `corner_excess_general`, `six_pieces_general`).
* Part 8. Arrangements of great circles are geodesic drawings (`isSphereDrawing_arr`) covering their circles
  (`gcircle_subset_drawSet_arr`).
* Part 9. Labelled arrangements: a labelling locally constant off the circles with label classes in closed caps gives
  the drawing of separating arcs, with faces in caps and no vertex of degree one, hence at least six pieces
  (`arrangement_six_pieces`).
-/

open Matrix Set Filter Topology Complex

namespace SphereGeometry

/-- Vectors of `ℝ³`. -/
abbrev V3 := Fin 3 → ℝ

/-- The unit sphere. -/
def S2 : Set V3 := {x | x ⬝ᵥ x = 1}

/-- Normalisation to the unit sphere. -/
noncomputable def nrm (v : V3) : V3 := (Real.sqrt (v ⬝ᵥ v))⁻¹ • v

/-- The minor great-circle arc from `a` to `b`. -/
def sarc (a b : V3) : Set V3 :=
  {x | x ∈ S2 ∧ ∃ t ∈ Icc (0 : ℝ) 1, ∃ c > (0 : ℝ), x = c • ((1 - t) • a + t • b)}

/-- The determinant `det [y, a, b]`. -/
def det3 (y a b : V3) : ℝ := y ⬝ᵥ (a ⨯₃ b)

/-- A complex number whose argument is half the signed area of the spherical triangle `y a b`. -/
def zt (y a b : V3) : ℂ := ⟨1 + y ⬝ᵥ a + a ⬝ᵥ b + b ⬝ᵥ y, det3 y a b⟩

/-- The sum of these half areas over a list of arcs. -/
noncomputable def areaSum (E : List (V3 × V3)) (y : V3) : ℝ := (E.map fun e => arg (zt y e.1 e.2)).sum

/-- The arcs of the closed polygon through the points of `l`, in order and closing up. -/
def cycEdges (l : List V3) : List (V3 × V3) := l.zip (l.rotate 1)

/-- The union of the arcs of a list. -/
def arcUnion (E : List (V3 × V3)) : Set V3 := ⋃ e ∈ E, sarc e.1 e.2

/-! ## Part 1. The separation invariant -/

theorem nrm_mem_S2 {v : V3} (hv : v ≠ 0) : nrm v ∈ S2 := by
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne hn (Ne.symm (mt dotProduct_self_eq_zero.mp hv))
  have hs : Real.sqrt (v ⬝ᵥ v) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  change ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) ⬝ᵥ ((Real.sqrt (v ⬝ᵥ v))⁻¹ • v) = 1
  rw [smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  field_simp
  nlinarith [Real.sq_sqrt hn]


theorem isClosed_sarc {a b : V3} (hab : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) • a + t • b ≠ 0) :
    IsClosed (sarc a b) := by
  let w : ℝ → V3 := fun t => (1 - t) • a + t • b
  have hw : Continuous w := by
    dsimp [w]
    fun_prop
  have hpos : ∀ t ∈ Icc (0 : ℝ) 1, 0 < w t ⬝ᵥ w t := by
    intro t ht
    have hnonneg : 0 ≤ w t ⬝ᵥ w t :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg (w t i)
    exact lt_of_le_of_ne hnonneg (fun h => hab t ht (dotProduct_self_eq_zero.mp h.symm))
  have hc : ContinuousOn (fun t => nrm (w t)) (Icc (0 : ℝ) 1) := by
    unfold nrm
    exact ((hw.dotProduct hw).sqrt.continuousOn.inv₀
      (fun t ht => ne_of_gt (Real.sqrt_pos.2 (hpos t ht)))).smul hw.continuousOn
  have heq : sarc a b = (fun t => nrm (w t)) '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨hx, t, ht, c, hc, hxc⟩
      refine ⟨t, ht, ?_⟩
      have hu : (c • w t) ⬝ᵥ (c • w t) = 1 := by
        change x ⬝ᵥ x = 1 at hx
        simpa only [hxc] using hx
      have hu' : c ^ 2 * (w t ⬝ᵥ w t) = 1 := by
        simpa only [smul_dotProduct, dotProduct_smul, smul_eq_mul, sq, mul_assoc] using hu
      have hs : 0 < Real.sqrt (w t ⬝ᵥ w t) := Real.sqrt_pos.2 (hpos t ht)
      have hp : c * Real.sqrt (w t ⬝ᵥ w t) = 1 := by
        have h := congrArg Real.sqrt hu'
        simpa only [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, Real.sqrt_one] using h
      have hci : c = (Real.sqrt (w t ⬝ᵥ w t))⁻¹ := by
        apply mul_right_cancel₀ hs.ne'
        rw [inv_mul_cancel₀ hs.ne']
        exact hp
      rw [hxc]
      change (Real.sqrt (w t ⬝ᵥ w t))⁻¹ • w t = c • w t
      rw [hci]
    · rintro ⟨t, ht, rfl⟩
      refine ⟨nrm_mem_S2 (hab t ht), t, ht, (Real.sqrt (w t ⬝ᵥ w t))⁻¹, ?_, rfl⟩
      exact inv_pos.2 (Real.sqrt_pos.2 (hpos t ht))
  rw [heq]
  exact (isCompact_Icc.image_of_continuousOn hc).isClosed

namespace CodexW23432

lemma norm_nonneg (v : V3) : 0 ≤ v ⬝ᵥ v := by
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)

lemma coeff_nonpos {p u v : ℝ} (hp : p < 1) (hs : u + v ≤ -1)
    (hn : u ^ 2 + v ^ 2 + 2 * u * v * p = 1) : u ≤ 0 := by
  by_contra h
  have hu : 0 < u := lt_of_not_ge h
  have hv : v < 0 := by linarith
  have huv : u * v < 0 := mul_neg_of_pos_of_neg hu hv
  have hh : 0 < (u * v) * (p - 1) := mul_pos_of_neg_of_neg huv (by linarith)
  have hs' : 1 ≤ (u + v) ^ 2 := by nlinarith [sq_nonneg (u + v + 1)]
  nlinarith

lemma plane_repr {y a b : V3} (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1)
    (hi : y ⬝ᵥ (a ⨯₃ b) = 0) (hd : 1 - (a ⬝ᵥ b) ^ 2 ≠ 0) :
    y = ((y ⬝ᵥ a - (a ⬝ᵥ b) * (y ⬝ᵥ b)) / (1 - (a ⬝ᵥ b) ^ 2)) • a +
      ((y ⬝ᵥ b - (a ⬝ᵥ b) * (y ⬝ᵥ a)) / (1 - (a ⬝ᵥ b) ^ 2)) • b := by
  have hn : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 1 - (a ⬝ᵥ b) ^ 2 := by
    rw [cross_dot_cross, ha, hb, dotProduct_comm b a]
    ring
  have h := cross_cross_eq_smul_sub_smul' (a ⨯₃ b) y (a ⨯₃ b)
  rw [hn, hi, zero_smul, sub_zero, cross_cross_eq_smul_sub_smul' y a b] at h
  rw [map_sub, map_smul, map_smul, cross_cross_eq_smul_sub_smul,
    cross_cross_eq_smul_sub_smul, ha, hb, dotProduct_comm b a,
    dotProduct_comm a y] at h
  ext i
  have hh := congrFun h i
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hh
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  nlinarith [hh]

end CodexW23432

/-- `zt y a b` is off the closed negative real axis unless `-y` lies on the arc from `a` to `b`. -/
theorem zt_mem_slitPlane {y a b : V3} (hy : y ∈ S2) (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    (hny : -y ∉ sarc a b) : zt y a b ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push Not at h
  change (1 + y ⬝ᵥ a + a ⬝ᵥ b + b ⬝ᵥ y ≤ 0) ∧ det3 y a b = 0 at h
  have hr : 1 + y ⬝ᵥ a + a ⬝ᵥ b + b ⬝ᵥ y ≤ 0 := h.1
  have hi : y ⬝ᵥ (a ⨯₃ b) = 0 := h.2
  change y ⬝ᵥ y = 1 at hy
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have hba : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
  have hya : a ⬝ᵥ y = y ⬝ᵥ a := dotProduct_comm _ _
  have hyb : b ⬝ᵥ y = y ⬝ᵥ b := dotProduct_comm _ _
  have hsum : 0 < (a + b) ⬝ᵥ (a + b) :=
    lt_of_le_of_ne (CodexW23432.norm_nonneg _) (Ne.symm (mt dotProduct_self_eq_zero.mp hab))
  have hdiff := CodexW23432.norm_nonneg (a - b)
  simp only [add_dotProduct, dotProduct_add, sub_dotProduct, dotProduct_sub, ha, hb, hba] at hsum hdiff
  have hp : -1 < a ⬝ᵥ b := by linarith
  have hp' : a ⬝ᵥ b ≤ 1 := by linarith
  apply hny
  have hneg : -y ∈ S2 := by simp [S2, neg_dotProduct, dotProduct_neg, hy]
  by_cases he : a ⬝ᵥ b = 1
  · have heq : a = b := by
      apply sub_eq_zero.mp
      apply dotProduct_self_eq_zero.mp
      simp [sub_dotProduct, dotProduct_sub, ha, hb, hba, he]
    subst b
    have hay : a + y = 0 := by
      apply dotProduct_self_eq_zero.mp
      have hh := CodexW23432.norm_nonneg (a + y)
      simp only [add_dotProduct, dotProduct_add, ha, hy, hya] at hh ⊢
      rw [ha, hya] at hr
      linarith
    have hyeq : -y = a := (eq_neg_of_add_eq_zero_left hay).symm
    exact ⟨hneg, 0, ⟨le_rfl, zero_le_one⟩, 1, zero_lt_one, by simpa using hyeq⟩
  · have hplt : a ⬝ᵥ b < 1 := lt_of_le_of_ne hp' he
    have hdpos : 0 < 1 - (a ⬝ᵥ b) ^ 2 := by nlinarith
    let u := (y ⬝ᵥ a - (a ⬝ᵥ b) * (y ⬝ᵥ b)) / (1 - (a ⬝ᵥ b) ^ 2)
    let v := (y ⬝ᵥ b - (a ⬝ᵥ b) * (y ⬝ᵥ a)) / (1 - (a ⬝ᵥ b) ^ 2)
    have hyrep : y = u • a + v • b := CodexW23432.plane_repr ha hb hi (ne_of_gt hdpos)
    have hnorm : u ^ 2 + v ^ 2 + 2 * u * v * (a ⬝ᵥ b) = 1 := by
      rw [hyrep] at hy
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        ha, hb, hba, smul_eq_mul] at hy
      nlinarith [hy]
    have hreal : (1 + a ⬝ᵥ b) * (1 + u + v) ≤ 0 := by
      rw [hyrep] at hr
      simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
        ha, hb, hba, smul_eq_mul] at hr
      nlinarith [hr]
    have hs : u + v ≤ -1 := by
      by_contra hh
      have ht : 0 < (1 + a ⬝ᵥ b) * (1 + u + v) :=
        mul_pos (by linarith) (by linarith)
      linarith
    have hu : u ≤ 0 := CodexW23432.coeff_nonpos hplt hs hnorm
    have hv : v ≤ 0 := CodexW23432.coeff_nonpos (u := v) (v := u) hplt (by linarith) (by nlinarith [hnorm])
    have hc : 0 < -(u + v) := by linarith
    refine ⟨hneg, v / (u + v), ⟨?_, ?_⟩, -(u + v), hc, ?_⟩
    · exact div_nonneg_of_nonpos hv (by linarith)
    · apply (div_le_iff_of_neg (by linarith : u + v < 0)).2
      linarith
    · rw [hyrep]
      ext i
      simp only [Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have huv : u + v ≠ 0 := by linarith
      field_simp [huv]
      <;> ring


theorem continuousOn_areaSum (E : List (V3 × V3)) :
    ContinuousOn (areaSum E) {y | ∀ e ∈ E, zt y e.1 e.2 ∈ slitPlane} := by
  have hz : ∀ a b : V3, Continuous (fun y => zt y a b) := by
    intro a b
    change Continuous (fun y => Complex.equivRealProdCLM.symm
      (1 + y ⬝ᵥ a + a ⬝ᵥ b + b ⬝ᵥ y, det3 y a b))
    apply Complex.equivRealProdCLM.symm.continuous.comp
    unfold det3 dotProduct
    fun_prop
  have h : ∀ (L : List (V3 × V3)) (y : V3),
      (∀ e ∈ L, zt y e.1 e.2 ∈ slitPlane) → ContinuousAt (areaSum L) y := by
    intro L
    induction L with
    | nil =>
        intro y hy
        change ContinuousAt (fun _ : V3 => (0 : ℝ)) y
        exact continuousAt_const
    | cons e L ih =>
        intro y hy
        have he : ContinuousAt (fun w => arg (zt w e.1 e.2)) y :=
          (Complex.continuousAt_arg (hy e List.mem_cons_self)).comp
            (f := fun w : V3 => zt w e.1 e.2) (hz e.1 e.2).continuousAt
        change ContinuousAt (fun w => arg (zt w e.1 e.2) + areaSum L w) y
        exact he.add (ih y (fun f hf => hy f (List.mem_cons_of_mem e hf)))
  intro y hy
  exact (h E y hy).continuousWithinAt

namespace CodexW68991

def Q (a b : V3) : Quaternion ℝ :=
  ⟨1 + a ⬝ᵥ b, (a ⨯₃ b) 0, (a ⨯₃ b) 1, (a ⨯₃ b) 2⟩

def J (y : V3) (z : ℂ) : Quaternion ℝ :=
  ⟨z.re, z.im * y 0, z.im * y 1, z.im * y 2⟩

def out (a : V3) (q : Quaternion ℝ) : ℂ :=
  ⟨q.re, q.imI * a 0 + q.imJ * a 1 + q.imK * a 2⟩

theorem unit_coords {a : V3} (ha : a ∈ S2) :
    a 0 * a 0 + a 1 * a 1 + a 2 * a 2 = 1 := by
  simpa [S2, dotProduct, Fin.sum_univ_succ, add_assoc] using ha

theorem J_mul {y : V3} (hy : y ∈ S2) (z w : ℂ) :
    J y (z * w) = J y z * J y w := by
  have h := unit_coords hy
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [J, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Complex.mul_re, Complex.mul_im]
  · linear_combination z.im * w.im * h
  all_goals ring

theorem out_J {a : V3} (ha : a ∈ S2) (z : ℂ) : out a (J a z) = z := by
  have h := unit_coords ha
  apply Complex.ext
  · rfl
  · dsimp [out, J]
    linear_combination z.im * h

theorem out_smul (a : V3) (r : ℝ) (q : Quaternion ℝ) :
    out a (r • q) = (r : ℂ) * out a q := by
  apply Complex.ext <;> simp [out, Quaternion.re_smul, Quaternion.imI_smul,
    Quaternion.imJ_smul, Quaternion.imK_smul] <;> ring

theorem move {y a : V3} (hy : y ∈ S2) (ha : a ∈ S2) (z : ℂ) :
    Q y a * J y z = J a z * Q y a := by
  have hy := unit_coords hy
  have ha := unit_coords ha
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [Q, J, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, dotProduct, Fin.sum_univ_succ, cross_apply]
  · ring
  · linear_combination z.im * a 0 * hy - z.im * y 0 * ha
  · linear_combination z.im * a 1 * hy - z.im * y 1 * ha
  · linear_combination z.im * a 2 * hy - z.im * y 2 * ha

theorem edge {y a b : V3} (hy : y ∈ S2) (ha : a ∈ S2) (hb : b ∈ S2) :
    (1 + y ⬝ᵥ b) • (Q a b * Q y a) = Q y b * J y (zt y a b) := by
  have ha := unit_coords ha
  have hy := unit_coords hy
  have hb := unit_coords hb
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul] <;>
    simp [Q, J, zt, det3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_smul, Quaternion.imI_smul,
      Quaternion.imJ_smul, Quaternion.imK_smul, dotProduct, Fin.sum_univ_succ, cross_apply]
  · linear_combination
      ((y 0 * b 0 + y 1 * b 1 + y 2 * b 2) *
        (1 + y 0 * b 0 + y 1 * b 1 + y 2 * b 2)) * ha
  · linear_combination
      ((1 + y 0 * b 0 + y 1 * b 1 + y 2 * b 2) *
        (y 1 * b 2 - y 2 * b 1)) * ha +
      (-b 0 * (y 0 * (a 1 * b 2 - a 2 * b 1) +
        y 1 * (a 2 * b 0 - a 0 * b 2) + y 2 * (a 0 * b 1 - a 1 * b 0)) -
        (a 1 * b 2 - a 2 * b 1)) * hy +
      (a 1 * y 2 - a 2 * y 1) * hb
  · linear_combination
      ((1 + y 0 * b 0 + y 1 * b 1 + y 2 * b 2) *
        (y 2 * b 0 - y 0 * b 2)) * ha +
      (-b 1 * (y 0 * (a 1 * b 2 - a 2 * b 1) +
        y 1 * (a 2 * b 0 - a 0 * b 2) + y 2 * (a 0 * b 1 - a 1 * b 0)) -
        (a 2 * b 0 - a 0 * b 2)) * hy +
      (a 2 * y 0 - a 0 * y 2) * hb
  · linear_combination
      ((1 + y 0 * b 0 + y 1 * b 1 + y 2 * b 2) *
        (y 0 * b 1 - y 1 * b 0)) * ha +
      (-b 2 * (y 0 * (a 1 * b 2 - a 2 * b 1) +
        y 1 * (a 2 * b 0 - a 0 * b 2) + y 2 * (a 0 * b 1 - a 1 * b 0)) -
        (a 0 * b 1 - a 1 * b 0)) * hy +
      (a 0 * y 1 - a 1 * y 0) * hb

theorem pos {y a b : V3} (hy : y ∈ S2) (ha : a ∈ S2)
    (hz : zt y a b ≠ 0) : 0 < 1 + y ⬝ᵥ a := by
  have hy' : y ⬝ᵥ y = 1 := hy
  have ha' : a ⬝ᵥ a = 1 := ha
  have he : (y + a) ⬝ᵥ (y + a) = 2 * (1 + y ⬝ᵥ a) := by
    simp only [add_dotProduct, dotProduct_add, hy', ha', dotProduct_comm a y]
    ring
  have hn : 0 ≤ (y + a) ⬝ᵥ (y + a) :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have hn' : 0 ≤ 1 + y ⬝ᵥ a := by linarith
  apply lt_of_le_of_ne hn'
  intro h
  have hv : y + a = 0 := dotProduct_self_eq_zero.mp (by rw [he, ← h]; ring)
  have hv' : y = -a := eq_neg_of_add_eq_zero_left hv
  apply hz
  subst y
  apply Complex.ext <;>
    simp [zt, det3, neg_dotProduct, dotProduct_neg, ha', dotProduct_comm b a,
      dot_self_cross]

def path (a b : V3) : List V3 → List (V3 × V3)
  | [] => [(a, b)]
  | c :: l => (a, c) :: path c b l

noncomputable def W (E : List (V3 × V3)) : Quaternion ℝ :=
  (E.reverse.map fun e => Q e.1 e.2).prod

def P (E : List (V3 × V3)) (y : V3) : ℂ :=
  (E.map fun e => zt y e.1 e.2).prod

def R (E : List (V3 × V3)) (y : V3) : ℝ :=
  (E.map fun e => 1 + y ⬝ᵥ e.2).prod

theorem path_zip (a b : V3) (l : List V3) :
    path a b l = (a :: l).zip (l ++ [b]) := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => simp [path, ih]

theorem path_cyc (a : V3) (l : List V3) : path a a l = cycEdges (a :: l) := by
  rw [path_zip]
  simp [cycEdges, List.rotate_eq_drop_append_take]

theorem W_cons (e : V3 × V3) (E : List (V3 × V3)) :
    W (e :: E) = W E * Q e.1 e.2 := by
  simp [W, List.reverse_cons, List.map_append, List.prod_append]

theorem transport (y a b : V3) (l : List V3) (hy : y ∈ S2)
    (ha : a ∈ S2) (hb : b ∈ S2) (hl : ∀ c ∈ l, c ∈ S2) :
    R (path a b l) y • (W (path a b l) * Q y a) =
      Q y b * J y (P (path a b l) y) := by
  induction l generalizing a with
  | nil => simpa [path, R, W, P] using edge hy ha hb
  | cons c l ih =>
    have hc := hl c (by simp)
    have hi := ih c hc (fun d hd => hl d (by simp [hd]))
    let E := path c b l
    simp only [path, W_cons]
    change ((1 + y ⬝ᵥ c) * R E y) • ((W E * Q a c) * Q y a) =
      Q y b * J y (zt y a c * P E y)
    calc
      _ = R E y • (W E * ((1 + y ⬝ᵥ c) • (Q a c * Q y a))) := by
        simp only [mul_smul, smul_mul_assoc, mul_smul_comm, mul_assoc]
        rw [smul_comm]
      _ = R E y • (W E * (Q y c * J y (zt y a c))) := by rw [edge hy ha hc]
      _ = (R E y • (W E * Q y c)) * J y (zt y a c) := by
        rw [← mul_assoc, smul_mul_assoc]
      _ = (Q y b * J y (P E y)) * J y (zt y a c) := by rw [hi]
      _ = Q y b * J y (zt y a c * P E y) := by
        rw [mul_assoc, ← J_mul hy, mul_comm (P E y)]

theorem path_units (a b : V3) (l : List V3) (ha : a ∈ S2) (hb : b ∈ S2)
    (hl : ∀ c ∈ l, c ∈ S2) : ∀ e ∈ path a b l, e.1 ∈ S2 ∧ e.2 ∈ S2 := by
  induction l generalizing a with
  | nil => simpa [path] using And.intro ha hb
  | cons c l ih =>
    intro e he
    simp only [path, List.mem_cons] at he
    rcases he with rfl | he
    · exact ⟨ha, hl c (by simp)⟩
    · exact ih c (hl c (by simp)) (fun d hd => hl d (by simp [hd])) e he

theorem swap (y a b : V3) : zt y b a = star (zt y a b) := by
  apply Complex.ext
  · simp [zt, dotProduct_comm]
    ring
  · simp [zt, det3, dotProduct, Fin.sum_univ_succ, cross_apply]
    ring

theorem R_pos (E : List (V3 × V3)) {y : V3} (hy : y ∈ S2)
    (hu : ∀ e ∈ E, e.1 ∈ S2 ∧ e.2 ∈ S2)
    (hz : ∀ e ∈ E, zt y e.1 e.2 ≠ 0) : 0 < R E y := by
  apply List.prod_pos
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  apply pos hy (hu e he).2
  rw [swap]
  exact star_ne_zero.mpr (hz e he)

theorem arg_sum (E : List (V3 × V3)) (y : V3)
    (hz : ∀ e ∈ E, zt y e.1 e.2 ≠ 0) :
    (areaSum E y : Real.Angle) = (arg (P E y) : Real.Angle) := by
  induction E with
  | nil => simp [areaSum, P]
  | cons e E ih =>
    have he := hz e (by simp)
    have ht : ∀ f ∈ E, zt y f.1 f.2 ≠ 0 := fun f hf => hz f (by simp [hf])
    have hp : P E y ≠ 0 := by
      apply List.prod_ne_zero
      intro h
      obtain ⟨f, hf, hfz⟩ := List.mem_map.mp h
      exact ht f hf hfz
    change ((arg (zt y e.1 e.2) + areaSum E y : ℝ) : Real.Angle) =
      (arg (zt y e.1 e.2 * P E y) : Real.Angle)
    rw [Real.Angle.coe_add, Complex.arg_mul_coe_angle he hp, ih ht]

end CodexW68991

/-- For a closed polygon of unit vectors, all values of `areaSum` lie in one coset of `2πℤ`. -/
theorem areaSum_mem {l : List V3} (hl : ∀ p ∈ l, p ∈ S2) :
    ∃ κ : ℝ, ∀ y ∈ S2, (∀ e ∈ cycEdges l, zt y e.1 e.2 ≠ 0) →
      ∃ n : ℤ, areaSum (cycEdges l) y = κ + 2 * Real.pi * n := by
  cases l with
  | nil =>
    refine ⟨0, ?_⟩
    intro y hy hz
    exact ⟨0, by simp [cycEdges, areaSum]⟩
  | cons a l =>
    have ha : a ∈ S2 := hl a (by simp)
    have ht : ∀ c ∈ l, c ∈ S2 := fun c hc => hl c (by simp [hc])
    let E := CodexW68991.path a a l
    refine ⟨arg (CodexW68991.out a (CodexW68991.W E)), ?_⟩
    intro y hy hz
    rw [← CodexW68991.path_cyc] at hz ⊢
    change (∀ e ∈ E, zt y e.1 e.2 ≠ 0) at hz
    have hu := CodexW68991.path_units a a l ha ha ht
    have hr := CodexW68991.R_pos E hy hu hz
    have hq : CodexW68991.Q y a ≠ 0 := by
      have he : ∃ b, (a, b) ∈ E := by
        cases l with
        | nil => exact ⟨a, by simp [E, CodexW68991.path]⟩
        | cons b l => exact ⟨b, by simp [E, CodexW68991.path]⟩
      obtain ⟨b, hb⟩ := he
      have hp := CodexW68991.pos hy ha (hz (a, b) hb)
      intro h
      have h' := congrArg (fun q : Quaternion ℝ => q.re) h
      change 1 + y ⬝ᵥ a = 0 at h'
      linarith
    have hh : CodexW68991.R E y • CodexW68991.W E =
        CodexW68991.J a (CodexW68991.P E y) := by
      apply mul_right_cancel₀ hq
      rw [smul_mul_assoc]
      exact (CodexW68991.transport y a a l hy ha ha ht).trans
        (CodexW68991.move hy ha _)
    have hp : CodexW68991.P E y =
        (CodexW68991.R E y : ℂ) * CodexW68991.out a (CodexW68991.W E) := by
      have ho := congrArg (CodexW68991.out a) hh
      rw [CodexW68991.out_smul, CodexW68991.out_J ha] at ho
      exact ho.symm
    have hang := CodexW68991.arg_sum E y hz
    rw [hp, Complex.arg_real_mul _ hr] at hang
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.mp hang
    exact ⟨n, by linarith⟩

/-- The invariant `x ↦ areaSum (cycEdges l) (-x)` is constant on preconnected sets missing the polygon. -/
theorem areaSum_eq_of_isPreconnected {l : List V3} (hl : ∀ p ∈ l, p ∈ S2)
    (hne : ∀ e ∈ cycEdges l, e.1 + e.2 ≠ 0) {K : Set V3} (hK : IsPreconnected K) (hKS : K ⊆ S2)
    (hKE : Disjoint K (arcUnion (cycEdges l))) {x y : V3} (hx : x ∈ K) (hy : y ∈ K) :
    areaSum (cycEdges l) (-x) = areaSum (cycEdges l) (-y) := by
  have hs : ∀ z ∈ K, -z ∈ S2 := by
    intro z hz
    simpa [S2] using hKS hz
  have hp : ∀ z ∈ K, ∀ e ∈ cycEdges l, zt (-z) e.1 e.2 ∈ slitPlane := by
    intro z hz e he
    have he' := List.of_mem_zip he
    apply zt_mem_slitPlane (hs z hz) (hl _ he'.1)
      (hl _ (List.mem_rotate.mp he'.2)) (hne e he)
    simpa only [neg_neg] using
      (fun hzarc => hKE.notMem_of_mem_left hz
        (mem_iUnion.mpr ⟨e, mem_iUnion.mpr ⟨he, hzarc⟩⟩))
  have hc : ContinuousOn (fun z => areaSum (cycEdges l) (-z)) K :=
    (continuousOn_areaSum (cycEdges l)).comp continuous_neg.continuousOn hp
  obtain ⟨κ, hκ⟩ := areaSum_mem hl
  have hr : (fun z => areaSum (cycEdges l) (-z)) '' K ⊆
      Set.range (fun n : ℤ => κ + 2 * Real.pi * (n : ℝ)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn⟩ := hκ (-z) (hs z hz)
      (fun e he => slitPlane_ne_zero (hp z hz e he))
    exact ⟨n, hn.symm⟩
  have ht := (Set.countable_range
    (fun n : ℤ => κ + 2 * Real.pi * (n : ℝ))).isTotallyDisconnected
  exact ht _ hr (hK.image _ hc) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

namespace CodexW27112

theorem dot_pos {v : V3} (hv : v ≠ 0) : 0 < v ⬝ᵥ v := by
  have hn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact lt_of_le_of_ne hn (fun h => hv (dotProduct_self_eq_zero.mp h.symm))

theorem cont_nrm {v : V3} (hv : v ≠ 0) : ContinuousAt nrm v := by
  have hc : Continuous (fun w : V3 => w ⬝ᵥ w) := continuous_id.dotProduct continuous_id
  exact ((hc.continuousAt.sqrt).inv₀ (ne_of_gt (Real.sqrt_pos.2 (dot_pos hv)))).smul
    continuousAt_id

theorem cont_zt (a b : V3) : Continuous (fun y : V3 => zt y a b) := by
  simp only [zt, det3, Complex.mk_eq_add_mul_I]
  fun_prop

theorem cont_sum (E : List (V3 × V3)) {y : V3}
    (hy : ∀ e ∈ E, zt y e.1 e.2 ∈ slitPlane) : ContinuousAt (areaSum E) y := by
  induction E with
  | nil =>
    change ContinuousAt (fun _ : V3 => (0 : ℝ)) y
    exact continuousAt_const
  | cons e E ih =>
    have he := hy e (by simp)
    have hE : ∀ e ∈ E, zt y e.1 e.2 ∈ slitPlane := fun e he => hy e (by simp [he])
    change ContinuousAt (fun w => arg (zt w e.1 e.2) + areaSum E w) y
    exact ((Complex.continuousAt_arg he).comp (f := fun w => zt w e.1 e.2)
      (cont_zt e.1 e.2).continuousAt).add (ih hE)

theorem geom {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a ≠ b)
    (hab' : a + b ≠ 0) :
    (zt (-nrm (a + b)) a b).re < 0 ∧ 0 < (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) := by
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have hc : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
  have hs : (a + b) ⬝ᵥ (a + b) = 2 + 2 * (a ⬝ᵥ b) := by
    simp only [add_dotProduct, dotProduct_add, ha, hb, hc]
    ring
  have hd : (a - b) ⬝ᵥ (a - b) = 2 - 2 * (a ⬝ᵥ b) := by
    simp only [sub_dotProduct, dotProduct_sub, ha, hb, hc]
    ring
  have hp := dot_pos hab'
  have hn := dot_pos (sub_ne_zero.mpr hab)
  rw [hs] at hp
  rw [hd] at hn
  have hlow : -1 < a ⬝ᵥ b := by linarith
  have hhigh : a ⬝ᵥ b < 1 := by linarith
  constructor
  · have hrpos : 0 < Real.sqrt ((a + b) ⬝ᵥ (a + b)) := Real.sqrt_pos.2 (dot_pos hab')
    have hrsq := Real.sq_sqrt (le_of_lt (dot_pos hab'))
    have hrsq' : Real.sqrt ((a + b) ⬝ᵥ (a + b)) ^ 2 = 2 + 2 * (a ⬝ᵥ b) := hrsq.trans hs
    have hrlt : Real.sqrt ((a + b) ⬝ᵥ (a + b)) < 2 := by
      nlinarith
    have hre : (zt (-nrm (a + b)) a b).re =
        1 + a ⬝ᵥ b - (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹ *
          ((a + b) ⬝ᵥ (a + b)) := by
      simp only [zt, nrm, neg_dotProduct, dotProduct_neg, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, add_dotProduct, dotProduct_add, ha, hb, hc]
      ring
    rw [hre]
    have hi : (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹ *
        ((a + b) ⬝ᵥ (a + b)) = Real.sqrt ((a + b) ⬝ᵥ (a + b)) := by
      calc
        _ = (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹ * Real.sqrt ((a + b) ⬝ᵥ (a + b)) ^ 2 :=
          congrArg (fun x => (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹ * x) hrsq.symm
        _ = _ := by field_simp
    rw [hi]
    nlinarith [mul_pos hrpos (sub_pos.mpr hrlt)]
  · rw [cross_dot_cross, ha, hb, hc]
    nlinarith [mul_pos (sub_pos.mpr hhigh) (show 0 < 1 + a ⬝ᵥ b by linarith)]

theorem path_ne {a b : V3} (hab : a + b ≠ 0) (t : ℝ) :
    a + b + t • (a ⨯₃ b) ≠ 0 := by
  have hc : (a ⨯₃ b) ⬝ᵥ (a + b) = 0 := by
    rw [dotProduct_comm, add_dotProduct, dot_self_cross, dot_cross_self, add_zero]
  intro h
  have hh := congrArg (fun v : V3 => v ⬝ᵥ (a + b)) h
  simp only [add_dotProduct, smul_dotProduct, hc, smul_eq_mul, mul_zero, add_zero,
    zero_dotProduct] at hh
  exact (ne_of_gt (dot_pos hab)) (by simpa only [add_dotProduct] using hh)

theorem im_formula (a b : V3) (t : ℝ) :
    (zt (-nrm (a + b + t • (a ⨯₃ b))) a b).im =
      -(Real.sqrt ((a + b + t • (a ⨯₃ b)) ⬝ᵥ (a + b + t • (a ⨯₃ b))))⁻¹ *
        (t * ((a ⨯₃ b) ⬝ᵥ (a ⨯₃ b))) := by
  simp [zt, det3, nrm, neg_dotProduct, smul_dotProduct, add_dotProduct,
    dot_self_cross, dot_cross_self]

theorem im_sign {a b : V3} (hab : a + b ≠ 0)
    (hc : 0 < (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b)) {t : ℝ} (ht : 0 < t) :
    (zt (-nrm (a + b + t • (a ⨯₃ b))) a b).im < 0 ∧
      0 < (zt (-nrm (a + b - t • (a ⨯₃ b))) a b).im := by
  have hp (s : ℝ) : 0 < (Real.sqrt
      ((a + b + s • (a ⨯₃ b)) ⬝ᵥ (a + b + s • (a ⨯₃ b))))⁻¹ :=
    inv_pos.mpr (Real.sqrt_pos.2 (dot_pos (path_ne hab s)))
  constructor
  · rw [im_formula]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos (hp t)) (mul_pos ht hc)
  · have he : a + b - t • (a ⨯₃ b) = a + b + (-t) • (a ⨯₃ b) := by
      simp [sub_eq_add_neg]
    rw [he, im_formula]
    exact mul_pos_of_neg_of_neg (neg_neg_of_pos (hp (-t)))
      (mul_neg_of_neg_of_pos (neg_neg_of_pos ht) hc)

end CodexW27112

/-- The invariant jumps across an arc at its midpoint when the midpoint lies on no other arc. -/
theorem areaSum_jump (L₁ L₂ : List (V3 × V3)) {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a ≠ b)
    (hab' : a + b ≠ 0) (hL : ∀ e ∈ L₁ ++ L₂, e.1 ∈ S2 ∧ e.2 ∈ S2 ∧ e.1 + e.2 ≠ 0)
    (hm : nrm (a + b) ∉ arcUnion (L₁ ++ L₂)) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      areaSum (L₁ ++ (a, b) :: L₂) (-nrm (a + b + t • (a ⨯₃ b))) ≠
        areaSum (L₁ ++ (a, b) :: L₂) (-nrm (a + b - t • (a ⨯₃ b))) := by
  have hg := CodexW27112.geom ha hb hab hab'
  have hc : ContinuousAt (areaSum (L₁ ++ L₂)) (-nrm (a + b)) := by
    apply CodexW27112.cont_sum
    intro e he
    obtain ⟨he₁, he₂, he₃⟩ := hL e he
    refine zt_mem_slitPlane ?_ he₁ he₂ he₃ ?_
    · change (-nrm (a + b)) ⬝ᵥ (-nrm (a + b)) = 1
      have hu := nrm_mem_S2 hab'
      change nrm (a + b) ⬝ᵥ nrm (a + b) = 1 at hu
      simpa only [neg_dotProduct, dotProduct_neg, neg_neg] using hu
    · simpa only [neg_neg] using (show nrm (a + b) ∉ sarc e.1 e.2 from
        fun h => hm (mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨he, h⟩⟩))
  have hp : ContinuousAt (fun t : ℝ => -nrm (a + b + t • (a ⨯₃ b))) 0 := by
    apply ContinuousAt.neg
    apply ContinuousAt.comp (g := nrm) (f := fun t : ℝ => a + b + t • (a ⨯₃ b))
    · simpa using CodexW27112.cont_nrm hab'
    · fun_prop
  have hn : ContinuousAt (fun t : ℝ => -nrm (a + b - t • (a ⨯₃ b))) 0 := by
    apply ContinuousAt.neg
    apply ContinuousAt.comp (g := nrm) (f := fun t : ℝ => a + b - t • (a ⨯₃ b))
    · simpa using CodexW27112.cont_nrm hab'
    · fun_prop
  have hpR : ContinuousAt (fun t : ℝ =>
      (zt (-nrm (a + b + t • (a ⨯₃ b))) a b).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((CodexW27112.cont_zt a b).continuousAt.comp hp)
  have hnR : ContinuousAt (fun t : ℝ =>
      (zt (-nrm (a + b - t • (a ⨯₃ b))) a b).re) 0 :=
    Complex.continuous_re.continuousAt.comp ((CodexW27112.cont_zt a b).continuousAt.comp hn)
  have hep : ∀ᶠ t : ℝ in 𝓝 0,
      (zt (-nrm (a + b + t • (a ⨯₃ b))) a b).re < 0 :=
    hpR.eventually_lt continuousAt_const (by simpa using hg.1)
  have hen : ∀ᶠ t : ℝ in 𝓝 0,
      (zt (-nrm (a + b - t • (a ⨯₃ b))) a b).re < 0 :=
    hnR.eventually_lt continuousAt_const (by simpa using hg.1)
  have hcp : ContinuousAt (fun t : ℝ =>
      areaSum (L₁ ++ L₂) (-nrm (a + b + t • (a ⨯₃ b)))) 0 := by
    apply ContinuousAt.comp (g := areaSum (L₁ ++ L₂))
      (f := fun t : ℝ => -nrm (a + b + t • (a ⨯₃ b))) _ hp
    simpa using hc
  have hcn : ContinuousAt (fun t : ℝ =>
      areaSum (L₁ ++ L₂) (-nrm (a + b - t • (a ⨯₃ b)))) 0 := by
    apply ContinuousAt.comp (g := areaSum (L₁ ++ L₂))
      (f := fun t : ℝ => -nrm (a + b - t • (a ⨯₃ b))) _ hn
    simpa using hc
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      areaSum (L₁ ++ L₂) (-nrm (a + b + t • (a ⨯₃ b))) -
      areaSum (L₁ ++ L₂) (-nrm (a + b - t • (a ⨯₃ b))) < Real.pi := by
    apply (hcp.sub hcn).eventually_lt continuousAt_const
    simpa using Real.pi_pos
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp (hep.and (hen.and he))
  refine ⟨ε, hε, ?_⟩
  intro t ht
  have htε : dist t 0 < ε := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using ht.2
  obtain ⟨hrp, hrn, hdiff⟩ := hε' htε
  obtain ⟨hip, hin⟩ := CodexW27112.im_sign hab' hg.2 ht.1
  have hap : arg (zt (-nrm (a + b + t • (a ⨯₃ b))) a b) < -(Real.pi / 2) :=
    lt_of_not_ge (fun h => (Complex.neg_pi_div_two_le_arg_iff.mp h).elim
      (not_le.mpr hrp) (not_le.mpr hip))
  have han : Real.pi / 2 < arg (zt (-nrm (a + b - t • (a ⨯₃ b))) a b) :=
    lt_of_not_ge (fun h => (Complex.arg_le_pi_div_two_iff.mp h).elim
      (not_le.mpr hrn) (not_lt.mpr hin.le))
  intro heq
  simp only [areaSum, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons] at heq hdiff
  linarith

/-! ## Part 2. Geodesic drawings on the sphere and the faces next to their edges -/

variable {α : Type*}

/-- A geodesic drawing of a simple graph `G` on the sphere: vertices go to distinct unit vectors, the two
ends of an edge are not antipodal (so the edge is the minor arc), no vertex lies on an edge except at its
ends, and two different edges meet at most in a common end. -/
structure IsSphereDrawing (G : SimpleGraph α) (pos : α → V3) : Prop where
  unit : ∀ v, pos v ∈ S2
  inj : Function.Injective pos
  anti : ∀ ⦃u v : α⦄, G.Adj u v → pos u + pos v ≠ 0
  vert : ∀ ⦃u v w : α⦄, G.Adj u v → pos w ∈ sarc (pos u) (pos v) → w = u ∨ w = v
  edge : ∀ ⦃u v u' v' : α⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
    ∀ z ∈ sarc (pos u) (pos v), z ∈ sarc (pos u') (pos v') →
      ∃ w, z = pos w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v')

/-- The drawing as a subset of the sphere: the vertex points and the edge arcs. -/
def drawSet (G : SimpleGraph α) (pos : α → V3) : Set V3 :=
  range pos ∪ ⋃ (u : α) (v : α) (_ : G.Adj u v), sarc (pos u) (pos v)

/-- The point at offset `t` to the left of the midpoint of the arc from `u` to `v` (seen from outside). -/
noncomputable def leftPt (pos : α → V3) (u v : α) (t : ℝ) : V3 :=
  nrm (pos u + pos v + t • (pos u ⨯₃ pos v))

open Classical in
/-- A positive offset keeping the left points off the drawing (chosen once; `1` if there is none). -/
noncomputable def leftT (G : SimpleGraph α) (pos : α → V3) (u v : α) : ℝ :=
  if h : ∃ ε > 0, ∀ t ∈ Ioc (0 : ℝ) ε, leftPt pos u v t ∉ drawSet G pos then Classical.choose h else 1

/-- The face to the left of the arc from `u` to `v`: the component of the sphere minus the drawing that
contains the points just to the left of the midpoint. -/
noncomputable def leftFace (G : SimpleGraph α) (pos : α → V3) (u v : α) : Set V3 :=
  connectedComponentIn (S2 \ drawSet G pos) (leftPt pos u v (leftT G pos u v))

/-- The number of faces next to an edge. -/
noncomputable def nFaces (G : SimpleGraph α) (pos : α → V3) : ℕ :=
  (Set.range fun d : G.Dart => leftFace G pos d.fst d.snd).ncard

theorem IsSphereDrawing.mono {G H : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHG : H ≤ G) : IsSphereDrawing H pos := by
  refine ⟨h.unit, h.inj, ?_, ?_, ?_⟩
  · intro u v huv
    exact h.anti (hHG huv)
  · intro u v w huv hw
    exact h.vert (hHG huv) hw
  · intro u v u' v' huv huv' hne z hz hz'
    exact h.edge (hHG huv) (hHG huv') hne z hz hz'

theorem isClosed_drawSet [Finite α] {G : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos) :
    IsClosed (drawSet G pos) := by
  unfold drawSet
  refine (Set.finite_range pos).isClosed.union ?_
  refine isClosed_iUnion_of_finite fun u => ?_
  refine isClosed_iUnion_of_finite fun v => ?_
  refine isClosed_iUnion_of_finite fun huv => ?_
  apply isClosed_sarc
  intro t ht heq
  have hu : pos u ⬝ᵥ pos u = 1 := h.unit u
  have hv : pos v ⬝ᵥ pos v = 1 := h.unit v
  have hz := congrArg (fun x : V3 => (pos u + pos v) ⬝ᵥ x) heq
  apply h.anti huv
  apply dotProduct_self_eq_zero.mp
  simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_eq_mul,
    dotProduct_zero, hu, hv, dotProduct_comm (pos v) (pos u)] at hz ⊢
  nlinarith [hz]

namespace CodexW69834

theorem self_pos {x : V3} (hx : x ≠ 0) : 0 < x ⬝ᵥ x := by
  have hn : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun i _ => mul_self_nonneg (x i)
  exact lt_of_le_of_ne hn (Ne.symm (fun he => hx (dotProduct_self_eq_zero.mp he)))

theorem cross_ne {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hab : a ≠ b) (hp : a + b ≠ 0) : a ⨯₃ b ≠ 0 := by
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  intro hz
  have hc := cross_dot_cross a b a b
  rw [hz, zero_dotProduct, ha, hb, dotProduct_comm b a] at hc
  have hd : a ⬝ᵥ b = 1 ∨ a ⬝ᵥ b = -1 := by
    apply sq_eq_one_iff.mp
    nlinarith
  rcases hd with hd | hd
  · apply hab
    apply sub_eq_zero.mp
    apply dotProduct_self_eq_zero.mp
    simp [sub_dotProduct, dotProduct_sub, ha, hb, dotProduct_comm b a, hd]
  · apply hp
    apply dotProduct_self_eq_zero.mp
    simp [add_dotProduct, dotProduct_add, ha, hb, dotProduct_comm b a, hd]

theorem chord_ne {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hp : a + b ≠ 0) (s : ℝ) : a + s • (b-a) ≠ 0 := by
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have hh := self_pos hp
  simp only [add_dotProduct, dotProduct_add, ha, hb, dotProduct_comm b a] at hh
  intro hz
  have he := congrArg (fun x : V3 => x ⬝ᵥ (a+b)) hz
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, sub_dotProduct,
    ha, hb, dotProduct_comm b a, zero_dotProduct, smul_eq_mul] at he
  nlinarith

theorem chord_mem {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hp : a + b ≠ 0) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    nrm (a + s • (b-a)) ∈ sarc a b := by
  have hn := chord_ne ha hb hp s
  refine ⟨nrm_mem_S2 hn, s, hs, (Real.sqrt ((a+s • (b-a)) ⬝ᵥ
    (a+s • (b-a))))⁻¹, inv_pos.mpr (Real.sqrt_pos.mpr (self_pos hn)), ?_⟩
  unfold nrm
  congr 1
  module

theorem arc_dot {a b x : V3} (hx : x ∈ sarc a b) : x ⬝ᵥ (a ⨯₃ b) = 0 := by
  obtain ⟨_, s, _, c, _, rfl⟩ := hx
  simp [smul_dotProduct, add_dotProduct, dot_self_cross, dot_cross_self]

theorem strip_ne {a b : V3} (hn : a ⨯₃ b ≠ 0) (s : ℝ) {t : ℝ} (ht : 0 < t) :
    a + s • (b-a) + t • (a ⨯₃ b) ≠ 0 := by
  intro hz
  have he := congrArg (fun x : V3 => x ⬝ᵥ (a ⨯₃ b)) hz
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, dot_self_cross,
    dot_cross_self, zero_dotProduct, sub_self, smul_zero, zero_add] at he
  exact (ne_of_gt (mul_pos ht (self_pos hn))) he

theorem nrm_dot_zero {x m : V3} (hx : x ≠ 0) (he : nrm x ⬝ᵥ m = 0) : x ⬝ᵥ m = 0 := by
  have hp := inv_pos.mpr (Real.sqrt_pos.mpr (self_pos hx))
  simp only [nrm, smul_dotProduct, smul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left (ne_of_gt hp)

theorem basis_dot {a b m : V3} (hn : a ⨯₃ b ≠ 0) (hm : m ≠ 0)
    (ha : a ⬝ᵥ m = 0) (hb : b ⬝ᵥ m = 0) : (a ⨯₃ b) ⬝ᵥ m ≠ 0 := by
  have hc : (a ⨯₃ b) ⨯₃ m = 0 := by
    rw [cross_cross_eq_smul_sub_smul, ha, hb, zero_smul, zero_smul, sub_self]
  intro he
  have hh := cross_dot_cross (a ⨯₃ b) m (a ⨯₃ b) m
  rw [hc, zero_dotProduct, he, zero_mul, sub_zero] at hh
  exact (ne_of_gt (mul_pos (self_pos hn) (self_pos hm))) hh.symm

theorem continuous_nrm {x : V3} (hx : x ≠ 0) : ContinuousAt nrm x := by
  have hc : Continuous (fun y : V3 => y ⬝ᵥ y) := by fun_prop
  exact (hc.continuousAt.sqrt.inv₀ (ne_of_gt (Real.sqrt_pos.mpr (self_pos hx)))).smul
    continuousAt_id

theorem closed_strip {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hp : a+b ≠ 0)
    {K : Set V3} (hK : IsClosed K) (hd : Disjoint (sarc a b) K) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
      nrm (a+s • (b-a)+t • (a ⨯₃ b)) ∉ K := by
  have hev : ∀ᶠ t : ℝ in 𝓝 0, ∀ s ∈ Icc (0 : ℝ) 1,
      nrm (a+s • (b-a)+t • (a ⨯₃ b)) ∉ K := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
    intro s hs
    have hc : ContinuousAt (fun p : ℝ × ℝ => nrm (a+p.2 • (b-a)+p.1 • (a ⨯₃ b))) (0,s) := by
      apply ContinuousAt.comp (continuous_nrm ?_) (by fun_prop)
      simpa using chord_ne ha hb hp s
    have hm : nrm (a+s • (b-a)+(0:ℝ) • (a ⨯₃ b)) ∈ Kᶜ := by
      simp only [zero_smul, add_zero, mem_compl_iff]
      exact fun hh => Set.disjoint_left.mp hd (chord_mem ha hb hp hs) hh
    exact hc.eventually (hK.isOpen_compl.mem_nhds hm)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨ε, hε, ?_⟩
  intro s hs t ht
  apply he _ s ⟨hs.1.le, hs.2.le⟩
  have hm : min s (1-s) ≤ 1 := (min_le_left _ _).trans hs.2.le
  have htε := ht.2.trans_le (mul_le_mul_of_nonneg_left hm hε.le)
  simpa [Real.dist_eq, abs_of_pos ht.1] using htε

theorem slope {D C : ℝ} (hD : D ≠ 0) :
    ∃ ε > 0, ∀ r > 0, ∀ t > 0, t < ε*r → r*D+t*C ≠ 0 := by
  let ε := |D| / (|C|+1)
  have hp : 0 < |C|+1 := by positivity
  have he : ε * (|C|+1) = |D| := div_mul_cancel₀ _ (ne_of_gt hp)
  refine ⟨ε, div_pos (abs_pos.mpr hD) hp, ?_⟩
  intro r hr t ht htr hz
  have hbound := mul_lt_mul_of_pos_right htr hp
  have heq : |r*D| = |t*C| := by rw [show r*D = -(t*C) by linarith, abs_neg]
  rw [abs_mul, abs_mul, abs_of_pos hr, abs_of_pos ht] at heq
  nlinarith

theorem scalar_strip {A B C : ℝ} (hz : A = 0 ∨ B = 0)
    (hn : A = 0 → B = 0 → C ≠ 0) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
      A+s*(B-A)+t*C ≠ 0 := by
  by_cases hA : A = 0
  · by_cases hB : B = 0
    · refine ⟨1, zero_lt_one, ?_⟩
      intro s hs t ht
      simpa [hA, hB] using mul_ne_zero (ne_of_gt ht.1) (hn hA hB)
    · obtain ⟨ε, he, hh⟩ := slope (C := C) hB
      refine ⟨ε, he, ?_⟩
      intro s hs t ht
      simpa [hA] using hh s hs.1 t ht.1
        (ht.2.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) he.le))
  · have hB : B = 0 := hz.resolve_left hA
    obtain ⟨ε, he, hh⟩ := slope (C := C) hA
    refine ⟨ε, he, ?_⟩
    intro s hs t ht hz'
    apply hh (1-s) (sub_pos.mpr hs.2) t ht.1
      (ht.2.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) he.le))
    rw [hB] at hz'
    nlinarith

theorem plane_strip {a b m : V3} (hn : a ⨯₃ b ≠ 0) (hm : m ≠ 0)
    (hz : a ⬝ᵥ m = 0 ∨ b ⬝ᵥ m = 0) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
      nrm (a+s • (b-a)+t • (a ⨯₃ b)) ⬝ᵥ m ≠ 0 := by
  obtain ⟨ε, he, hh⟩ := scalar_strip hz (basis_dot hn hm)
  refine ⟨ε, he, ?_⟩
  intro s hs t ht hz'
  have hh' := nrm_dot_zero (strip_ne hn s ht.1) hz'
  apply hh s hs t ht
  simpa only [add_dotProduct, smul_dotProduct, sub_dotProduct, smul_eq_mul] using hh'

theorem eventual_strip {P : ℝ → ℝ → Prop}
    (hh : ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)), P s t) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)), P s t := by
  obtain ⟨δ, hδ, hh⟩ := hh
  filter_upwards [eventually_lt_nhds hδ |>.filter_mono nhdsWithin_le_nhds] with ε hε
  intro s hs t ht
  exact hh s hs t ⟨ht.1, ht.2.trans_le (mul_le_mul_of_nonneg_right hε.le
    (le_min hs.1.le (sub_nonneg.mpr hs.2.le)))⟩

end CodexW69834

/-- A thin open triangle on the left of an arc misses the drawing. -/
theorem exists_left_strip [Finite α] {G : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    {u v : α} (huv : G.Adj u v) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      nrm (pos u + s • (pos v - pos u) + t • (pos u ⨯₃ pos v)) ∉ drawSet G pos := by
  classical
  have hn : pos u ⨯₃ pos v ≠ 0 :=
    CodexW69834.cross_ne (h.unit u) (h.unit v) (fun he => huv.ne (h.inj he)) (h.anti huv)
  have each_vertex (w : α) :
      ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
        nrm (pos u+s • (pos v-pos u)+t • (pos u ⨯₃ pos v)) ≠ pos w := by
    by_cases hw : w = u ∨ w = v
    · obtain ⟨ε, he, hh⟩ := CodexW69834.plane_strip hn hn
        (Or.inl (dot_self_cross (pos u) (pos v)))
      refine ⟨ε, he, ?_⟩
      intro s hs t ht heq
      apply hh s hs t ht
      rw [heq]
      rcases hw with rfl | rfl
      · exact dot_self_cross _ _
      · exact dot_cross_self _ _
    · have hd : Disjoint (sarc (pos u) (pos v)) {pos w} := by
        rw [Set.disjoint_left]
        intro z hz hzw
        have heq : z = pos w := hzw
        exact hw (h.vert huv (heq ▸ hz))
      simpa only [mem_singleton_iff] using CodexW69834.closed_strip
        (h.unit u) (h.unit v) (h.anti huv) isClosed_singleton hd
  have each_edge (a b : α) (hab : G.Adj a b) :
      ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
        nrm (pos u+s • (pos v-pos u)+t • (pos u ⨯₃ pos v)) ∉ sarc (pos a) (pos b) := by
    by_cases he : a = u ∨ a = v ∨ b = u ∨ b = v
    · have hm : pos a ⨯₃ pos b ≠ 0 :=
        CodexW69834.cross_ne (h.unit a) (h.unit b) (fun he => hab.ne (h.inj he)) (h.anti hab)
      have hz : pos u ⬝ᵥ (pos a ⨯₃ pos b) = 0 ∨ pos v ⬝ᵥ (pos a ⨯₃ pos b) = 0 := by
        rcases he with rfl | rfl | rfl | rfl <;> simp [dot_self_cross, dot_cross_self]
      obtain ⟨ε, he, hh⟩ := CodexW69834.plane_strip hn hm hz
      refine ⟨ε, he, ?_⟩
      intro s hs t ht hm'
      exact hh s hs t ht (CodexW69834.arc_dot hm')
    · have hne : s(u,v) ≠ s(a,b) := by
        intro heq
        rcases Sym2.eq_iff.mp heq with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
        · exact he (Or.inl h₁.symm)
        · exact he (Or.inr (Or.inr (Or.inl h₁.symm)))
      have hd : Disjoint (sarc (pos u) (pos v)) (sarc (pos a) (pos b)) := by
        rw [Set.disjoint_left]
        intro z hz hz'
        obtain ⟨w, _, hw, hw'⟩ := h.edge huv hab hne z hz hz'
        rcases hw with rfl | rfl <;> rcases hw' with hw' | hw' <;> simp_all
      have hc : IsClosed (sarc (pos a) (pos b)) := by
        apply isClosed_sarc
        intro r hr
        have heq : (1-r) • pos a+r • pos b = pos a+r • (pos b-pos a) := by module
        rw [heq]
        exact CodexW69834.chord_ne (h.unit a) (h.unit b) (h.anti hab) r
      exact CodexW69834.closed_strip (h.unit u) (h.unit v) (h.anti huv) hc hd
  have evv := Filter.eventually_all.mpr (fun w => CodexW69834.eventual_strip (each_vertex w))
  have eve (a b : α) : ∀ᶠ ε : ℝ in 𝓝[>] 0, G.Adj a b →
      ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
        nrm (pos u+s • (pos v-pos u)+t • (pos u ⨯₃ pos v)) ∉ sarc (pos a) (pos b) := by
    by_cases hab : G.Adj a b
    · exact (CodexW69834.eventual_strip (each_edge a b hab)).mono (fun ε hε _ => hε)
    · exact Filter.Eventually.of_forall (fun _ hh => (hab hh).elim)
  have evall := Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (eve a))
  have evpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hv, he⟩ := (evpos.and (evv.and evall)).exists
  refine ⟨ε, hε, ?_⟩
  intro s hs t ht hm
  rcases hm with ⟨w, hw⟩ | hm
  · exact hv w s hs t ht hw.symm
  · obtain ⟨a, hm⟩ := mem_iUnion.mp hm
    obtain ⟨b, hm⟩ := mem_iUnion.mp hm
    obtain ⟨hab, hm⟩ := mem_iUnion.mp hm
    exact he a b hab s hs t ht hm

namespace CodexW57800

lemma nrm_scale (v : V3) {c : ℝ} (hc : 0 < c) : nrm (c • v) = nrm v := by
  unfold nrm
  rw [smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul]
  rw [← mul_assoc, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le,
    _root_.mul_inv_rev, smul_smul]
  congr 1
  simp [mul_assoc, hc.ne']

lemma offset_ne {a b : V3} (hab : a + b ≠ 0) (t : ℝ) :
    a + b + t • (a ⨯₃ b) ≠ 0 := by
  intro hz
  have ho : (a + b) ⬝ᵥ (a ⨯₃ b) = 0 := by
    rw [add_dotProduct, dot_self_cross, dot_cross_self, add_zero]
  have hh := congrArg (fun w => (a + b) ⬝ᵥ w) hz
  rw [dotProduct_add, dotProduct_smul, ho, smul_zero, add_zero,
    dotProduct_zero] at hh
  exact hab (dotProduct_self_eq_zero.mp hh)

lemma continuous_offset {a b : V3} (hab : a + b ≠ 0) :
    Continuous (fun t : ℝ => nrm (a + b + t • (a ⨯₃ b))) := by
  have hf : Continuous (fun t : ℝ => a + b + t • (a ⨯₃ b)) := by fun_prop
  unfold nrm
  have hn : ∀ t : ℝ, Real.sqrt ((a + b + t • (a ⨯₃ b)) ⬝ᵥ
      (a + b + t • (a ⨯₃ b))) ≠ 0 := by
    intro t
    apply (Real.sqrt_ne_zero (Finset.sum_nonneg (fun i _ => mul_self_nonneg _))).2
    exact fun hz => offset_ne hab t (dotProduct_self_eq_zero.mp hz)
  exact (((hf.dotProduct hf).sqrt).inv₀ hn).smul hf

end CodexW57800

theorem exists_leftPt_mem [Finite α] {G : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    {u v : α} (huv : G.Adj u v) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, leftPt pos u v t ∈ leftFace G pos u v := by
  classical
  obtain ⟨δ, hδ, hstrip⟩ := exists_left_strip h huv
  have hex : ∃ ε > 0, ∀ t ∈ Ioc (0 : ℝ) ε, leftPt pos u v t ∉ drawSet G pos := by
    refine ⟨δ / 2, by positivity, ?_⟩
    intro t ht
    have ht' : t / 2 ∈ Ioo (0 : ℝ) (δ * min (1 / 2 : ℝ) (1 - 1 / 2)) := by
      constructor
      · exact div_pos ht.1 (by norm_num)
      · norm_num
        linarith [ht.2]
    have hs := hstrip (1 / 2) (by norm_num) (t / 2) ht'
    have he : pos u + pos v + t • (pos u ⨯₃ pos v) =
        (2 : ℝ) • (pos u + (1 / 2 : ℝ) • (pos v - pos u) +
          (t / 2) • (pos u ⨯₃ pos v)) := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simpa only [leftPt, he, CodexW57800.nrm_scale _ (by norm_num : (0 : ℝ) < 2)] using hs
  have hT : 0 < leftT G pos u v ∧
      ∀ t ∈ Ioc (0 : ℝ) (leftT G pos u v), leftPt pos u v t ∉ drawSet G pos := by
    simpa only [leftT, dif_pos hex] using Classical.choose_spec hex
  refine ⟨leftT G pos u v, hT.1, ?_⟩
  intro t ht
  have hc : Continuous (leftPt pos u v) := CodexW57800.continuous_offset (h.anti huv)
  have hp : IsPreconnected (leftPt pos u v '' Ioc (0 : ℝ) (leftT G pos u v)) :=
    isPreconnected_Ioc.image _ hc.continuousOn
  apply hp.subset_connectedComponentIn
    (x := leftPt pos u v (leftT G pos u v))
    (F := S2 \ drawSet G pos)
    ⟨leftT G pos u v, ⟨hT.1, le_rfl⟩, rfl⟩
    (by
      rintro z ⟨s, hs, rfl⟩
      exact ⟨nrm_mem_S2 (CodexW57800.offset_ne (h.anti huv) s), hT.2 s hs⟩)
  exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

theorem one_le_nFaces [Finite α] {G : SimpleGraph α} {pos : α → V3} {u v : α} (huv : G.Adj u v) :
    1 ≤ nFaces G pos := by
  letI : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  unfold nFaces
  apply (Set.ncard_pos (Set.finite_range _)).2
  exact ⟨leftFace G pos u v, ⟨⟨(u, v), huv⟩, rfl⟩⟩

theorem leftFace_subset [Finite α] {G H H' : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHH' : H ≤ H') (hH'G : H' ≤ G) {u v : α} (huv : H.Adj u v) :
    leftFace H' pos u v ⊆ leftFace H pos u v := by
  obtain ⟨ε, hε, hmem⟩ := exists_leftPt_mem (h.mono (hHH'.trans hH'G)) huv
  obtain ⟨δ, hδ, hmem'⟩ := exists_leftPt_mem (h.mono hH'G) (hHH' huv)
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε hδ)
  have htH := hmem t ⟨ht0, lt_of_lt_of_le ht (min_le_left ε δ)⟩
  have htH' := hmem' t ⟨ht0, lt_of_lt_of_le ht (min_le_right ε δ)⟩
  have hd : drawSet H pos ⊆ drawSet H' pos := by
    intro z hz
    simp only [drawSet, mem_union, mem_iUnion] at hz ⊢
    rcases hz with hz | ⟨a, b, hab, hz⟩
    · exact Or.inl hz
    · exact Or.inr ⟨a, b, hHH' hab, hz⟩
  dsimp only [leftFace] at htH htH' ⊢
  rw [connectedComponentIn_eq htH', connectedComponentIn_eq htH]
  exact connectedComponentIn_mono _ (fun z hz => ⟨hz.1, fun hzH => hz.2 (hd hzH)⟩)

namespace CodexW98621

theorem mid_ne_left {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hne : a ≠ b) :
    nrm (a + b) ≠ a := by
  intro he
  change a ⬝ᵥ a = 1 at ha
  change b ⬝ᵥ b = 1 at hb
  have h₁ := congrArg (fun x : V3 => x ⬝ᵥ a) he
  have h₂ := congrArg (fun x : V3 => x ⬝ᵥ b) he
  simp only [nrm, smul_dotProduct, add_dotProduct, smul_eq_mul, ha, hb,
    dotProduct_comm b a] at h₁ h₂
  have hab : a ⬝ᵥ b = 1 := by nlinarith [h₁, h₂]
  apply hne
  apply sub_eq_zero.mp
  apply dotProduct_self_eq_zero.mp
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, ha, hb, dotProduct_comm b a, hab]
  norm_num

theorem mid_mem {a b : V3} (hab : a + b ≠ 0) : nrm (a + b) ∈ sarc a b := by
  have hp : 0 < (a + b) ⬝ᵥ (a + b) := by
    have hnn : 0 ≤ (a + b) ⬝ᵥ (a + b) :=
      Finset.sum_nonneg (fun i _ => mul_self_nonneg ((a + b) i))
    exact lt_of_le_of_ne hnn (fun he => hab (dotProduct_self_eq_zero.mp he.symm))
  refine ⟨nrm_mem_S2 hab, 1 / 2, by norm_num,
    2 * (Real.sqrt ((a + b) ⬝ᵥ (a + b)))⁻¹, by positivity, ?_⟩
  ext i
  simp only [nrm, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

end CodexW98621

theorem mid_not_mem_drawSet {G H : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) :
    nrm (pos u + pos v) ∉ drawSet H pos := by
  have hne : pos u ≠ pos v := fun he => huv.ne (h.inj he)
  have hm := CodexW98621.mid_mem (h.anti huv)
  have hmu := CodexW98621.mid_ne_left (h.unit u) (h.unit v) hne
  have hmv : nrm (pos u + pos v) ≠ pos v := by
    rw [add_comm]
    exact CodexW98621.mid_ne_left (h.unit v) (h.unit u) hne.symm
  have hnv : ∀ w, nrm (pos u + pos v) ≠ pos w := by
    intro w he
    have hw := h.vert huv (he ▸ hm)
    rcases hw with rfl | rfl
    · exact hmu he
    · exact hmv he
  intro hz
  rcases hz with hz | hz
  · obtain ⟨w, hw⟩ := hz
    exact hnv w hw.symm
  · simp only [mem_iUnion] at hz
    obtain ⟨a, b, hab, hz⟩ := hz
    have hdiff : s(u, v) ≠ s(a, b) := by
      intro he
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn hab
      · exact hn hab.symm
    obtain ⟨w, hw, _⟩ := h.edge huv (hHG hab) hdiff _ hm hz
    exact hnv w hw

theorem leftFace_new_subset [Finite α] {G H : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) :
    leftFace (H ⊔ SimpleGraph.edge u v) pos u v ⊆
        connectedComponentIn (S2 \ drawSet H pos) (nrm (pos u + pos v)) ∧
      leftFace (H ⊔ SimpleGraph.edge u v) pos v u ⊆
        connectedComponentIn (S2 \ drawSet H pos) (nrm (pos u + pos v)) := by
  let K := H ⊔ SimpleGraph.edge u v
  have hHK : H ≤ K := le_sup_left
  have hKG : K ≤ G := sup_le hHG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
  have hK : IsSphereDrawing K pos := h.mono hKG
  have hdraw : drawSet H pos ⊆ drawSet K pos := by
    simp only [drawSet, Set.subset_def, mem_union, mem_iUnion]
    rintro z (hz | ⟨a, b, hab, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨a, b, hHK hab, hz⟩
  have hside : ∀ a b, K.Adj a b → nrm (pos a + pos b) ∉ drawSet H pos →
      leftFace K pos a b ⊆
        connectedComponentIn (S2 \ drawSet H pos) (nrm (pos a + pos b)) := by
    intro a b hab hm
    have hsub : leftFace K pos a b ⊆ S2 \ drawSet H pos := by
      intro z hz
      have hzK := connectedComponentIn_subset _ _ hz
      exact ⟨hzK.1, fun hzH => hzK.2 (hdraw hzH)⟩
    obtain ⟨ε, hε, ht⟩ := exists_leftPt_mem hK hab
    have hc : ContinuousAt (leftPt pos a b) 0 := by
      let f : ℝ → V3 := fun t => pos a + pos b + t • (pos a ⨯₃ pos b)
      have hf : Continuous f := by
        dsimp [f]
        fun_prop
      have hd : Continuous (fun t => f t ⬝ᵥ f t) := by
        unfold dotProduct
        fun_prop
      have hnz : Real.sqrt (f 0 ⬝ᵥ f 0) ≠ 0 := by
        apply (Real.sqrt_ne_zero (by
          unfold dotProduct
          exact Finset.sum_nonneg fun i _ => mul_self_nonneg _)).2
        apply mt dotProduct_self_eq_zero.mp
        simpa [f] using hK.anti hab
      exact ((Real.continuous_sqrt.comp hd).continuousAt.inv₀ hnz).smul hf.continuousAt
    have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) ε) := by
      rw [closure_Ioo hε.ne]
      exact ⟨le_rfl, hε.le⟩
    have hmid : nrm (pos a + pos b) ∈ closure (leftFace K pos a b) := by
      have hi : leftPt pos a b '' Ioo (0 : ℝ) ε ⊆ leftFace K pos a b := by
        rintro z ⟨t, ht', rfl⟩
        exact ht t ht'
      have hz := closure_mono hi (mem_closure_image hc hzero)
      simpa only [leftPt, zero_smul, add_zero] using hz
    have hp : IsPreconnected (insert (nrm (pos a + pos b)) (leftFace K pos a b)) := by
      apply (isPreconnected_connectedComponentIn (F := S2 \ drawSet K pos)
        (x := leftPt pos a b (leftT K pos a b))).subset_closure
      · exact subset_insert _ _
      · exact insert_subset hmid subset_closure
    exact (subset_insert _ _).trans
      (hp.subset_connectedComponentIn (mem_insert _ _)
        (insert_subset ⟨nrm_mem_S2 (hK.anti hab), hm⟩ hsub))
  have huvK : K.Adj u v := by
    apply (show SimpleGraph.edge u v ≤ K from le_sup_right)
    exact (SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
  have hm := mid_not_mem_drawSet h hHG huv hn
  constructor
  · exact hside u v huvK hm
  · simpa only [add_comm (pos v) (pos u)] using
      hside v u huvK.symm (by simpa only [add_comm (pos v) (pos u)] using hm)

namespace CodexW67078

theorem zip_close {β γ : Type*} (l : List β) (f g : β → γ) (a b : γ) :
    (l.map f ++ [a]).zip (l.map g ++ [b]) =
      l.map (fun x => (f x, g x)) ++ [(a, b)] := by
  induction l with
  | nil => rfl
  | cons x l ih => simpa using congrArg (List.cons (f x, g x)) ih

theorem walk_edges {H : SimpleGraph α} {u v : α} (p : H.Walk u v) (pos : α → V3) :
    cycEdges (p.support.map pos) =
      p.darts.map (fun d => (pos d.fst, pos d.snd)) ++ [(pos v, pos u)] := by
  unfold cycEdges
  have hr : (p.support.map pos).rotate 1 =
      p.darts.map (fun d => pos d.snd) ++ [pos u] := by
    rw [← p.cons_map_snd_darts]
    simp
  rw [hr, ← p.map_fst_darts_append]
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_map]
  exact CodexW67078.zip_close _ _ _ _ _

end CodexW67078

theorem leftFace_ne_of_reachable [Finite α] {G H : SimpleGraph α} {pos : α → V3}
    (h : IsSphereDrawing G pos) (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v)
    (hr : H.Reachable u v) :
    leftFace (H ⊔ SimpleGraph.edge u v) pos u v ≠ leftFace (H ⊔ SimpleGraph.edge u v) pos v u := by
  classical
  let K := H ⊔ SimpleGraph.edge u v
  have hKG : K ≤ G := sup_le hHG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
  have hK : IsSphereDrawing K pos := h.mono hKG
  have hk : K.Adj u v := Or.inr ((SimpleGraph.edge_adj u v u v).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩)
  let p : H.Walk u v := hr.some
  let L : List (V3 × V3) := p.darts.map fun d => (pos d.fst, pos d.snd)
  let E : List (V3 × V3) := L ++ [(pos v, pos u)]
  have hcycle : cycEdges (p.support.map pos) = E := CodexW67078.walk_edges p pos
  have hL : arcUnion L ⊆ drawSet H pos := by
    intro z hz
    simp only [arcUnion, Set.mem_iUnion] at hz
    rcases hz with ⟨e, he, hz⟩
    rcases List.mem_map.mp he with ⟨d, hd, rfl⟩
    exact Or.inr (Set.mem_iUnion.mpr ⟨d.fst, Set.mem_iUnion.mpr
      ⟨d.snd, Set.mem_iUnion.mpr ⟨d.adj, hz⟩⟩⟩)
  have hdraw : drawSet H pos ⊆ drawSet K pos := by
    intro z hz
    rcases hz with hz | hz
    · exact Or.inl hz
    · simp only [Set.mem_iUnion] at hz
      rcases hz with ⟨a, b, hab, hz⟩
      exact Or.inr (Set.mem_iUnion.mpr ⟨a, Set.mem_iUnion.mpr
        ⟨b, Set.mem_iUnion.mpr ⟨Or.inl hab, hz⟩⟩⟩)
  have hE : arcUnion E ⊆ drawSet K pos := by
    intro z hz
    simp only [arcUnion, Set.mem_iUnion] at hz
    rcases hz with ⟨e, he, hz⟩
    rcases List.mem_append.mp he with he | he
    · exact hdraw (hL (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he, hz⟩⟩))
    · have heq : e = (pos v, pos u) := List.mem_singleton.mp he
      subst e
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr
        ⟨u, Set.mem_iUnion.mpr ⟨hk.symm, hz⟩⟩⟩)
  have hgood : ∀ e ∈ L ++ [], e.1 ∈ S2 ∧ e.2 ∈ S2 ∧ e.1 + e.2 ≠ 0 := by
    intro e he
    simp only [List.append_nil] at he
    rcases List.mem_map.mp he with ⟨d, hd, rfl⟩
    exact ⟨h.unit _, h.unit _, h.anti (hHG d.adj)⟩
  have hmid : nrm (pos v + pos u) ∉ arcUnion (L ++ []) := by
    simpa only [List.append_nil, add_comm] using
      (fun hz => mid_not_mem_drawSet h hHG huv hn (hL hz))
  obtain ⟨ε, hε, hjump⟩ := areaSum_jump L [] (h.unit v) (h.unit u)
    (fun he => huv.ne (h.inj he).symm) (h.anti huv.symm) hgood hmid
  obtain ⟨δ, hδ, hleft⟩ := exists_leftPt_mem hK hk
  obtain ⟨η, hη, hright⟩ := exists_leftPt_mem hK hk.symm
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε (lt_min hδ hη))
  have htε : t < ε := lt_of_lt_of_le ht (min_le_left _ _)
  have htδ : t < δ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have htη : t < η := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  intro heq
  have hdis : Disjoint (leftFace K pos u v) (arcUnion (cycEdges (p.support.map pos))) := by
    rw [hcycle]
    apply Set.disjoint_left.mpr
    intro z hz hzE
    exact (connectedComponentIn_subset _ _ hz).2 (hE hzE)
  have hunit : ∀ x ∈ p.support.map pos, x ∈ S2 := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
    exact h.unit w
  have hanti : ∀ e ∈ cycEdges (p.support.map pos), e.1 + e.2 ≠ 0 := by
    rw [hcycle]
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (hgood e (by simpa using he)).2.2
    · have heq : e = (pos v, pos u) := List.mem_singleton.mp he
      subst e
      exact h.anti huv.symm
  have hequal := areaSum_eq_of_isPreconnected hunit hanti
    (K := leftFace K pos u v) isPreconnected_connectedComponentIn
    (fun z hz => (connectedComponentIn_subset _ _ hz).1) hdis
    (x := leftPt pos v u t) (y := leftPt pos u v t)
    (by rw [heq]; exact hright t ⟨ht0, htη⟩) (hleft t ⟨ht0, htδ⟩)
  rw [hcycle] at hequal
  apply hjump t ⟨ht0, htε⟩
  convert hequal using 1
  · rfl
  · congr 2
    unfold leftPt
    congr 1
    rw [← cross_anticomm (pos u) (pos v), smul_neg, sub_neg_eq_add, add_comm (pos v) (pos u)]

namespace CodexW92893

theorem face_nonempty [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (h : IsSphereDrawing G pos) {u v : α} (huv : G.Adj u v) :
    (leftFace G pos u v).Nonempty := by
  obtain ⟨ε, hε, ht⟩ := exists_leftPt_mem h huv
  exact ⟨leftPt pos u v (ε / 2), ht (ε / 2) ⟨by linarith, by linarith⟩⟩

theorem component_eq {S : Set V3} {x y z : V3}
    (hx : z ∈ connectedComponentIn S x) (hy : z ∈ connectedComponentIn S y) :
    connectedComponentIn S x = connectedComponentIn S y :=
  (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

end CodexW92893

theorem nFaces_add_edge [Finite α] {G H : SimpleGraph α} {pos : α → V3} (h : IsSphereDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) (hr : H.Reachable u v) :
    nFaces H pos + 1 ≤ nFaces (H ⊔ SimpleGraph.edge u v) pos := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  let K := H ⊔ SimpleGraph.edge u v
  have hHK : H ≤ K := le_sup_left
  have hKG : K ≤ G := sup_le hHG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
  have hK : IsSphereDrawing K pos := h.mono hKG
  have huvK : K.Adj u v :=
    Or.inr ((SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩)
  let A := Set.range fun d : H.Dart => leftFace H pos d.fst d.snd
  let B := Set.range fun d : K.Dart => leftFace K pos d.fst d.snd
  letI : Fintype A := (Set.finite_range fun d : H.Dart =>
    leftFace H pos d.fst d.snd).fintype
  letI : Fintype B := (Set.finite_range fun d : K.Dart =>
    leftFace K pos d.fst d.snd).fintype
  let d : A → H.Dart := fun R => Classical.choose R.property
  have hd (R : A) : leftFace H pos (d R).fst (d R).snd = R.val :=
    Classical.choose_spec R.property
  let f : A → B := fun R =>
    ⟨leftFace K pos (d R).fst (d R).snd,
      ⟨⟨((d R).fst, (d R).snd), hHK (d R).adj⟩, rfl⟩⟩
  have hfsub (R : A) : (f R).val ⊆ R.val := by
    rw [← hd R]
    exact leftFace_subset h hHK hKG (d R).adj
  have hfne (R : A) : ((f R).val).Nonempty :=
    CodexW92893.face_nonempty hK (hHK (d R).adj)
  have hfinj : Function.Injective f := by
    intro R S heq
    obtain ⟨z, hz⟩ := hfne R
    have hzR : z ∈ R.val := hfsub R hz
    have hzS : z ∈ S.val := hfsub S (by simpa only [heq] using hz)
    apply Subtype.ext
    rw [← hd R] at hzR
    rw [← hd S] at hzS
    rw [← hd R, ← hd S]
    exact CodexW92893.component_eq hzR hzS
  let a : B := ⟨leftFace K pos u v, ⟨⟨(u, v), huvK⟩, rfl⟩⟩
  let b : B := ⟨leftFace K pos v u, ⟨⟨(v, u), huvK.symm⟩, rfl⟩⟩
  have hab : a ≠ b := by
    intro heq
    exact leftFace_ne_of_reachable h hHG huv hn hr (congrArg Subtype.val heq)
  let C := connectedComponentIn (S2 \ drawSet H pos) (nrm (pos u + pos v))
  have hac : a.val ⊆ C := (leftFace_new_subset h hHG huv hn).1
  have hbc : b.val ⊆ C := (leftFace_new_subset h hHG huv hn).2
  have hnot : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨R, hR⟩ := hs a
    obtain ⟨S, hS⟩ := hs b
    have hRC : R.val = C := by
      obtain ⟨z, hz⟩ := hfne R
      have hzR := hfsub R hz
      have hzC : z ∈ C := hac (by simpa only [hR] using hz)
      rw [← hd R] at hzR ⊢
      exact CodexW92893.component_eq hzR hzC
    have hSC : S.val = C := by
      obtain ⟨z, hz⟩ := hfne S
      have hzS := hfsub S hz
      have hzC : z ∈ C := hbc (by simpa only [hS] using hz)
      rw [← hd S] at hzS ⊢
      exact CodexW92893.component_eq hzS hzC
    have hRS : R = S := Subtype.ext (hRC.trans hSC.symm)
    exact hab (hR.symm.trans ((congrArg f hRS).trans hS))
  have hcard := Fintype.card_lt_of_injective_not_surjective f hfinj hnot
  have hA : Fintype.card A = nFaces H pos := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  have hB : Fintype.card B = nFaces K pos := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    rfl
  rw [hA, hB] at hcard
  exact hcard

theorem nFaces_le_of_le [Fintype α] [DecidableEq α] {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {pos : α → V3} (h : IsSphereDrawing G pos) (hHG : H ≤ G) (hH : H.Connected) :
    nFaces H pos + (G.edgeFinset.card - H.edgeFinset.card) ≤ nFaces G pos := by
  classical
  suffices aux : ∀ n (K : SimpleGraph α) [DecidableRel K.Adj],
      K ≤ G → K.Connected → G.edgeFinset.card - K.edgeFinset.card = n →
      nFaces K pos + n ≤ nFaces G pos by
    exact aux _ H hHG hH rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K inst hKG hK hn
    by_cases he : K = G
    · subst K
      have hn0 : n = 0 := by
        simpa only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card', Nat.sub_self]
          using hn.symm
      simp only [hn0, Nat.add_zero, le_refl]
    · have hex : ∃ u v, G.Adj u v ∧ ¬ K.Adj u v := by
        by_contra! hh
        apply he
        apply le_antisymm hKG
        intro u v huv
        exact hh u v huv
      obtain ⟨u, v, huv, hnot⟩ := hex
      let L := K ⊔ SimpleGraph.edge u v
      have hKL : K ≤ L := le_sup_left
      have hLG : L ≤ G := sup_le hKG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
      have hL : L.Connected := SimpleGraph.Connected.mono hKL hK
      have hc : L.edgeFinset.card = K.edgeFinset.card + 1 :=
        K.card_edgeFinset_sup_edge hnot huv.ne
      have hcard : L.edgeFinset.card ≤ G.edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono hLG)
      have hlt : G.edgeFinset.card - L.edgeFinset.card < n := by omega
      have hi := ih (G.edgeFinset.card - L.edgeFinset.card) hlt L hLG hL (by
        simp only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'])
      have hf := nFaces_add_edge h hKG huv hnot (hK u v)
      change nFaces K pos + 1 ≤ nFaces L pos at hf
      omega

/-- **Euler's bound** for a connected geodesic drawing on the sphere: `E + 2 ≤ V + F`. -/
theorem euler_lower [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (h : IsSphereDrawing G pos) (hc : G.Connected) (h2 : 2 ≤ Fintype.card α) :
    G.edgeFinset.card + 2 ≤ Fintype.card α + nFaces G pos := by
  classical
  obtain ⟨T, hTG, hT⟩ := hc.exists_isTree_le
  have hcard := hT.card_edgeFinset
  have hpos : 0 < T.edgeFinset.card := by omega
  have hne : T ≠ ⊥ := T.edgeFinset_nonempty.mp (Finset.card_pos.mp hpos)
  obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hne
  have hfaces : 1 ≤ nFaces T pos := one_le_nFaces huv
  have hbound := nFaces_le_of_le h hTG hT.connected
  have hle : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hTG)
  omega

/-! ## Part 3. Turning around a face -/

/-- A unit vector orthogonal to `v`, chosen by a fixed rule. -/
noncomputable def frame1 (v : V3) : V3 :=
  if v ⨯₃ ![0, 0, 1] ≠ 0 then nrm (v ⨯₃ ![0, 0, 1]) else nrm (v ⨯₃ ![1, 0, 0])

/-- The direction of `w` seen from `v`, as an angle in the tangent plane at `v` (frame `frame1 v`,
`v ⨯₃ frame1 v`; counterclockwise seen from outside). -/
noncomputable def ang (pos : α → V3) (v w : α) : ℝ :=
  arg ⟨pos w ⬝ᵥ frame1 (pos v), pos w ⬝ᵥ (pos v ⨯₃ frame1 (pos v))⟩

/-- The clockwise turn at `v` from the arc towards `u` to the arc towards `w`, in `(0, 2π]`. -/
noncomputable def gap (pos : α → V3) (v u w : α) : ℝ :=
  toIocMod Real.two_pi_pos 0 (ang pos v u - ang pos v w)

open Classical in
/-- The first neighbour of `v` clockwise after `u` (`u` itself when it is the only neighbour). -/
noncomputable def nextNb [Fintype α] (G : SimpleGraph α) (pos : α → V3) (v u : α) : α :=
  if h : (Finset.univ.filter (G.Adj v)).Nonempty then
    Classical.choose ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) h)
  else u

theorem nextNb_adj [Fintype α] {G : SimpleGraph α} {pos : α → V3} {v u : α} (h : G.Adj v u) :
    G.Adj v (nextNb G pos v u) := by
  classical
  have hn : (Finset.univ.filter (G.Adj v)).Nonempty := ⟨u, by simp [h]⟩
  rw [nextNb, dif_pos hn]
  exact (Finset.mem_filter.mp
    (Classical.choose_spec
      ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) hn)).1).2

theorem gap_nextNb_le [Fintype α] {G : SimpleGraph α} {pos : α → V3} {v u w : α} (h : G.Adj v u)
    (hw : G.Adj v w) : gap pos v u (nextNb G pos v u) ≤ gap pos v u w := by
  classical
  have hn : (Finset.univ.filter (G.Adj v)).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩
  rw [nextNb, dif_pos hn]
  exact (Classical.choose_spec
    ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) hn)).2 w
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)

namespace CodexW63033

lemma frame_good {v : V3} (hv : v ∈ S2) :
    frame1 v ∈ S2 ∧ v ⬝ᵥ frame1 v = 0 := by
  have hn : v ≠ 0 := by
    intro he
    simpa [S2, he] using hv
  have hx : v ⨯₃ ![0, 0, 1] = 0 → v ⨯₃ ![1, 0, 0] ≠ 0 := by
    intro hz he
    apply hn
    have h0 := congrFun hz 1
    have h1 := congrFun hz 0
    have h2 := congrFun he 1
    simp [cross_apply] at h0 h1 h2
    ext i
    fin_cases i <;> simp_all
  unfold frame1
  split_ifs with hh
  · exact ⟨nrm_mem_S2 hh, by simp [nrm]⟩
  · exact ⟨nrm_mem_S2 (hx (not_ne_iff.mp hh)), by simp [nrm]⟩

lemma expand {v f : V3} (hv : v ⬝ᵥ v = 1) (hf : f ⬝ᵥ f = 1)
    (ho : v ⬝ᵥ f = 0) (x : V3) :
    x = (x ⬝ᵥ v) • v + (x ⬝ᵥ f) • f + (x ⬝ᵥ (v ⨯₃ f)) • (v ⨯₃ f) := by
  have ho' : f ⬝ᵥ v = 0 := by rw [dotProduct_comm, ho]
  have hg : (v ⨯₃ f) ⬝ᵥ (v ⨯₃ f) = 1 := by
    rw [cross_dot_cross, hv, hf, ho, ho']
    norm_num
  have hgv : (v ⨯₃ f) ⨯₃ v = f := by
    rw [cross_cross_eq_smul_sub_smul, hv, ho']
    simp
  have hgf : (v ⨯₃ f) ⨯₃ f = -v := by
    rw [cross_cross_eq_smul_sub_smul, ho, hf]
    simp
  have he := cross_cross_eq_smul_sub_smul' (v ⨯₃ f) x (v ⨯₃ f)
  rw [hg, one_smul, cross_cross_eq_smul_sub_smul' x v f,
    map_sub, map_smul, map_smul, hgv, hgf] at he
  ext i
  have hi := congrFun he i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul] at hi ⊢
  rw [dotProduct_comm v x] at hi
  linarith

lemma tangent_ne {v x f : V3} (hv : v ∈ S2) (hx : x ∈ S2)
    (hf : f ∈ S2) (ho : v ⬝ᵥ f = 0) (hne : x ≠ v) (ha : v + x ≠ 0) :
    (⟨x ⬝ᵥ f, x ⬝ᵥ (v ⨯₃ f)⟩ : ℂ) ≠ 0 := by
  intro hz
  have hr := congrArg Complex.re hz
  have hi := congrArg Complex.im hz
  simp only [Complex.zero_re, Complex.zero_im] at hr hi
  have he := CodexW63033.expand hv hf ho x
  simp only [hr, hi, zero_smul, add_zero] at he
  have hn : (x ⬝ᵥ v) * (x ⬝ᵥ v) = 1 := by
    have hh : x ⬝ᵥ x = 1 := hx
    rw [he, smul_dotProduct, dotProduct_smul, hv] at hh
    simpa using hh
  rcases mul_self_eq_one_iff.mp hn with hp | hp
  · apply hne
    simpa [hp] using he
  · apply ha
    rw [he, hp]
    simp

lemma cone_mem {v x y : V3} (hy : y ∈ S2) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 < b) (he : y = a • v + b • x) : y ∈ sarc v x := by
  have hs : 0 < a + b := by linarith
  refine ⟨hy, b / (a + b), ⟨div_nonneg hb.le hs.le, (div_le_one hs).mpr ?_⟩,
    a + b, hs, ?_⟩
  · linarith
  · rw [he]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    <;> ring

end CodexW63033

theorem ang_ne {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos) {v u w : α}
    (hu : G.Adj v u) (hw : G.Adj v w) (hne : u ≠ w) : ang pos v u ≠ ang pos v w := by
  intro heq
  obtain ⟨hf, ho⟩ := CodexW63033.frame_good (hd.unit v)
  let f := frame1 (pos v)
  let zu : ℂ := ⟨pos u ⬝ᵥ f, pos u ⬝ᵥ (pos v ⨯₃ f)⟩
  let zw : ℂ := ⟨pos w ⬝ᵥ f, pos w ⬝ᵥ (pos v ⨯₃ f)⟩
  have hzu : zu ≠ 0 := CodexW63033.tangent_ne (hd.unit v) (hd.unit u) hf ho
    (fun hh => hu.ne (hd.inj hh).symm) (hd.anti hu)
  have hzw : zw ≠ 0 := CodexW63033.tangent_ne (hd.unit v) (hd.unit w) hf ho
    (fun hh => hw.ne (hd.inj hh).symm) (hd.anti hw)
  have harg : zw.arg = zu.arg := heq.symm
  let c : ℝ := ‖zu‖ / ‖zw‖
  have hc : 0 < c := div_pos (norm_pos_iff.mpr hzu) (norm_pos_iff.mpr hzw)
  have he : c • zw = zu := by
    simpa only [c, Complex.real_smul, Complex.ofReal_div] using
      (Complex.arg_eq_arg_iff hzw hzu).mp harg
  have hr : c * (pos w ⬝ᵥ f) = pos u ⬝ᵥ f := by
    simpa [zu, zw] using congrArg Complex.re he
  have hi : c * (pos w ⬝ᵥ (pos v ⨯₃ f)) = pos u ⬝ᵥ (pos v ⨯₃ f) :=
    by simpa [zu, zw] using congrArg Complex.im he
  let a : ℝ := pos u ⬝ᵥ pos v - c * (pos w ⬝ᵥ pos v)
  have hrel : pos u = a • pos v + c • pos w := by
    have hu' := CodexW63033.expand (hd.unit v) hf ho (pos u)
    have hw' := CodexW63033.expand (hd.unit v) hf ho (pos w)
    ext i
    have hui := congrFun hu' i
    have hwi := congrFun hw' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hui hwi ⊢
    change pos u i = a * pos v i + c * pos w i
    dsimp [a]
    dsimp [f] at hr hi
    rw [← hr, ← hi] at hui
    nlinarith [hui, hwi]
  rcases le_or_gt 0 a with ha | ha
  · have hm := CodexW63033.cone_mem (hd.unit u) ha hc hrel
    rcases hd.vert hw hm with hh | hh
    · exact hu.ne hh.symm
    · exact hne hh
  · have hrel' : pos w = (-a / c) • pos v + (1 / c) • pos u := by
      ext i
      have hh := congrFun hrel i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
      field_simp
      nlinarith
    have hm := CodexW63033.cone_mem (hd.unit w)
      (div_nonneg (by linarith) hc.le) (div_pos zero_lt_one hc) hrel'
    rcases hd.vert hu hm with hh | hh
    · exact hw.ne hh.symm
    · exact hne hh.symm

theorem nextNb_eq_self [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {v u : α} (h : G.Adj v u) (he : nextNb G pos v u = u) : ∀ w, G.Adj v w → w = u := by
  intro w hw
  by_contra hwu
  have hne := ang_ne hd h hw (Ne.symm hwu)
  have hmin := gap_nextNb_le (pos := pos) h hw
  rw [he] at hmin
  have hself : gap pos v u u = 2 * Real.pi := by
    simp only [gap, sub_self, toIocMod_apply_left, zero_add]
  rw [hself] at hmin
  have hu₁ : -Real.pi < ang pos v u := Complex.neg_pi_lt_arg _
  have hu₂ : ang pos v u ≤ Real.pi := Complex.arg_le_pi _
  have hw₁ : -Real.pi < ang pos v w := Complex.neg_pi_lt_arg _
  have hw₂ : ang pos v w ≤ Real.pi := Complex.arg_le_pi _
  have hlt : gap pos v u w < 2 * Real.pi := by
    unfold gap
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [← toIocMod_add_right Real.two_pi_pos 0 (ang pos v u - ang pos v w)]
      rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
      linarith
    · rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
      linarith
  exact (not_lt_of_ge hmin) hlt

/-- The next dart along the face on the left. -/
noncomputable def phi [Fintype α] (G : SimpleGraph α) (pos : α → V3) (d : G.Dart) : G.Dart :=
  ⟨(d.snd, nextNb G pos d.snd d.fst), nextNb_adj d.adj.symm⟩

/-- The sector at `v` of radius `ρ` (in the tangent plane) swept counterclockwise from direction `θ`
through the angle `γ`, pushed to the sphere. -/
def sector (v : V3) (ρ θ γ : ℝ) : Set V3 :=
  {z | ∃ r ∈ Ioo (0 : ℝ) ρ, ∃ β ∈ Ioo (0 : ℝ) γ,
    z = nrm (v + r • (Real.cos (θ + β) • frame1 v + Real.sin (θ + β) • (v ⨯₃ frame1 v)))}

theorem isPreconnected_sector (v : V3) (ρ θ γ : ℝ) : IsPreconnected (sector v ρ θ γ) := by
  let F : ℝ × ℝ → V3 := fun p =>
    v + p.1 • (Real.cos (θ + p.2) • frame1 v +
      Real.sin (θ + p.2) • (v ⨯₃ frame1 v))
  have he : sector v ρ θ γ =
      (fun p => nrm (F p)) '' (Ioo (0 : ℝ) ρ ×ˢ Ioo (0 : ℝ) γ) := by
    ext z
    constructor
    · rintro ⟨r, hr, β, hβ, hz⟩
      exact ⟨(r, β), ⟨hr, hβ⟩, hz.symm⟩
    · rintro ⟨⟨r, β⟩, ⟨hr, hβ⟩, hz⟩
      exact ⟨r, hr, β, hβ, hz.symm⟩
  rw [he]
  apply (isPreconnected_Ioo.prod isPreconnected_Ioo).image
  apply Continuous.continuousOn
  by_cases hv : v = 0
  · subst v
    simpa [F, frame1, nrm] using
      (continuous_const : Continuous (fun _ : ℝ × ℝ => (0 : V3)))
  · have hf : v ⬝ᵥ frame1 v = 0 := by
      unfold frame1
      split <;> simp [nrm, dotProduct_smul, dot_self_cross]
    have hn : ∀ p, F p ≠ 0 := by
      intro p hp
      have hd := congrArg (fun w : V3 => v ⬝ᵥ w) hp
      have hz : v ⬝ᵥ v = 0 := by
        simpa [F, dotProduct_add, dotProduct_smul, hf, dot_self_cross] using hd
      exact hv (dotProduct_self_eq_zero.mp hz)
    have hc : Continuous F := by
      dsimp [F]
      fun_prop
    have hd : Continuous (fun p => F p ⬝ᵥ F p) := hc.dotProduct hc
    have hs : ∀ p, Real.sqrt (F p ⬝ᵥ F p) ≠ 0 := by
      intro p
      apply (Real.sqrt_ne_zero (Finset.sum_nonneg fun i _ => mul_self_nonneg (F p i))).2
      exact fun h => hn p (dotProduct_self_eq_zero.mp h)
    exact ((Real.continuous_sqrt.comp hd).inv₀ hs).smul hc

namespace CodexW76254

theorem frame_facts {v : V3} (hv : v ∈ S2) :
    frame1 v ⬝ᵥ frame1 v = 1 ∧ v ⬝ᵥ frame1 v = 0 := by
  have hn : v ⨯₃ ![0, 0, 1] ≠ 0 ∨ v ⨯₃ ![1, 0, 0] ≠ 0 := by
    by_contra hh
    push Not at hh
    have h0 := congrFun hh.1 0
    have h1 := congrFun hh.1 1
    have h2 := congrFun hh.2 1
    simp [cross_apply] at h0 h1 h2
    have hz : v = 0 := by
      ext i
      fin_cases i <;> simp_all
    simpa [S2, hz] using hv
  unfold frame1
  split_ifs with hh
  · exact ⟨nrm_mem_S2 hh, by simp [nrm, dotProduct_smul]⟩
  · exact ⟨nrm_mem_S2 (hn.resolve_left hh), by simp [nrm, dotProduct_smul]⟩

noncomputable def coord (v x : V3) : ℂ :=
  ⟨x ⬝ᵥ frame1 v, x ⬝ᵥ (v ⨯₃ frame1 v)⟩

theorem coord_add (v x y : V3) : coord v (x + y) = coord v x + coord v y := by
  apply Complex.ext <;> simp [coord, add_dotProduct]

theorem coord_smul (v x : V3) (r : ℝ) : coord v (r • x) = (r : ℂ) * coord v x := by
  apply Complex.ext <;> simp [coord, smul_dotProduct]

theorem coord_self {v : V3} (hv : v ∈ S2) : coord v v = 0 := by
  apply Complex.ext <;> simp [coord, (frame_facts hv).2]

theorem coord_dir {v : V3} (hv : v ∈ S2) (θ : ℝ) :
    coord v (Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v)) =
      Complex.exp ((θ : ℂ) * I) := by
  have hf := frame_facts hv
  have hfv : frame1 v ⬝ᵥ v = 0 := by rw [dotProduct_comm]; exact hf.2
  have hvg : (v ⨯₃ frame1 v) ⬝ᵥ frame1 v = 0 := by
    rw [dotProduct_comm]; exact dot_cross_self _ _
  have hg : (v ⨯₃ frame1 v) ⬝ᵥ (v ⨯₃ frame1 v) = 1 := by
    rw [cross_dot_cross, hf.1, hf.2, hfv]
    change (v ⬝ᵥ v) * 1 - 0 * 0 = 1
    rw [show v ⬝ᵥ v = 1 from hv]
    norm_num
  apply Complex.ext <;> simp [coord, add_dotProduct, smul_dotProduct, hf.1, hvg, hg,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

theorem dir_ne {v : V3} (hv : v ∈ S2) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    v + r • (Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v)) ≠ 0 := by
  intro he
  have hc := congrArg (coord v) he
  rw [coord_add, coord_self hv, coord_smul, coord_dir hv, zero_add] at hc
  have hz : coord v 0 = 0 := by apply Complex.ext <;> simp [coord]
  rw [hz] at hc
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)) hc

theorem scale_pos {x : V3} (hx : x ≠ 0) : 0 < (Real.sqrt (x ⬝ᵥ x))⁻¹ := by
  apply inv_pos.mpr
  apply Real.sqrt_pos.mpr
  have hnon : 0 ≤ x ⬝ᵥ x := by
    exact Finset.sum_nonneg (fun i _ => mul_self_nonneg (x i))
  exact lt_of_le_of_ne hnon (Ne.symm (mt dotProduct_self_eq_zero.mp hx))

theorem chord_ne {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    (t : ℝ) : (1 - t) • a + t • b ≠ 0 := by
  intro he
  have hh := congrArg (fun x => (a + b) ⬝ᵥ x) he
  have hba : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
  simp only [dotProduct_add, dotProduct_smul, add_dotProduct, dotProduct_zero] at hh
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  rw [ha', hb', hba] at hh
  simp only [smul_eq_mul] at hh
  apply hab
  apply dotProduct_self_eq_zero.mp
  simp only [add_dotProduct, dotProduct_add, ha', hb', hba]
  nlinarith

theorem sarc_swap {a b z : V3} (hz : z ∈ sarc a b) : z ∈ sarc b a := by
  rcases hz with ⟨hz, t, ht, c, hc, he⟩
  refine ⟨hz, 1-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, c, hc, ?_⟩
  convert he using 1 <;> congr 1
  module

theorem angle_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    {v u x : α} (h : G.Adj v u) (hx : G.Adj v x)
    {β : ℝ} (hb : 0 < β) (hbg : β < gap pos v u (nextNb G pos v u)) :
    exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) ≠
      exp ((ang pos v x : ℂ) * I) := by
  intro he
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hn' := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at hn'
  have hg := toIocMod_mem_Ioc Real.two_pi_pos 0
    (ang pos v u - ang pos v (nextNb G pos v u))
  change 0 < gap pos v u (nextNb G pos v u) ∧
    gap pos v u (nextNb G pos v u) ≤ 0 + 2 * Real.pi at hg
  obtain ⟨m, hm⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp
    (rfl : toIocMod Real.two_pi_pos 0
      (ang pos v u - ang pos v (nextNb G pos v u)) =
      gap pos v u (nextNb G pos v u))).2
  have hq : gap pos v u x = gap pos v u (nextNb G pos v u) - β := by
    apply (toIocMod_eq_iff Real.two_pi_pos).mpr
    refine ⟨⟨by linarith, by linarith⟩, m + n, ?_⟩
    change ang pos v u - ang pos v (nextNb G pos v u) =
      gap pos v u (nextNb G pos v u) + m • (2 * Real.pi) at hm
    simp only [zsmul_eq_mul, Int.cast_add] at hm ⊢
    nlinarith
  have hmin := gap_nextNb_le (pos := pos) h hx
  rw [hq] at hmin
  linarith

theorem ray_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    {v u x : α} (h : G.Adj v u) (hx : G.Adj v x)
    {r β t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hb : 0 < β) (hbg : β < gap pos v u (nextNb G pos v u)) :
    (r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) ≠
      (t : ℂ) * coord (pos v) (pos x) := by
  intro he
  have ha := congrArg Complex.arg he
  rw [Complex.arg_real_mul _ hr, Complex.arg_real_mul _ ht] at ha
  apply angle_exclusion h hx hb hbg
  have hh := Complex.norm_mul_exp_arg_mul_I
    (exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I))
  rw [Complex.norm_exp_ofReal_mul_I, ofReal_one, one_mul, ha] at hh
  exact hh.symm

theorem arc_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v u x : α} (h : G.Adj v u) (hx : G.Adj v x)
    {r β : ℝ} (hr : 0 < r) (hb : 0 < β)
    (hbg : β < gap pos v u (nextNb G pos v u)) :
    nrm (pos v + r • (Real.cos (ang pos v (nextNb G pos v u) + β) • frame1 (pos v) +
      Real.sin (ang pos v (nextNb G pos v u) + β) • (pos v ⨯₃ frame1 (pos v)))) ∉
      sarc (pos v) (pos x) := by
  let θ := ang pos v (nextNb G pos v u) + β
  let y := pos v + r • (Real.cos θ • frame1 (pos v) +
    Real.sin θ • (pos v ⨯₃ frame1 (pos v)))
  have hy : y ≠ 0 := dir_ne (hd.unit v) hr θ
  have hs := scale_pos hy
  rintro ⟨_, t, ht, c, hc, he⟩
  have he' := congrArg (coord (pos v)) he
  change coord (pos v) (nrm y) = _ at he'
  simp only [nrm, coord_smul, coord_add, coord_self (hd.unit v), mul_zero, zero_add] at he'
  have hey : coord (pos v) y = (r : ℂ) * exp ((θ : ℂ) * I) := by
    simp only [y, coord_add, coord_self (hd.unit v), coord_smul, coord_dir (hd.unit v), zero_add]
  rw [hey] at he'
  have heq : (((Real.sqrt (y ⬝ᵥ y))⁻¹ * r : ℝ) : ℂ) * exp ((θ : ℂ) * I) =
      ((c * t : ℝ) : ℂ) * coord (pos v) (pos x) := by
    simpa only [ofReal_mul, mul_assoc] using he'
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with ht0 | ht0
    · have hezero : (((Real.sqrt (y ⬝ᵥ y))⁻¹ * r : ℝ) : ℂ) * exp ((θ : ℂ) * I) = 0 := by
        simpa [← ht0] using heq
      exact False.elim ((mul_ne_zero (ofReal_ne_zero.mpr (mul_pos hs hr).ne')
        (exp_ne_zero _)) hezero)
    · exact ht0
  exact ray_exclusion h hx (mul_pos hs hr) (mul_pos hc ht') hb hbg heq

end CodexW76254

theorem exists_sector [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {v u : α} (h : G.Adj v u) :
    ∃ ρ > 0, sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) ⊆
      S2 \ drawSet G pos := by
  classical
  have hv : ∀ᶠ z in 𝓝 (pos v), ∀ x : α, z = pos x → x = v := by
    rw [Filter.eventually_all]
    intro x
    by_cases hx : x = v
    · exact Filter.Eventually.of_forall (fun _ _ => hx)
    · filter_upwards [eventually_ne_nhds (hd.inj.ne (Ne.symm hx))] with z hz he
      exact (hz he).elim
  have he : ∀ᶠ z in 𝓝 (pos v), ∀ a b : α, G.Adj a b → a ≠ v → b ≠ v →
      z ∉ sarc (pos a) (pos b) := by
    simp only [Filter.eventually_all]
    intro a b hab hav hbv
    have hc : IsClosed (sarc (pos a) (pos b)) :=
      isClosed_sarc (fun t _ => CodexW76254.chord_ne (hd.unit a) (hd.unit b) (hd.anti hab) t)
    apply hc.isOpen_compl.mem_nhds
    intro hm
    rcases hd.vert hab hm with ha | hb
    · exact hav ha.symm
    · exact hbv hb.symm
  have hvv : pos v ⬝ᵥ pos v = 1 := hd.unit v
  have hnv : nrm (pos v) = pos v := by simp [nrm, hvv]
  have hc : ContinuousAt nrm (pos v) := by
    have hs : Continuous (fun x : V3 => Real.sqrt (x ⬝ᵥ x)) := by
      unfold dotProduct
      fun_prop
    exact (hs.continuousAt.inv₀ (by simp [hvv])).smul continuousAt_id
  have hn := hc.eventually (show ∀ᶠ z in 𝓝 (nrm (pos v)),
    (∀ x : α, z = pos x → x = v) ∧
    (∀ a b : α, G.Adj a b → a ≠ v → b ≠ v → z ∉ sarc (pos a) (pos b)) by
      rw [hnv]
      exact hv.and he)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hn
  let K := ‖frame1 (pos v)‖ + ‖pos v ⨯₃ frame1 (pos v)‖ + 1
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨δ / K, div_pos hδ hK, ?_⟩
  rintro z ⟨r, hr, β, hb, rfl⟩
  let θ := ang pos v (nextNb G pos v u) + β
  let d := Real.cos θ • frame1 (pos v) + Real.sin θ • (pos v ⨯₃ frame1 (pos v))
  let y := pos v + r • d
  have hy : y ≠ 0 := CodexW76254.dir_ne (hd.unit v) hr.1 θ
  have hdle : ‖d‖ ≤ ‖frame1 (pos v)‖ + ‖pos v ⨯₃ frame1 (pos v)‖ := by
    calc
      ‖d‖ ≤ ‖Real.cos θ • frame1 (pos v)‖ +
          ‖Real.sin θ • (pos v ⨯₃ frame1 (pos v))‖ := norm_add_le _ _
      _ = |Real.cos θ| * ‖frame1 (pos v)‖ +
          |Real.sin θ| * ‖pos v ⨯₃ frame1 (pos v)‖ := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖frame1 (pos v)‖ + ‖pos v ⨯₃ frame1 (pos v)‖ := by
        nlinarith [Real.abs_cos_le_one θ, Real.abs_sin_le_one θ,
          norm_nonneg (frame1 (pos v)), norm_nonneg (pos v ⨯₃ frame1 (pos v))]
  have hyball : y ∈ Metric.ball (pos v) δ := by
    rw [Metric.mem_ball, dist_eq_norm]
    change ‖pos v + r • d - pos v‖ < δ
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hr.1]
    have hrK := (lt_div_iff₀ hK).mp hr.2
    dsimp [K] at hrK
    nlinarith [mul_le_mul_of_nonneg_left hdle hr.1.le, hr.1]
  have hloc := hball hyball
  have hzv : nrm y ≠ pos v := by
    intro hh
    have hh' := congrArg (CodexW76254.coord (pos v)) hh
    have hyc : CodexW76254.coord (pos v) y = (r : ℂ) * exp ((θ : ℂ) * I) := by
      simp only [y, d, CodexW76254.coord_add, CodexW76254.coord_self (hd.unit v),
        CodexW76254.coord_smul, CodexW76254.coord_dir (hd.unit v), zero_add]
    rw [nrm, CodexW76254.coord_smul, hyc, CodexW76254.coord_self (hd.unit v)] at hh'
    exact (mul_ne_zero (ofReal_ne_zero.mpr (CodexW76254.scale_pos hy).ne')
      (mul_ne_zero (ofReal_ne_zero.mpr hr.1.ne') (exp_ne_zero _))) hh'
  refine ⟨nrm_mem_S2 hy, ?_⟩
  intro hz
  rcases hz with ⟨x, hx⟩ | hz
  · have hxv := hloc.1 x hx.symm
    subst x
    exact hzv hx.symm
  · simp only [mem_iUnion] at hz
    obtain ⟨a, b, hab, hz⟩ := hz
    by_cases ha : a = v
    · subst a
      exact CodexW76254.arc_exclusion hd h hab hr.1 hb.1 hb.2 hz
    by_cases hb' : b = v
    · subst b
      exact CodexW76254.arc_exclusion hd h hab.symm hr.1 hb.1 hb.2
        (CodexW76254.sarc_swap hz)
    exact hloc.2 a b hab ha hb' hz

namespace CodexW34201

lemma frame (b : V3) (hb : b ∈ S2) :
    frame1 b ⬝ᵥ frame1 b = 1 ∧ b ⬝ᵥ frame1 b = 0 := by
  have aux (c : V3) (hc : b ⨯₃ c ≠ 0) :
      nrm (b ⨯₃ c) ⬝ᵥ nrm (b ⨯₃ c) = 1 ∧ b ⬝ᵥ nrm (b ⨯₃ c) = 0 := by
    refine ⟨nrm_mem_S2 hc, ?_⟩
    simp [nrm, dotProduct_smul, dot_self_cross]
  unfold frame1
  split_ifs with h
  · exact aux _ h
  · apply aux
    intro he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    have h2 := congrFun he 2
    have h3 := congrFun (not_not.mp h) 0
    have h4 := congrFun (not_not.mp h) 1
    simp [cross_apply] at h0 h1 h2 h3 h4
    change b ⬝ᵥ b = 1 at hb
    simp [dotProduct, Fin.sum_univ_succ, h1, h2, h3, h4] at hb

lemma expand (b f a : V3) (hb : b ⬝ᵥ b = 1) (hf : f ⬝ᵥ f = 1)
    (hbf : b ⬝ᵥ f = 0) :
    a = (a ⬝ᵥ b) • b + (a ⬝ᵥ f) • f + (a ⬝ᵥ (b ⨯₃ f)) • (b ⨯₃ f) := by
  have hfb : f ⬝ᵥ b = 0 := by rw [dotProduct_comm, hbf]
  have hg : (b ⨯₃ f) ⬝ᵥ (b ⨯₃ f) = 1 := by
    rw [cross_dot_cross, hb, hf, hbf, hfb]; norm_num
  have he := cross_cross_eq_smul_sub_smul' (b ⨯₃ f) a (b ⨯₃ f)
  rw [hg, one_smul, cross_cross_eq_smul_sub_smul' a b f, map_sub, map_smul,
    map_smul, cross_cross_eq_smul_sub_smul, cross_cross_eq_smul_sub_smul,
    hb, hf, hbf, hfb] at he
  simp only [one_smul, zero_smul, sub_zero, zero_sub, smul_neg] at he
  rw [dotProduct_comm b a] at he
  calc
    a = ((a ⬝ᵥ f) • f - -((a ⬝ᵥ b) • b)) +
        (a ⬝ᵥ (b ⨯₃ f)) • (b ⨯₃ f) := (sub_eq_iff_eq_add).mp he.symm
    _ = _ := by module

lemma scale (c : ℝ) (hc : 0 < c) (x : V3) : nrm (c • x) = nrm x := by
  have he : (c • x) ⬝ᵥ (c • x) = c ^ 2 * (x ⬝ᵥ x) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold nrm
  rw [he, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hc,
    _root_.mul_inv_rev, smul_smul]
  congr 1
  field_simp [hc.ne']

end CodexW34201

theorem strip_end_mem_sector [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {u v : α} (h : G.Adj u v) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      nrm (pos u + s • (pos v - pos u) + t • (pos u ⨯₃ pos v)) ∈
        sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) := by
  let b := pos v
  let a := pos u
  let f := frame1 b
  let g := b ⨯₃ f
  let z : ℂ := ⟨a ⬝ᵥ f, a ⬝ᵥ g⟩
  let L := ‖z‖
  let d := a ⬝ᵥ b
  have hb : b ⬝ᵥ b = 1 := hd.unit v
  have ha : a ⬝ᵥ a = 1 := hd.unit u
  obtain ⟨hf, hbf⟩ := CodexW34201.frame b (hd.unit v)
  have hex : a = d • b + z.re • f + z.im • g :=
    CodexW34201.expand b f a hb hf hbf
  have hz : z ≠ 0 := by
    intro he
    have hx : a = d • b := by simpa [he] using hex
    have hd2 : d * d = 1 := by
      rw [hx, smul_dotProduct, dotProduct_smul, hb] at ha
      simpa using ha
    have hd1 : d = 1 ∨ d = -1 := by
      have hh : (d - 1) * (d + 1) = 0 := by nlinarith [hd2]
      rcases mul_eq_zero.mp hh with hh | hh
      · left; linarith
      · right; linarith
    rcases hd1 with he | he
    · have hab : pos u = pos v := by simpa [he] using hx
      exact h.ne (hd.inj hab)
    · apply hd.anti h
      change a + b = 0
      rw [hx, he]
      simp
  have hL : 0 < L := norm_pos_iff.mpr hz
  have hcos : L * Real.cos (ang pos v u) = z.re := Complex.norm_mul_cos_arg z
  have hsin : L * Real.sin (ang pos v u) = z.im := Complex.norm_mul_sin_arg z
  have hexa : a = d • b + L •
      (Real.cos (ang pos v u) • f + Real.sin (ang pos v u) • g) := by
    rw [smul_add, smul_smul, smul_smul, hcos, hsin]
    simpa only [add_assoc] using hex
  have hcross : a ⨯₃ b = L •
      (Real.sin (ang pos v u) • f - Real.cos (ang pos v u) • g) := by
    have he := congrArg (fun x : V3 => x ⨯₃ b) hex
    have hfb : f ⨯₃ b = -g := (cross_anticomm b f).symm
    have hgb : g ⨯₃ b = f := by
      dsimp [g]
      rw [cross_cross_eq_smul_sub_smul, hb, dotProduct_comm f b, hbf]
      simp
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      cross_self, smul_zero, zero_add, hfb, hgb] at he
    rw [he, smul_sub, smul_smul, smul_smul, hcos, hsin]
    module
  let w := nextNb G pos v u
  let γ := gap pos v u w
  let θ := ang pos v w
  have hγ : 0 < γ := left_lt_toIocMod Real.two_pi_pos 0 _
  have hc : ∀ᶠ q : ℝ in 𝓝 0, 0 < Real.cos q :=
    continuousAt_const.eventually_lt Real.continuous_cos.continuousAt (by simp)
  have he : ∀ᶠ q : ℝ in 𝓝 0, Real.sin q < ε * Real.cos q :=
    Real.continuous_sin.continuousAt.eventually_lt
      (continuousAt_const.mul Real.continuous_cos.continuousAt) (by simpa using hε)
  have hqex : ∀ᶠ q : ℝ in 𝓝[>] 0,
      q ∈ Ioo 0 γ ∧ q < Real.pi ∧ 0 < Real.cos q ∧ Real.sin q < ε * Real.cos q := by
    filter_upwards [Ioo_mem_nhdsGT hγ, Ioo_mem_nhdsGT Real.pi_pos,
      hc.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds]
      with q hq hp hc' he'
    exact ⟨hq, hp.2, hc', he'⟩
  obtain ⟨q, hq, hqp, hqc, hqe⟩ := hqex.exists
  have hqs : 0 < Real.sin q := Real.sin_pos_of_pos_of_lt_pi hq.1 hqp
  let k : ℝ → ℝ := fun δ => 1 + δ * Real.cos q * (d - 1)
  have hkcont : ContinuousAt k 0 := by dsimp [k]; fun_prop
  have hk0 : k 0 = 1 := by simp [k]
  have hke : ∀ᶠ δ : ℝ in 𝓝 0, 0 < k δ :=
    continuousAt_const.eventually_lt hkcont (by rw [hk0]; norm_num)
  have hrcont : ContinuousAt (fun δ : ℝ => δ * L / k δ) 0 := by
    apply ContinuousAt.div
    · fun_prop
    · exact hkcont
    · rw [hk0]; norm_num
  have hre : ∀ᶠ δ : ℝ in 𝓝 0, δ * L / k δ < ρ :=
    hrcont.eventually_lt continuousAt_const (by simpa using hρ)
  have hδex : ∀ᶠ δ : ℝ in 𝓝[>] 0,
      δ ∈ Ioo 0 (1 / 2) ∧ 0 < k δ ∧ δ * L / k δ < ρ := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2),
      hke.filter_mono nhdsWithin_le_nhds, hre.filter_mono nhdsWithin_le_nhds]
      with δ hδ hk hr
    exact ⟨hδ, hk, hr⟩
  obtain ⟨δ, hδ, hk, hr⟩ := hδex.exists
  have hdc : 0 < δ * Real.cos q := mul_pos hδ.1 hqc
  have hdc' : δ * Real.cos q < 1 / 2 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hδ.1.le (Real.cos_le_one q)) hδ.2
  refine ⟨1 - δ * Real.cos q, ⟨by linarith, by linarith⟩,
    δ * Real.sin q, ⟨mul_pos hδ.1 hqs, ?_⟩, ?_⟩
  · rw [min_eq_right (by linarith :
        1 - (1 - δ * Real.cos q) ≤ 1 - δ * Real.cos q)]
    nlinarith [mul_lt_mul_of_pos_left hqe hδ.1]
  · have hct : Real.cos (θ + γ) = Real.cos (ang pos v u) := by
      dsimp [θ, γ, gap]
      rw [toIocMod]
      have heq : ang pos v w + (ang pos v u - ang pos v w -
          toIocDiv Real.two_pi_pos 0 (ang pos v u - ang pos v w) • (2 * Real.pi)) =
          ang pos v u - (toIocDiv Real.two_pi_pos 0 (ang pos v u - ang pos v w) : ℝ) * (2 * Real.pi) := by
        simp only [zsmul_eq_mul]
        ring
      rw [heq, Real.cos_sub_int_mul_two_pi]
    have hst : Real.sin (θ + γ) = Real.sin (ang pos v u) := by
      dsimp [θ, γ, gap]
      rw [toIocMod]
      have heq : ang pos v w + (ang pos v u - ang pos v w -
          toIocDiv Real.two_pi_pos 0 (ang pos v u - ang pos v w) • (2 * Real.pi)) =
          ang pos v u - (toIocDiv Real.two_pi_pos 0 (ang pos v u - ang pos v w) : ℝ) * (2 * Real.pi) := by
        simp only [zsmul_eq_mul]
        ring
      rw [heq, Real.sin_sub_int_mul_two_pi]
    have hct' : Real.cos (θ + (γ - q)) =
        Real.cos (ang pos v u) * Real.cos q + Real.sin (ang pos v u) * Real.sin q := by
      rw [show θ + (γ - q) = (θ + γ) - q by ring, Real.cos_sub, hct, hst]
    have hst' : Real.sin (θ + (γ - q)) =
        Real.sin (ang pos v u) * Real.cos q - Real.cos (ang pos v u) * Real.sin q := by
      rw [show θ + (γ - q) = (θ + γ) - q by ring, Real.sin_sub, hct, hst]
    refine ⟨δ * L / k δ, ⟨div_pos (mul_pos hδ.1 hL) hk, hr⟩,
      γ - q, ⟨by linarith [hq.2], by linarith [hq.1]⟩, ?_⟩
    change nrm (a + (1 - δ * Real.cos q) • (b - a) + (δ * Real.sin q) • (a ⨯₃ b)) =
      nrm (b + (δ * L / k δ) •
        (Real.cos (θ + (γ - q)) • f + Real.sin (θ + (γ - q)) • g))
    conv_rhs => rw [← CodexW34201.scale (k δ) hk]
    congr 1
    rw [smul_add, smul_smul, mul_div_cancel₀ _ hk.ne', hct', hst', hcross]
    simp only [hexa]
    dsimp [k]
    module

namespace CodexW12176

theorem frame_ok {v : V3} (hv : v ∈ S2) :
    frame1 v ⬝ᵥ frame1 v = 1 ∧ v ⬝ᵥ frame1 v = 0 := by
  have hvv : v ⬝ᵥ v = 1 := hv
  have hn : v ⨯₃ ![1, 0, 0] ≠ 0 ∨ v ⨯₃ ![0, 0, 1] ≠ 0 := by
    by_contra hh
    push Not at hh
    have h0 := congrFun hh.1 0
    have h1 := congrFun hh.1 1
    have h2 := congrFun hh.1 2
    have h3 := congrFun hh.2 0
    have h4 := congrFun hh.2 1
    simp [cross_apply] at h0 h1 h2 h3 h4
    simp [dotProduct, Fin.sum_univ_succ, h1, h2, h3, h4] at hvv
  unfold frame1
  split_ifs with hc
  · exact ⟨nrm_mem_S2 hc, by simp [nrm, dotProduct_smul, dot_self_cross]⟩
  · exact ⟨nrm_mem_S2 (hn.resolve_right hc),
      by simp [nrm, dotProduct_smul, dot_self_cross]⟩

theorem basis (v e w : V3) (hv : v ⬝ᵥ v = 1) (he : e ⬝ᵥ e = 1)
    (hve : v ⬝ᵥ e = 0) :
    w = (w ⬝ᵥ v) • v + (w ⬝ᵥ e) • e + (w ⬝ᵥ (v ⨯₃ e)) • (v ⨯₃ e) := by
  have hid : ((v ⬝ᵥ v) * (e ⬝ᵥ e) - (v ⬝ᵥ e) ^ 2) • w =
      ((e ⬝ᵥ e) * (w ⬝ᵥ v) - (v ⬝ᵥ e) * (w ⬝ᵥ e)) • v +
      ((v ⬝ᵥ v) * (w ⬝ᵥ e) - (v ⬝ᵥ e) * (w ⬝ᵥ v)) • e +
      (w ⬝ᵥ (v ⨯₃ e)) • (v ⨯₃ e) := by
    ext i
    fin_cases i <;> simp [dotProduct, Fin.sum_univ_succ, cross_apply] <;> ring
  simpa [hv, he, hve] using hid

theorem nrm_scale (v : V3) {c : ℝ} (hc : 0 < c) : nrm (c • v) = nrm v := by
  have hh : (c • v) ⬝ᵥ (c • v) = c ^ 2 * (v ⬝ᵥ v) := by
    simp [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold nrm
  rw [hh, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs, abs_of_pos hc]
  rw [_root_.mul_inv_rev, smul_smul]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem tangent_ne {v w : V3} (hv : v ∈ S2) (hw : w ∈ S2)
    (hne : w ≠ v) (hanti : v + w ≠ 0) :
    (⟨w ⬝ᵥ frame1 v, w ⬝ᵥ (v ⨯₃ frame1 v)⟩ : ℂ) ≠ 0 := by
  intro hz
  have hre : w ⬝ᵥ frame1 v = 0 := congrArg Complex.re hz
  have him : w ⬝ᵥ (v ⨯₃ frame1 v) = 0 := congrArg Complex.im hz
  obtain ⟨he, hve⟩ := CodexW12176.frame_ok hv
  have hb := CodexW12176.basis v (frame1 v) w hv he hve
  simp only [hre, him, zero_smul, add_zero] at hb
  have hw' : w ⬝ᵥ w = 1 := hw
  rw [hb, smul_dotProduct, dotProduct_smul] at hw'
  have hv' : v ⬝ᵥ v = 1 := hv
  simp only [hv', smul_eq_mul, mul_one] at hw'
  have hd : (w ⬝ᵥ v - 1) * (w ⬝ᵥ v + 1) = 0 := by nlinarith [hw']
  rcases mul_eq_zero.mp hd with hd | hd
  · have hd' : w ⬝ᵥ v = 1 := by linarith
    exact hne (by simpa [hd'] using hb)
  · have hd' : w ⬝ᵥ v = -1 := by linarith
    apply hanti
    rw [hb, hd']
    simp

end CodexW12176

theorem strip_start_mem_sector [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {u v : α} (h : G.Adj u v) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      nrm (pos v + s • (pos (nextNb G pos v u) - pos v) + t • (pos v ⨯₃ pos (nextNb G pos v u))) ∈
        sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) := by
  let w := nextNb G pos v u
  let γ := gap pos v u w
  let V := pos v
  let W := pos w
  let e := frame1 V
  let f := V ⨯₃ e
  let z : ℂ := ⟨W ⬝ᵥ e, W ⬝ᵥ f⟩
  let L := ‖z‖
  let θ := arg z
  let d := W ⬝ᵥ V
  have hv : V ⬝ᵥ V = 1 := hd.unit v
  have hw : W ⬝ᵥ W = 1 := hd.unit w
  obtain ⟨he, hve⟩ := CodexW12176.frame_ok (hd.unit v)
  have hγ : 0 < γ := left_lt_toIocMod Real.two_pi_pos 0 _
  have hn : 0 < L := norm_pos_iff.mpr
    (CodexW12176.tangent_ne (hd.unit v) (hd.unit w)
      (hd.inj.ne (nextNb_adj h.symm).ne.symm) (hd.anti (nextNb_adj h.symm)))
  have hcθ : L * Real.cos θ = W ⬝ᵥ e := Complex.norm_mul_cos_arg z
  have hsθ : L * Real.sin θ = W ⬝ᵥ f := Complex.norm_mul_sin_arg z
  have hW : W = d • V + L • (Real.cos θ • e + Real.sin θ • f) := by
    rw [smul_add, smul_smul, smul_smul, hcθ, hsθ]
    simpa only [add_assoc] using CodexW12176.basis V e W hv he hve
  have hcross : V ⨯₃ W = L • (-Real.sin θ • e + Real.cos θ • f) := by
    have hVV : V ⨯₃ f = -e := by
      dsimp [f]
      rw [cross_cross_eq_smul_sub_smul', hve, hv]
      simp
    calc
      V ⨯₃ W = V ⨯₃ (d • V + L • (Real.cos θ • e + Real.sin θ • f)) :=
        congrArg (fun x => V ⨯₃ x) hW
      _ = L • (-Real.sin θ • e + Real.cos θ • f) := by
        simp only [map_add, map_smul, cross_self, smul_zero, zero_add, hVV]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
        change L * (Real.cos θ * f i + Real.sin θ * -e i) =
          L * (-Real.sin θ * e i + Real.cos θ * f i)
        ring
  have hc : ∀ᶠ b : ℝ in 𝓝 0, 0 < Real.cos b :=
    continuousAt_const.eventually_lt Real.continuous_cos.continuousAt (by simp)
  have ht : ∀ᶠ b : ℝ in 𝓝 0, Real.sin b < ε * Real.cos b :=
    Real.continuous_sin.continuousAt.eventually_lt
      (continuousAt_const.mul Real.continuous_cos.continuousAt) (by simpa using hε)
  have hg : ∀ᶠ b : ℝ in 𝓝 0, b < γ :=
    continuousAt_id.eventually_lt continuousAt_const hγ
  have hp : ∀ᶠ b : ℝ in 𝓝 0, b < Real.pi :=
    continuousAt_id.eventually_lt continuousAt_const Real.pi_pos
  have hall : ∀ᶠ b : ℝ in 𝓝[>] 0,
      0 < b ∧ b < γ ∧ b < Real.pi ∧ 0 < Real.cos b ∧ Real.sin b < ε * Real.cos b := by
    filter_upwards [self_mem_nhdsWithin, hg.filter_mono nhdsWithin_le_nhds,
      hp.filter_mono nhdsWithin_le_nhds, hc.filter_mono nhdsWithin_le_nhds,
      ht.filter_mono nhdsWithin_le_nhds] with b hb hbg hbp hbc hbt
    exact ⟨hb, hbg, hbp, hbc, hbt⟩
  obtain ⟨b, hb0, hbg, hbp, hbc, hbt⟩ := hall.exists
  have hbs : 0 < Real.sin b := Real.sin_pos_of_pos_of_lt_pi hb0 hbp
  let q : ℝ → ℝ := fun a => 1 + a * Real.cos b * (d - 1)
  have hq : ContinuousAt q 0 := by dsimp [q]; fun_prop
  have hq0 : q 0 = 1 := by simp [q]
  have hqp : ∀ᶠ a : ℝ in 𝓝 0, 0 < q a :=
    continuousAt_const.eventually_lt hq (by rw [hq0]; norm_num)
  have hqr : ∀ᶠ a : ℝ in 𝓝 0, a * L < ρ * q a :=
    (continuousAt_id.mul continuousAt_const).eventually_lt
      (continuousAt_const.mul hq) (by simpa [hq0] using hρ)
  have ha2 : ∀ᶠ a : ℝ in 𝓝 0, a < 1 / 2 :=
    continuousAt_id.eventually_lt continuousAt_const (by norm_num)
  have haa : ∀ᶠ a : ℝ in 𝓝[>] 0,
      0 < a ∧ a < 1 / 2 ∧ 0 < q a ∧ a * L < ρ * q a := by
    filter_upwards [self_mem_nhdsWithin, ha2.filter_mono nhdsWithin_le_nhds,
      hqp.filter_mono nhdsWithin_le_nhds, hqr.filter_mono nhdsWithin_le_nhds]
      with a ha ha2 hqa hqar
    exact ⟨ha, ha2, hqa, hqar⟩
  obtain ⟨a, ha, ha2, hqa, hqar⟩ := haa.exists
  have hs0 : 0 < a * Real.cos b := mul_pos ha hbc
  have hs2 : a * Real.cos b < 1 / 2 :=
    lt_of_le_of_lt (by nlinarith [Real.cos_le_one b]) ha2
  have hst : a * Real.sin b < ε * (a * Real.cos b) := by
    nlinarith [mul_lt_mul_of_pos_left hbt ha]
  refine ⟨a * Real.cos b, ⟨hs0, by linarith⟩,
    a * Real.sin b, ⟨mul_pos ha hbs, ?_⟩, ?_⟩
  · rw [min_eq_left (by linarith)]
    exact hst
  · change nrm (V + (a * Real.cos b) • (W - V) + (a * Real.sin b) • (V ⨯₃ W)) ∈
      sector V ρ θ γ
    refine ⟨a * L / q a, ⟨div_pos (mul_pos ha hn) hqa,
      (div_lt_iff₀ hqa).mpr hqar⟩, b, ⟨hb0, hbg⟩, ?_⟩
    have hid : V + (a * Real.cos b) • (W - V) + (a * Real.sin b) • (V ⨯₃ W) =
        q a • (V + (a * L / q a) •
          (Real.cos (θ + b) • e + Real.sin (θ + b) • f)) := by
      rw [hcross, hW]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Real.cos_add, Real.sin_add]
      dsimp [q]
      field_simp [show 1 + a * Real.cos b * (d - 1) ≠ 0 from hqa.ne']
      ring
    rw [hid, CodexW12176.nrm_scale _ hqa]

namespace CodexW18681

theorem vec_ne {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    (s t : ℝ) : a + s • (b - a) + t • (a ⨯₃ b) ≠ 0 := by
  intro hz
  have hz' := congrArg (fun x : V3 => (a + b) ⬝ᵥ x) hz
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  have hab' : (a + b) ⬝ᵥ (a + b) ≠ 0 := fun h => hab (dotProduct_self_eq_zero.mp h)
  simp only [dotProduct_add, add_dotProduct, dotProduct_sub, dotProduct_smul,
    dot_self_cross, dot_cross_self, dotProduct_zero, smul_eq_mul, ha', hb',
    dotProduct_comm b a] at hz' hab'
  apply hab'
  nlinarith

theorem nrm_scale (v : V3) {c : ℝ} (hc : 0 < c) : nrm (c • v) = nrm v := by
  have he : (c • v) ⬝ᵥ (c • v) = (c * c) * (v ⬝ᵥ v) := by
    simp only [smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  unfold nrm
  rw [he, Real.sqrt_mul (mul_self_nonneg c), Real.sqrt_mul_self hc.le,
    _root_.mul_inv_rev, smul_smul, mul_assoc, inv_mul_cancel₀ hc.ne', mul_one]

theorem nrm_cont {v : V3} (hv : v ≠ 0) : ContinuousAt nrm v := by
  have hp : 0 < v ⬝ᵥ v := lt_of_le_of_ne
    (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))
    (Ne.symm (fun h => hv (dotProduct_self_eq_zero.mp h)))
  have hc : Continuous (fun x : V3 => x ⬝ᵥ x) := by
    unfold dotProduct
    fun_prop
  exact (hc.continuousAt.sqrt.inv₀ (ne_of_gt (Real.sqrt_pos.2 hp))).smul continuousAt_id

def strip (a b : V3) (ε : ℝ) : Set V3 :=
  {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
    z = nrm (a + s • (b - a) + t • (a ⨯₃ b))}

theorem strip_preconnected {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hab : a + b ≠ 0) {ε : ℝ} (hε : 0 < ε) : IsPreconnected (strip a b ε) := by
  let D : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < 1 ∧ 0 < p.2 ∧
    p.2 < ε * p.1 ∧ p.2 < ε * (1 - p.1)}
  have hD : Convex ℝ D := by
    apply convex_iff_forall_pos.mpr
    intro x hx y hy c d hc hd hcd
    rcases hx with ⟨hx1, hx2, hx3, hx4, hx5⟩
    rcases hy with ⟨hy1, hy2, hy3, hy4, hy5⟩
    change 0 < c * x.1 + d * y.1 ∧ c * x.1 + d * y.1 < 1 ∧
      0 < c * x.2 + d * y.2 ∧
      c * x.2 + d * y.2 < ε * (c * x.1 + d * y.1) ∧
      c * x.2 + d * y.2 < ε * (1 - (c * x.1 + d * y.1))
    have he : ε * c + ε * d = ε := by nlinarith [congrArg (fun r : ℝ => ε * r) hcd]
    refine ⟨by positivity, ?_, by positivity, ?_, ?_⟩
    · nlinarith [mul_pos hc (sub_pos.mpr hx2), mul_pos hd (sub_pos.mpr hy2)]
    · nlinarith [mul_pos hc (sub_pos.mpr hx4), mul_pos hd (sub_pos.mpr hy4)]
    · nlinarith [mul_pos hc (sub_pos.mpr hx5), mul_pos hd (sub_pos.mpr hy5)]
  have heq : strip a b ε =
      (fun p : ℝ × ℝ => nrm (a + p.1 • (b - a) + p.2 • (a ⨯₃ b))) '' D := by
    ext z
    constructor
    · rintro ⟨s, hs, t, ht, rfl⟩
      refine ⟨(s, t), ?_, rfl⟩
      have ht' : t < ε * s ∧ t < ε * (1 - s) := by
        simpa only [mul_min_of_nonneg _ _ hε.le, lt_min_iff] using ht.2
      exact ⟨hs.1, hs.2, ht.1, ht'.1, ht'.2⟩
    · rintro ⟨⟨s, t⟩, hp, rfl⟩
      refine ⟨s, ⟨hp.1, hp.2.1⟩, t, ⟨hp.2.2.1, ?_⟩, rfl⟩
      simpa only [mul_min_of_nonneg _ _ hε.le, lt_min_iff] using hp.2.2.2
  rw [heq]
  apply hD.isPreconnected.image
  intro p hp
  apply ContinuousAt.continuousWithinAt
  exact (nrm_cont (vec_ne ha hb hab p.1 p.2)).comp
    (f := fun q : ℝ × ℝ => a + q.1 • (b - a) + q.2 • (a ⨯₃ b)) (by fun_prop)

theorem strip_subset_face [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {u v : α} (huv : G.Adj u v) {ε : ℝ}
    (hε : 0 < ε) (hs : strip (pos u) (pos v) ε ⊆ S2 \ drawSet G pos) :
    strip (pos u) (pos v) ε ⊆ leftFace G pos u v := by
  obtain ⟨δ, hδ, hm⟩ := exists_leftPt_mem hd huv
  let t : ℝ := min δ ε / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by
    have := min_le_left δ ε
    dsimp [t] at *
    linarith
  have htε : t < ε := by
    have := min_le_right δ ε
    dsimp [t] at *
    linarith
  have hmstrip : leftPt pos u v t ∈ strip (pos u) (pos v) ε := by
    refine ⟨1 / 2, by norm_num, t / 2, ⟨by positivity, ?_⟩, ?_⟩
    · norm_num
      linarith
    · unfold leftPt
      have he : pos u + (1 / 2 : ℝ) • (pos v - pos u) + (t / 2) • (pos u ⨯₃ pos v) =
          (1 / 2 : ℝ) • (pos u + pos v + t • (pos u ⨯₃ pos v)) := by
        ext i
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [he, nrm_scale _ (by norm_num)]
  have hmf := hm t ⟨ht, htδ⟩
  have heq := connectedComponentIn_eq hmf
  change leftFace G pos u v = _ at heq
  rw [heq]
  exact (strip_preconnected (hd.unit u) (hd.unit v) (hd.anti huv) hε).subset_connectedComponentIn hmstrip hs

end CodexW18681

theorem leftFace_phi [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    (d : G.Dart) :
    leftFace G pos (phi G pos d).fst (phi G pos d).snd = leftFace G pos d.fst d.snd := by
  classical
  let u := d.fst
  let v := d.snd
  let w := nextNb G pos v u
  have huv : G.Adj u v := d.adj
  have hvw : G.Adj v w := nextNb_adj huv.symm
  obtain ⟨ε₁, hε₁, hs₁⟩ := exists_left_strip hd huv
  obtain ⟨ε₂, hε₂, hs₂⟩ := exists_left_strip hd hvw
  have hT₁ : CodexW18681.strip (pos u) (pos v) ε₁ ⊆ leftFace G pos u v := by
    apply CodexW18681.strip_subset_face hd huv hε₁
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit u) (hd.unit v) (hd.anti huv) s t), hs₁ s hs t ht⟩
  have hT₂ : CodexW18681.strip (pos v) (pos w) ε₂ ⊆ leftFace G pos v w := by
    apply CodexW18681.strip_subset_face hd hvw hε₂
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit v) (hd.unit w) (hd.anti hvw) s t), hs₂ s hs t ht⟩
  obtain ⟨ρ, hρ, hS⟩ := exists_sector hd huv.symm
  obtain ⟨s₁, hs₁', t₁, ht₁, hx⟩ := strip_end_mem_sector hd huv hε₁ hρ
  obtain ⟨s₂, hs₂', t₂, ht₂, hy⟩ := strip_start_mem_sector hd huv hε₂ hρ
  have hxF : nrm (pos u + s₁ • (pos v - pos u) + t₁ • (pos u ⨯₃ pos v)) ∈ leftFace G pos u v :=
    hT₁ ⟨s₁, hs₁', t₁, ht₁, rfl⟩
  have hyF : nrm (pos v + s₂ • (pos w - pos v) + t₂ • (pos v ⨯₃ pos w)) ∈ leftFace G pos v w :=
    hT₂ ⟨s₂, hs₂', t₂, ht₂, rfl⟩
  have hxy := (isPreconnected_sector (pos v) ρ (ang pos v w) (gap pos v u w)).subset_connectedComponentIn hx hS hy
  change leftFace G pos v w = leftFace G pos u v
  exact (connectedComponentIn_eq hyF).trans
    ((connectedComponentIn_eq hxy).symm.trans (connectedComponentIn_eq hxF).symm)

theorem phi_phi_ne [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    (hc : G.Connected) (h3 : 3 ≤ Fintype.card α) (d : G.Dart) : phi G pos (phi G pos d) ≠ d := by
  classical
  intro he
  have hf := congrArg (fun e : G.Dart => e.fst) he
  have hs := congrArg (fun e : G.Dart => e.snd) he
  change nextNb G pos d.snd d.fst = d.fst at hf
  change nextNb G pos (nextNb G pos d.snd d.fst) d.snd = d.snd at hs
  rw [hf] at hs
  have hu := nextNb_eq_self hd d.adj hs
  have hv := nextNb_eq_self hd d.adj.symm hf
  have hw : ∀ (x y : α), G.Walk x y →
      (x = d.fst ∨ x = d.snd) → (y = d.fst ∨ y = d.snd) := by
    intro x y p
    induction p with
    | nil => exact fun hx => hx
    | @cons x y z hxy p ih =>
      intro hx
      apply ih
      rcases hx with rfl | rfl
      · exact Or.inr (hu y hxy)
      · exact Or.inl (hv y hxy)
  have hsub : (Finset.univ : Finset α) ⊆ {d.fst, d.snd} := by
    intro z hz
    obtain ⟨p⟩ := hc d.fst z
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      hw d.fst z p (Or.inl rfl)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Finset.card_pair d.adj.ne] at hcard
  omega

theorem phi_three_ne [Fintype α] {G : SimpleGraph α} {pos : α → V3} (ht : G.CliqueFree 3)
    (d : G.Dart) : phi G pos (phi G pos (phi G pos d)) ≠ d := by
  classical
  intro h
  have hclose : (phi G pos (phi G pos d)).snd = d.fst :=
    congrArg (fun e : G.Dart => e.fst) h
  have hca : G.Adj (phi G pos d).snd d.fst := by
    rw [← hclose]
    exact (phi G pos (phi G pos d)).adj
  exact ht {d.fst, d.snd, (phi G pos d).snd}
    (SimpleGraph.is3Clique_triple_iff.mpr ⟨d.adj, hca.symm, (phi G pos d).adj⟩)

theorem three_mul_nFaces_le [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) (hc : G.Connected) (h3 : 3 ≤ Fintype.card α) :
    3 * nFaces G pos ≤ 2 * G.edgeFinset.card := by
  classical
  let f : G.Dart → Set V3 := fun d => leftFace G pos d.fst d.snd
  have hne (d : G.Dart) : phi G pos d ≠ d := by
    intro he
    exact d.snd_ne_fst (congrArg (fun e : G.Dart => e.fst) he)
  have hr : (↑(Finset.univ.image f) : Set (Set V3)) = Set.range f := by
    ext R
    simp
  have hcount : 3 * (Finset.univ.image f).card ≤ Fintype.card G.Dart := by
    apply Finset.mul_card_image_le_card
    intro R hR
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hR
    have htwo := phi_phi_ne hd hc h3 d
    have hcard : ({d, phi G pos d, phi G pos (phi G pos d)} : Finset G.Dart).card = 3 := by
      simp [Finset.card_insert_of_notMem, hne, htwo, Ne.symm (hne d),
        Ne.symm htwo, Ne.symm (hne (phi G pos d))]
    rw [← hcard]
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> simp [f, leftFace_phi hd]
  calc
    3 * nFaces G pos = 3 * (Finset.univ.image f).card := by
      change 3 * (Set.range f).ncard = _
      rw [← hr, Set.ncard_coe_finset]
    _ ≤ Fintype.card G.Dart := hcount
    _ = 2 * G.edgeFinset.card := G.dart_card_eq_twice_card_edges

theorem four_mul_nFaces_le [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) (hc : G.Connected) (h3 : 3 ≤ Fintype.card α)
    (ht : G.CliqueFree 3) : 4 * nFaces G pos ≤ 2 * G.edgeFinset.card := by
  classical
  let f : G.Dart → Set V3 := fun d => leftFace G pos d.fst d.snd
  let p : G.Dart → G.Dart := phi G pos
  have hnext (d : G.Dart) : p d ≠ d := by
    intro he
    exact d.snd_ne_fst (congrArg (fun e : G.Dart => e.fst) he)
  have hf (d : G.Dart) : f (p d) = f d := leftFace_phi hd d
  have hfour (d : G.Dart) :
      4 ≤ (Finset.univ.filter fun e : G.Dart => f e = f d).card := by
    have h01 : d ≠ p d := (hnext d).symm
    have h02 : d ≠ p (p d) := (phi_phi_ne hd hc h3 d).symm
    have h03 : d ≠ p (p (p d)) := (phi_three_ne ht d).symm
    have h12 : p d ≠ p (p d) := (hnext (p d)).symm
    have h13 : p d ≠ p (p (p d)) := (phi_phi_ne hd hc h3 (p d)).symm
    have h23 : p (p d) ≠ p (p (p d)) := (hnext (p (p d))).symm
    have hcard : ({d, p d, p (p d), p (p (p d))} : Finset G.Dart).card = 4 := by
      simp [h01, h02, h03, h12, h13, h23]
    rw [← hcard]
    apply Finset.card_le_card
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [hf]
  have hfaces : nFaces G pos = (Finset.univ.image f).card := by
    have hset : Set.range f = (↑(Finset.univ.image f) : Set (Set V3)) := by
      ext x
      simp
    change (Set.range f).ncard = _
    rw [hset, Set.ncard_coe_finset]
  rw [hfaces]
  calc
    4 * (Finset.univ.image f).card = ∑ F ∈ Finset.univ.image f, 4 := by
      simp [Nat.mul_comm]
    _ ≤ ∑ F ∈ Finset.univ.image f,
        (Finset.univ.filter fun e : G.Dart => f e = F).card := by
      apply Finset.sum_le_sum
      intro F hF
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hF
      exact hfour d
    _ = Fintype.card G.Dart := by
      rw [← Finset.card_eq_sum_card_image, Finset.card_univ]
    _ = 2 * G.edgeFinset.card := G.dart_card_eq_twice_card_edges

/-! ## Part 4. Consequences -/

theorem card_edgeFinset_le [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) (hc : G.Connected) (h3 : 3 ≤ Fintype.card α) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card α := by
  have he := euler_lower hd hc (by omega)
  have hf := three_mul_nFaces_le hd hc h3
  omega

theorem card_edgeFinset_le_of_cliqueFree [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {pos : α → V3} (hd : IsSphereDrawing G pos) (hc : G.Connected)
    (h3 : 3 ≤ Fintype.card α) (ht : G.CliqueFree 3) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card α := by
  have he := euler_lower hd hc (show 2 ≤ Fintype.card α by omega)
  have hf := four_mul_nFaces_le hd hc h3 ht
  omega

theorem exists_degree_le_five [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) (hc : G.Connected) (h3 : 3 ≤ Fintype.card α) :
    ∃ v, G.degree v ≤ 5 := by
  classical
  by_contra hn
  have hdg : ∀ v, 6 ≤ G.degree v := by
    intro v
    have hv : ¬ G.degree v ≤ 5 := fun hv => hn ⟨v, hv⟩
    omega
  have hs : 6 * Fintype.card α ≤ ∑ v, G.degree v := by
    calc
      6 * Fintype.card α = ∑ _v : α, (6 : ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ v, G.degree v := Finset.sum_le_sum fun v _ => hdg v
  have he := card_edgeFinset_le hd hc h3
  have hsum := G.sum_degrees_eq_twice_card_edges
  omega

/-- `K₅` has no geodesic drawing on the sphere. -/
theorem not_isSphereDrawing_K5 (pos : Fin 5 → V3) : ¬ IsSphereDrawing (⊤ : SimpleGraph (Fin 5)) pos := by
  intro hd
  have h := card_edgeFinset_le hd SimpleGraph.connected_top (by simp)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  simp only [Fintype.card_fin] at h
  norm_num [Nat.choose_two_right] at h

/-- `K₃,₃` has no geodesic drawing on the sphere. -/
theorem not_isSphereDrawing_K33 (pos : Fin 3 ⊕ Fin 3 → V3) :
    ¬ IsSphereDrawing (completeBipartiteGraph (Fin 3) (Fin 3)) pos := by
  classical
  intro hd
  have hc : (completeBipartiteGraph (Fin 3) (Fin 3)).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
    refine ⟨Sum.inl 0, ?_⟩
    rintro (v | v)
    · have h₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
          (Sum.inl 0) (Sum.inr 0) := by simp
      have h₂ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
          (Sum.inr 0) (Sum.inl v) := by simp
      exact h₁.reachable.trans h₂.reachable
    · have h₁ : (completeBipartiteGraph (Fin 3) (Fin 3)).Adj
          (Sum.inl 0) (Sum.inr v) := by simp
      exact h₁.reachable
  have ht : (completeBipartiteGraph (Fin 3) (Fin 3)).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := SimpleGraph.is3Clique_iff.mp hs
    cases a <;> cases b <;> cases c <;> simp_all
  have he : (completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset.card = 9 := by
    have h := SimpleGraph.encard_edgeSet_completeBipartiteGraph
      (W₁ := Fin 3) (W₂ := Fin 3)
    simpa [Set.encard_eq_coe_toFinset_card, SimpleGraph.edgeFinset] using
      congrArg ENat.toNat h
  have h := card_edgeFinset_le_of_cliqueFree hd hc (by simp) ht
  norm_num [he] at h

namespace CodexW93225

def p : Fin 4 → V3 := ![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]]

noncomputable def q : Fin 4 → V3 :=
  ![nrm ![1, 1, 1], nrm ![1, -1, -1], nrm ![-1, 1, -1], nrm ![-1, -1, 1]]

lemma q_eq (i : Fin 4) : q i = (Real.sqrt 3)⁻¹ • p i := by
  fin_cases i <;> norm_num [q, p, nrm, dotProduct, Fin.sum_univ_succ]

lemma scale_ne : (Real.sqrt (3 : ℝ))⁻¹ ≠ 0 := by positivity

lemma unit (i : Fin 4) : q i ∈ S2 := by
  fin_cases i <;> apply nrm_mem_S2 <;>
    intro h <;> have h0 := congrFun h 0 <;> norm_num at h0

lemma cancel {u v w x : Fin 4} {a b c d : ℝ}
    (h : a • q u + b • q v = c • q w + d • q x) :
    a • p u + b • p v = c • p w + d • p x := by
  apply smul_right_injective V3 scale_ne
  simpa only [q_eq, smul_add, smul_comm a, smul_comm b, smul_comm c,
    smul_comm d] using h

lemma cone {u v : Fin 4} {z : V3} (h : z ∈ sarc (q u) (q v)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 < a + b ∧ z = a • q u + b • q v := by
  obtain ⟨hz, t, ht, c, hc, he⟩ := h
  refine ⟨c * (1 - t), c * t, mul_nonneg hc.le (sub_nonneg.mpr ht.2),
    mul_nonneg hc.le ht.1, ?_, ?_⟩
  · nlinarith
  · simpa only [smul_add, smul_smul] using he

lemma ray {z : V3} {i : Fin 4} {a : ℝ} (hz : z ∈ S2) (ha : 0 ≤ a)
    (he : z = a • q i) : z = q i := by
  have hi := unit i
  change q i ⬝ᵥ q i = 1 at hi
  change z ⬝ᵥ z = 1 at hz
  rw [he, smul_dotProduct, dotProduct_smul, hi] at hz
  simp only [smul_eq_mul, mul_one] at hz
  have heq : a = 1 := by nlinarith
  simpa [heq] using he

set_option maxHeartbeats 0 in
lemma meet {u v w x : Fin 4} {a b c d : ℝ}
    (huv : u ≠ v) (hwx : w ≠ x) (hne : s(u, v) ≠ s(w, x))
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (hab : 0 < a + b)
    (he : a • p u + b • p v = c • p w + d • p x) :
    (b = 0 ∧ (u = w ∨ u = x)) ∨ (a = 0 ∧ (v = w ∨ v = x)) := by
  have h0 := congrFun he 0
  have h1 := congrFun he 1
  have h2 := congrFun he 2
  fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases x <;>
    norm_num at huv <;> norm_num at hwx <;> norm_num [Sym2.eq_iff] at hne <;>
    norm_num [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 <;>
    norm_num [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 <;>
    norm_num [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_two] at h2 <;>
    norm_num <;> linarith

set_option maxHeartbeats 0 in
lemma vertex {u v w : Fin 4} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : q w = a • q u + b • q v) : w = u ∨ w = v := by
  have hh : p w = a • p u + b • p v := by
    have h := cancel (u := w) (v := w) (a := 1) (b := 0) (by simpa using he)
    simpa using h
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  have h2 := congrFun hh 2
  fin_cases u <;> fin_cases v <;> fin_cases w <;>
    norm_num [p, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 h2 ⊢ <;>
    linarith

lemma inj : Function.Injective q := by
  intro u v he
  have hh : p u = p v := by
    apply smul_right_injective V3 scale_ne
    simpa only [q_eq] using he
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  have h2 := congrFun hh 2
  fin_cases u <;> fin_cases v <;>
    norm_num [p] at h0 <;> norm_num [p] at h1 <;> norm_num [p] at h2 <;> rfl

lemma anti (u v : Fin 4) : q u + q v ≠ 0 := by
  intro he
  have hh : p u + p v = 0 := by
    apply smul_right_injective V3 scale_ne
    simpa only [q_eq, smul_add, smul_zero] using he
  have h0 := congrFun hh 0
  have h1 := congrFun hh 1
  have h2 := congrFun hh 2
  fin_cases u <;> fin_cases v <;> simp_all [p, Pi.add_apply]

end CodexW93225

/-- The tetrahedron: `K₄` has a geodesic drawing on the sphere. -/
theorem isSphereDrawing_K4 :
    IsSphereDrawing (⊤ : SimpleGraph (Fin 4))
      ![nrm ![1, 1, 1], nrm ![1, -1, -1], nrm ![-1, 1, -1], nrm ![-1, -1, 1]] := by
  change IsSphereDrawing (⊤ : SimpleGraph (Fin 4)) CodexW93225.q
  refine ⟨CodexW93225.unit, CodexW93225.inj, ?_, ?_, ?_⟩
  · intro u v huv
    exact CodexW93225.anti u v
  · intro u v w huv hw
    obtain ⟨a, b, ha, hb, hab, he⟩ := CodexW93225.cone hw
    exact CodexW93225.vertex ha hb he
  · intro u v w x huv hwx hne z hz hz'
    obtain ⟨a, b, ha, hb, hab, he⟩ := CodexW93225.cone hz
    obtain ⟨c, d, hc, hd, hcd, he'⟩ := CodexW93225.cone hz'
    have hh := CodexW93225.cancel (he.symm.trans he')
    obtain h | h := CodexW93225.meet huv hwx hne ha hb hc hd hab hh
    · refine ⟨u, ?_, Or.inl rfl, h.2⟩
      apply CodexW93225.ray hz.1 ha
      simpa [h.1] using he
    · refine ⟨v, ?_, Or.inr rfl, h.2⟩
      apply CodexW93225.ray hz.1 hb
      simpa [h.1] using he


/-! ## Part 5. Faces inside open hemispheres have three convex corners

A face lying in a closed cap `{x | δ ≤ x ⬝ᵥ c}` (`δ > 0`) of an open hemisphere has at least three convex corners
(`three_convexCorners`): central projection to the plane `{y | y ⬝ᵥ c = 1}` (`gnom c`) sends the closure of the face
to a compact set whose convex hull has at least three extreme points; each one comes from a vertex at which the face
turns by less than `π`. With Euler's bound this gives `3 (E + 2 − V) ≤ #convex corners` (`corner_excess`), the
counting behind "six edges" for a light inside a polyhedron. -/

/-- The corner of the dart `u → v` at `v`, between the arcs to `u` and to the next neighbour clockwise, is
convex: the turn is less than `π`. -/
def IsConvexCorner [Fintype α] (G : SimpleGraph α) (pos : α → V3) (u v : α) : Prop :=
  gap pos v u (nextNb G pos v u) < Real.pi

/-- The central (gnomonic) projection to the plane `{y | y ⬝ᵥ c = 1}`. -/
noncomputable def gnom (c x : V3) : V3 := (x ⬝ᵥ c)⁻¹ • x

/-- If two points `q ± r τ` (with `τ` not a multiple of `q`) project into `K`, the projection of `q` is not an
extreme point of the convex hull of `K`. -/
theorem gnom_not_extreme {c q τ : V3} {r : ℝ} {K : Set V3} (hq : 0 < q ⬝ᵥ c) (hr : 0 < r)
    (hp : 0 < (q + r • τ) ⬝ᵥ c) (hm : 0 < (q - r • τ) ⬝ᵥ c) (hτ : ∀ a : ℝ, τ ≠ a • q)
    (h₁ : gnom c (q + r • τ) ∈ K) (h₂ : gnom c (q - r • τ) ∈ K) :
    gnom c q ∉ extremePoints ℝ (convexHull ℝ K) := by
  let A : ℝ := q ⬝ᵥ c
  let B : ℝ := τ ⬝ᵥ c
  have hA : 0 < A := hq
  have hp' : 0 < A + r * B := by
    simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using hp
  have hm' : 0 < A - r * B := by
    simpa only [sub_dotProduct, smul_dotProduct, smul_eq_mul] using hm
  have hs : gnom c q ∈ openSegment ℝ
      (gnom c (q + r • τ)) (gnom c (q - r • τ)) := by
    refine ⟨(A + r * B) / (2 * A), (A - r * B) / (2 * A),
      div_pos hp' (by positivity), div_pos hm' (by positivity), ?_, ?_⟩
    · field_simp
      <;> ring
    · ext i
      simp only [gnom, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        add_dotProduct, sub_dotProduct, smul_dotProduct]
      change (A + r * B) / (2 * A) * ((A + r * B)⁻¹ * (q i + r * τ i)) +
        (A - r * B) / (2 * A) * ((A - r * B)⁻¹ * (q i - r * τ i)) = A⁻¹ * q i
      field_simp [hA.ne', hp'.ne', hm'.ne']
      <;> ring
  intro he
  have heq := (mem_extremePoints_iff_left.mp he).2 _
    (subset_convexHull ℝ K h₁) _ (subset_convexHull ℝ K h₂) hs
  apply hτ (B / A)
  ext i
  have hi := congrFun heq i
  simp only [gnom, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    add_dotProduct, smul_dotProduct] at hi
  change (A + r * B)⁻¹ * (q i + r * τ i) = A⁻¹ * q i at hi
  have hi' : A * (q i + r * τ i) = (A + r * B) * q i := by
    have hd : (q i + r * τ i) / (A + r * B) = q i / A := by
      simpa only [div_eq_mul_inv, mul_comm] using hi
    simpa only [mul_comm] using (div_eq_div_iff hp'.ne' hA.ne').mp hd
  have hz : r * (A * τ i - B * q i) = 0 := by nlinarith [hi']
  have hz' : A * τ i - B * q i = 0 := (mul_eq_zero.mp hz).resolve_left hr.ne'
  simp only [Pi.smul_apply, smul_eq_mul]
  field_simp [hA.ne']
  nlinarith [hz']

namespace CodexW52732

lemma compact_hull {K : Set V3} (hK : IsCompact K) : IsCompact (convexHull ℝ K) := by
  classical
  let A (n : ℕ) : Set V3 :=
    (fun t : (Fin n → ℝ) × (Fin n → V3) => ∑ i, t.1 i • t.2 i) ''
      (stdSimplex ℝ (Fin n) ×ˢ {v : Fin n → V3 | ∀ i, v i ∈ K})
  have hA (n : ℕ) : IsCompact (A n) := by
    apply ((isCompact_stdSimplex ℝ (Fin n)).prod
      (isCompact_pi_infinite (fun _ : Fin n => hK))).image
    fun_prop
  have heq : convexHull ℝ K = ⋃ n : Fin 5, A n.val := by
    apply Subset.antisymm
    · intro v hv
      obtain ⟨ι, hι, z, w, hz, hi, hw, hsum, he⟩ :=
        eq_pos_convex_span_of_mem_convexHull hv
      letI := hι
      have hcard : Fintype.card ι ≤ 4 := by
        calc
          Fintype.card ι ≤ Module.finrank ℝ (vectorSpan ℝ (range z)) + 1 :=
            hi.card_le_finrank_succ
          _ ≤ Module.finrank ℝ V3 + 1 := Nat.add_le_add_right (Submodule.finrank_le _) 1
          _ = 4 := by simp
      let e := (Fintype.equivFin ι).symm
      apply mem_iUnion.mpr
      refine ⟨⟨Fintype.card ι, by omega⟩, ?_⟩
      refine ⟨⟨w ∘ e, z ∘ e⟩, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact fun i => (hw (e i)).le
      · change ∑ i, w (e i) = 1
        rw [e.sum_comp, hsum]
      · exact fun i => hz (mem_range_self (e i))
      · change ∑ i, w (e i) • z (e i) = v
        rw [e.sum_comp (fun i => w i • z i), he]
    · intro v hv
      obtain ⟨n, t, ht, rfl⟩ := mem_iUnion.mp hv
      exact mem_convexHull_of_exists_fintype t.1 t.2 ht.1.1 ht.1.2 ht.2 rfl
  rw [heq]
  exact isCompact_iUnion (fun n : Fin 5 => hA n.val)

end CodexW52732

/-- A compact set containing three non-collinear points has three different extreme points of its hull. -/
theorem three_extremePoints {K : Set V3} (hK : IsCompact K) {x y z : V3} (hx : x ∈ K) (hy : y ∈ K)
    (hz : z ∈ K) (hxyz : ¬ Collinear ℝ ({x, y, z} : Set V3)) :
    ∃ p₁ ∈ extremePoints ℝ (convexHull ℝ K), ∃ p₂ ∈ extremePoints ℝ (convexHull ℝ K),
      ∃ p₃ ∈ extremePoints ℝ (convexHull ℝ K), p₁ ≠ p₂ ∧ p₁ ≠ p₃ ∧ p₂ ≠ p₃ := by
  classical
  have hc : IsCompact (convexHull ℝ K) := CodexW52732.compact_hull hK
  have hkm := closure_convexHull_extremePoints hc (convex_convexHull ℝ K)
  have hnot : ∀ p q : V3,
      ¬ extremePoints ℝ (convexHull ℝ K) ⊆ ({p, q} : Set V3) := by
    intro p q hpq
    have hsub : convexHull ℝ K ⊆ (affineSpan ℝ ({p, q} : Set V3) : Set V3) := by
      rw [← hkm]
      apply closure_minimal
      · exact convexHull_min (hpq.trans (subset_affineSpan ℝ _))
          (affineSpan ℝ ({p, q} : Set V3)).convex
      · exact (affineSpan ℝ ({p, q} : Set V3)).closed_of_finiteDimensional
    have hline : Collinear ℝ (affineSpan ℝ ({p, q} : Set V3) : Set V3) := by
      unfold Collinear
      rw [← direction_affineSpan, AffineSubspace.affineSpan_coe, direction_affineSpan]
      exact collinear_pair ℝ p q
    apply hxyz
    apply hline.subset
    have hk := (subset_convexHull ℝ K).trans hsub
    intro w hw
    simp only [mem_insert_iff, mem_singleton_iff] at hw
    rcases hw with rfl | rfl | rfl
    · exact hk hx
    · exact hk hy
    · exact hk hz
  obtain ⟨p₁, hp₁⟩ := hc.extremePoints_nonempty ⟨x, subset_convexHull ℝ K hx⟩
  obtain ⟨p₂, hp₂, hn₂⟩ := Set.not_subset.mp (hnot p₁ p₁)
  obtain ⟨p₃, hp₃, hn₃⟩ := Set.not_subset.mp (hnot p₁ p₂)
  refine ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, ?_, ?_, ?_⟩
  · intro h
    apply hn₂
    simp [h]
  · intro h
    apply hn₃
    simp [h]
  · intro h
    apply hn₃
    simp [h]

/-- Faces are open in the sphere. -/
theorem isOpen_face [Finite α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos) (x : V3) :
    ∃ U : Set V3, IsOpen U ∧ U ∩ S2 = connectedComponentIn (S2 \ drawSet G pos) x := by
  let R := connectedComponentIn (S2 \ drawSet G pos) x
  have hfix {y : V3} (hy : y ∈ S2) : nrm y = y := by
    change y ⬝ᵥ y = 1 at hy
    simp [nrm, hy]
  have hnz {y : V3} (hy : y ∈ S2) : y ≠ 0 := by
    intro he
    change y ⬝ᵥ y = 1 at hy
    simp [he] at hy
  refine ⟨interior (nrm ⁻¹' R), isOpen_interior, ?_⟩
  ext y
  constructor
  · rintro ⟨hy, hys⟩
    have hm : y ∈ nrm ⁻¹' R := interior_subset hy
    change nrm y ∈ R at hm
    simpa only [hfix hys] using hm
  · intro hy
    have hys := connectedComponentIn_subset (S2 \ drawSet G pos) x hy
    refine ⟨?_, hys.1⟩
    have hn : {z : V3 | z ≠ 0} ∈ 𝓝 y := isOpen_ne.mem_nhds (hnz hys.1)
    have hc : nrm ⁻¹' (drawSet G pos)ᶜ ∈ 𝓝 y :=
      (CodexW18681.nrm_cont (hnz hys.1)).preimage_mem_nhds
        ((isClosed_drawSet hd).isOpen_compl.mem_nhds (by
          simpa only [mem_compl_iff, hfix hys.1] using hys.2))
    obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hn hc)
    have hcont : ContinuousOn nrm (Metric.ball y ε) := by
      intro z hz
      exact (CodexW18681.nrm_cont (hb hz).1).continuousWithinAt
    have hp : IsPreconnected (nrm '' Metric.ball y ε) :=
      (convex_ball y ε).isPreconnected.image nrm hcont
    have hyb : y ∈ nrm '' Metric.ball y ε :=
      ⟨y, Metric.mem_ball_self hε, hfix hys.1⟩
    have hs : nrm '' Metric.ball y ε ⊆ S2 \ drawSet G pos := by
      rintro z ⟨w, hw, rfl⟩
      exact ⟨nrm_mem_S2 (hb hw).1, (hb hw).2⟩
    have hsub : nrm '' Metric.ball y ε ⊆ R := by
      dsimp [R]
      rw [connectedComponentIn_eq hy]
      exact hp.subset_connectedComponentIn hyb hs
    apply mem_interior_iff_mem_nhds.mpr
    apply Metric.mem_nhds_iff.mpr
    refine ⟨ε, hε, ?_⟩
    intro z hz
    exact hsub ⟨z, hz, rfl⟩

/-- An open subset of the sphere inside an open hemisphere projects onto a set with three non-collinear points. -/
theorem gnom_three_noncollinear {c : V3} {U : Set V3} (hU : IsOpen U) {x : V3} (hx : x ∈ U ∩ S2)
    (hxc : 0 < x ⬝ᵥ c) :
    ∃ y₁ ∈ U ∩ S2, ∃ y₂ ∈ U ∩ S2, ∃ y₃ ∈ U ∩ S2,
      ¬ Collinear ℝ ({gnom c y₁, gnom c y₂, gnom c y₃} : Set V3) := by
  have hxx : x ⬝ᵥ x = 1 := hx.2
  have hx0 : x ≠ 0 := by
    intro he
    simpa [he] using hxx
  have hnx : nrm x = x := by simp [nrm, hxx]
  let e : V3 := frame1 x
  let f : V3 := x ⨯₃ e
  have hee : e ⬝ᵥ e = 1 := (CodexW12176.frame_ok hx.2).1
  have hxe : x ⬝ᵥ e = 0 := (CodexW12176.frame_ok hx.2).2
  have hex : e ⬝ᵥ x = 0 := by rw [dotProduct_comm]; exact hxe
  have hxf : x ⬝ᵥ f = 0 := dot_self_cross x e
  have hef : e ⬝ᵥ f = 0 := dot_cross_self x e
  have hff : f ⬝ᵥ f = 1 := by
    dsimp [f]
    rw [cross_dot_cross, hxx, hee, hxe, hex]
    norm_num
  have hnear (v : V3) :
      ∀ᶠ r : ℝ in 𝓝 0, nrm (x + r • v) ∈ U ∧ 0 < (x + r • v) ⬝ᵥ c := by
    have hc : ContinuousAt (fun r : ℝ => x + r • v) 0 := by fun_prop
    have hn : ContinuousAt (fun r : ℝ => nrm (x + r • v)) 0 := by
      have hn0 : ContinuousAt nrm (x + (0 : ℝ) • v) := by
        simpa using CodexW69834.continuous_nrm hx0
      exact hn0.comp (f := fun r : ℝ => x + r • v) hc
    have hu : ∀ᶠ r : ℝ in 𝓝 0, nrm (x + r • v) ∈ U := by
      apply hn.eventually
      simpa [hnx] using hU.mem_nhds hx.1
    have hd : ContinuousAt (fun r : ℝ => (x + r • v) ⬝ᵥ c) 0 := by fun_prop
    have hp : ∀ᶠ r : ℝ in 𝓝 0, 0 < (x + r • v) ⬝ᵥ c := by
      apply (continuousAt_const.eventually_lt hd)
      simpa using hxc
    exact hu.and hp
  have hboth : ∀ᶠ r : ℝ in 𝓝[>] 0,
      (nrm (x + r • e) ∈ U ∧ 0 < (x + r • e) ⬝ᵥ c) ∧
      (nrm (x + r • f) ∈ U ∧ 0 < (x + r • f) ⬝ᵥ c) :=
    ((hnear e).and (hnear f)).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
  obtain ⟨r, ⟨h₁, h₂⟩, hr⟩ := (hboth.and hpos).exists
  have hv₁ : x + r • e ≠ 0 := by
    intro he
    simpa [he] using h₁.2
  have hv₂ : x + r • f ≠ 0 := by
    intro he
    simpa [he] using h₂.2
  have hgn (v : V3) (hv : v ≠ 0) : gnom c (nrm v) = gnom c v := by
    have hs : Real.sqrt (v ⬝ᵥ v) ≠ 0 := by
      apply (Real.sqrt_ne_zero (Finset.sum_nonneg fun i _ => mul_self_nonneg (v i))).2
      exact fun h => hv (dotProduct_self_eq_zero.mp h)
    simp [gnom, nrm, smul_dotProduct, smul_eq_mul, _root_.mul_inv_rev, smul_smul,
      mul_assoc, hs]
  refine ⟨x, hx, nrm (x + r • e), ⟨h₁.1, nrm_mem_S2 hv₁⟩,
    nrm (x + r • f), ⟨h₂.1, nrm_mem_S2 hv₂⟩, ?_⟩
  rw [hgn _ hv₁, hgn _ hv₂]
  intro hcol
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem
    (show gnom c x ∈ ({gnom c x, gnom c (x + r • e), gnom c (x + r • f)} : Set V3)
      from by simp)).mp hcol
  obtain ⟨a, ha⟩ := hv (gnom c (x + r • e)) (by simp)
  obtain ⟨b, hb⟩ := hv (gnom c (x + r • f)) (by simp)
  change gnom c (x + r • e) = a • v + gnom c x at ha
  change gnom c (x + r • f) = b • v + gnom c x at hb
  have hae := congrArg (fun w : V3 => w ⬝ᵥ e) ha
  have haf := congrArg (fun w : V3 => w ⬝ᵥ f) ha
  have hbf := congrArg (fun w : V3 => w ⬝ᵥ f) hb
  simp only [gnom, smul_dotProduct, add_dotProduct, smul_eq_mul, hxe, hee,
    hxf, hef, hff, mul_zero, mul_one, zero_add, add_zero] at hae haf hbf
  have ha0 : a ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hae
    apply (mul_ne_zero (inv_ne_zero h₁.2.ne') hr.ne')
    simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using hae
  have hvf : v ⬝ᵥ f = 0 := (mul_eq_zero.mp haf.symm).resolve_left ha0
  rw [hvf, mul_zero] at hbf
  apply (mul_ne_zero (inv_ne_zero h₂.2.ne') hr.ne')
  simpa only [add_dotProduct, smul_dotProduct, smul_eq_mul] using hbf

/-- The sector next to the dart `u → v` at `v` lies in the face on the left of that dart. -/
theorem sector_subset_leftFace [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {u v : α} (h : G.Adj u v) {ρ : ℝ} (hρ : 0 < ρ)
    (hs : sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) ⊆
      S2 \ drawSet G pos) :
    sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) ⊆
      leftFace G pos u v := by
  obtain ⟨ε, hε, hstrip⟩ := exists_left_strip hd h
  have hT : CodexW18681.strip (pos u) (pos v) ε ⊆ leftFace G pos u v := by
    apply CodexW18681.strip_subset_face hd h hε
    rintro z ⟨s, hs', t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit u) (hd.unit v) (hd.anti h) s t),
      hstrip s hs' t ht⟩
  obtain ⟨s, hs', t, ht, hx⟩ := strip_end_mem_sector hd h hε hρ
  have hxF : nrm (pos u + s • (pos v - pos u) + t • (pos u ⨯₃ pos v)) ∈
      leftFace G pos u v := hT ⟨s, hs', t, ht, rfl⟩
  have heq := connectedComponentIn_eq hxF
  change leftFace G pos u v = _ at heq
  rw [heq]
  exact (isPreconnected_sector (pos v) ρ (ang pos v (nextNb G pos v u))
    (gap pos v u (nextNb G pos v u))).subset_connectedComponentIn hx hs

namespace CodexW81113

lemma angles [Fintype α] {G : SimpleGraph α} {pos : α → V3} {w : α}
    (hw : ∃ u, G.Adj w u) {θ : ℝ}
    (ht : ∀ u : α, ∀ n : ℤ, θ ≠ ang pos w u + n * (2 * Real.pi)) :
    ∃ u, G.Adj w u ∧ ∃ β ∈ Ioo (0 : ℝ) (gap pos w u (nextNb G pos w u)),
      Real.cos θ = Real.cos (ang pos w (nextNb G pos w u) + β) ∧
      Real.sin θ = Real.sin (ang pos w (nextNb G pos w u) + β) := by
  classical
  let D := fun u => toIocMod Real.two_pi_pos 0 (ang pos w u - θ)
  have hn : (Finset.univ.filter (G.Adj w)).Nonempty := by
    obtain ⟨u, hu⟩ := hw
    exact ⟨u, by simp [hu]⟩
  obtain ⟨u, hu, hmin⟩ := (Finset.univ.filter (G.Adj w)).exists_min_image D hn
  have hu' : G.Adj w u := (Finset.mem_filter.mp hu).2
  let v := nextNb G pos w u
  let g := gap pos w u v
  have hg : 0 < g ∧ g ≤ 2 * Real.pi := by
    simpa [g, gap] using toIocMod_mem_Ioc Real.two_pi_pos 0 (ang pos w u - ang pos w v)
  have hd : 0 < D u ∧ D u ≤ 2 * Real.pi := by
    simpa [D] using toIocMod_mem_Ioc Real.two_pi_pos 0 (ang pos w u - θ)
  obtain ⟨m, hm⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp (rfl :
    toIocMod Real.two_pi_pos 0 (ang pos w u - θ) = D u)).2
  obtain ⟨n, hn⟩ := ((toIocMod_eq_iff Real.two_pi_pos).mp (rfl :
    toIocMod Real.two_pi_pos 0 (ang pos w u - ang pos w v) = g)).2
  change ang pos w u - θ = D u + m • (2 * Real.pi) at hm
  change ang pos w u - ang pos w v = g + n • (2 * Real.pi) at hn
  simp only [zsmul_eq_mul] at hm hn
  have hlt : D u < g := by
    by_contra hh
    have hle : g ≤ D u := le_of_not_gt hh
    have hne : g ≠ D u := by
      intro he
      apply ht v (n - m)
      push_cast
      nlinarith
    have hstrict : g < D u := lt_of_le_of_ne hle hne
    have he : D v = D u - g := by
      apply (toIocMod_eq_iff Real.two_pi_pos).mpr
      refine ⟨⟨by linarith, by linarith⟩, m - n, ?_⟩
      simp only [zsmul_eq_mul, Int.cast_sub]
      nlinarith
    have hm' := hmin v (by simp [v, nextNb_adj hu'])
    rw [he] at hm'
    linarith
  have he : θ = (ang pos w v + (g - D u)) + (n - m : ℤ) * (2 * Real.pi) := by
    push_cast
    nlinarith
  refine ⟨u, hu', g - D u, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [he, Real.cos_add_int_mul_two_pi]
  · rw [he, Real.sin_add_int_mul_two_pi]

lemma chart {v y : V3} (hv : v ∈ S2) (hy : y ∈ S2) (ha : 0 < y ⬝ᵥ v)
    (hne : y ≠ v) :
    ∃ r > 0, r = ‖CodexW76254.coord v y‖ / (y ⬝ᵥ v) ∧ ∃ θ : ℝ,
      y = nrm (v + r • (Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v))) := by
  have hf := CodexW76254.frame_facts hv
  have hanti : v + y ≠ 0 := by
    intro he
    have hh := congrArg (fun z : V3 => z ⬝ᵥ v) he
    simp only [add_dotProduct, zero_dotProduct, show v ⬝ᵥ v = 1 from hv] at hh
    linarith
  have hz : CodexW76254.coord v y ≠ 0 := CodexW12176.tangent_ne hv hy hne hanti
  let z := CodexW76254.coord v y
  have hnorm : 0 < ‖z‖ := norm_pos_iff.mpr hz
  refine ⟨‖z‖ / (y ⬝ᵥ v), div_pos hnorm ha, rfl, z.arg, ?_⟩
  have hre := congrArg Complex.re (Complex.norm_mul_exp_arg_mul_I z)
  have him := congrArg Complex.im (Complex.norm_mul_exp_arg_mul_I z)
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, zero_mul, mul_zero,
    sub_zero, zero_add, add_zero] at hre him
  have hex := CodexW63033.expand hv hf.1 hf.2 y
  have he : (y ⬝ᵥ v) • (v + (‖z‖ / (y ⬝ᵥ v)) •
      (Real.cos z.arg • frame1 v + Real.sin z.arg • (v ⨯₃ frame1 v))) = y := by
    rw [smul_add, smul_smul, mul_div_cancel₀ _ ha.ne', smul_add, smul_smul, smul_smul,
      hre, him]
    simpa only [z, CodexW76254.coord, add_assoc] using hex.symm
  have hny : nrm y = y := by simp [nrm, show y ⬝ᵥ y = 1 from hy]
  exact hny.symm.trans ((congrArg nrm he.symm).trans (CodexW34201.scale _ ha _))

end CodexW81113

/-- A face whose closure contains a vertex `w` contains a whole sector at `w`, so it is the face on the left of a
dart ending at `w`. -/
theorem exists_dart_of_vertex_mem_closure [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {x : V3} {w : α} (hw : ∃ u, G.Adj w u)
    (hcl : pos w ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x)) :
    ∃ u, G.Adj u w ∧ ∃ ρ > 0,
      sector (pos w) ρ (ang pos w (nextNb G pos w u)) (gap pos w u (nextNb G pos w u)) ⊆
        connectedComponentIn (S2 \ drawSet G pos) x ∧
      leftFace G pos u w = connectedComponentIn (S2 \ drawSet G pos) x := by
  classical
  have hrho : ∀ u : α, ∃ ρ : ℝ, 0 < ρ ∧ (G.Adj w u →
      sector (pos w) ρ (ang pos w (nextNb G pos w u)) (gap pos w u (nextNb G pos w u)) ⊆
        S2 \ drawSet G pos) := by
    intro u
    by_cases hu : G.Adj w u
    · obtain ⟨ρ, hρ, hs⟩ := exists_sector hd hu
      exact ⟨ρ, hρ, fun _ => hs⟩
    · exact ⟨1, zero_lt_one, fun h => (hu h).elim⟩
  choose ρ hρ hs using hrho
  let R := connectedComponentIn (S2 \ drawSet G pos) x
  let v := pos w
  let rad : V3 → ℝ := fun y => ‖CodexW76254.coord v y‖ / (y ⬝ᵥ v)
  have hv : v ∈ S2 := hd.unit w
  have hvv : v ⬝ᵥ v = 1 := hv
  have hc : Continuous (fun y : V3 => CodexW76254.coord v y) := by
    simp only [CodexW76254.coord, Complex.mk_eq_add_mul_I]
    fun_prop
  have hdot : Continuous (fun y : V3 => y ⬝ᵥ v) := by fun_prop
  have hrad : ContinuousAt rad v := hc.norm.continuousAt.div hdot.continuousAt (by rw [hvv]; norm_num)
  have hrad0 : rad v = 0 := by simp [rad, CodexW76254.coord_self hv]
  have hnear : ∀ᶠ y in 𝓝 v, 0 < y ⬝ᵥ v ∧ ∀ u : α, rad y < ρ u := by
    apply Filter.Eventually.and
    · exact hdot.continuousAt.eventually (Ioi_mem_nhds (by simpa only [hvv] using zero_lt_one (α := ℝ)))
    · rw [Filter.eventually_all]
      intro u
      exact hrad.eventually (Iio_mem_nhds (by rw [hrad0]; exact hρ u))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨y, hyball, hyR⟩ := mem_closure_iff.mp hcl (Metric.ball v ε)
    Metric.isOpen_ball (Metric.mem_ball_self hε)
  have hloc := hball hyball
  have hyS := connectedComponentIn_subset _ _ hyR
  have hyne : y ≠ v := by
    intro he
    apply hyS.2
    exact Or.inl ⟨w, he.symm⟩
  obtain ⟨r, hr, hre, θ, hye⟩ := CodexW81113.chart hv hyS.1 hloc.1 hyne
  have hrsmall : ∀ u : α, r < ρ u := by
    intro u
    rw [hre]
    exact hloc.2 u
  obtain ⟨U, hU, hUR⟩ := isOpen_face hd x
  let F : ℝ → V3 := fun t => nrm (v + r •
    (Real.cos t • frame1 v + Real.sin t • (v ⨯₃ frame1 v)))
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hraw : Continuous (fun s : ℝ => v + r •
        (Real.cos s • frame1 v + Real.sin s • (v ⨯₃ frame1 v))) := by fun_prop
    exact ContinuousAt.comp (f := fun s : ℝ => v + r •
      (Real.cos s • frame1 v + Real.sin s • (v ⨯₃ frame1 v)))
      (CodexW69834.continuous_nrm (CodexW76254.dir_ne hv hr t)) hraw.continuousAt
  have hFU : IsOpen (F ⁻¹' U) := hU.preimage hF
  have hθ : θ ∈ F ⁻¹' U := by
    have hyU : y ∈ U ∩ S2 := by rw [hUR]; exact hyR
    simpa only [mem_preimage, F, ← hye] using hyU.1
  let A : Set ℝ := range (fun p : α × ℤ => ang pos w p.1 + p.2 * (2 * Real.pi))
  have hA : A.Countable := Set.countable_range _
  obtain ⟨t, htU, htA⟩ := (hA.dense_compl ℝ).inter_open_nonempty _ hFU ⟨θ, hθ⟩
  have ht : ∀ u : α, ∀ n : ℤ, t ≠ ang pos w u + n * (2 * Real.pi) := by
    intro u n he
    exact htA ⟨(u, n), he.symm⟩
  obtain ⟨u, hu, β, hβ, hcos, hsin⟩ := CodexW81113.angles hw ht
  have htsec : F t ∈ sector (pos w) (ρ u) (ang pos w (nextNb G pos w u))
      (gap pos w u (nextNb G pos w u)) := by
    refine ⟨r, ⟨hr, hrsmall u⟩, β, hβ, ?_⟩
    simp only [F, v, hcos, hsin]
  have htR : F t ∈ R := by
    change F t ∈ connectedComponentIn (S2 \ drawSet G pos) x
    rw [← hUR]
    exact ⟨htU, nrm_mem_S2 (CodexW76254.dir_ne hv hr t)⟩
  have hleft := sector_subset_leftFace hd hu.symm (hρ u) (hs u hu)
  have heq : leftFace G pos u w = R :=
    CodexW92893.component_eq (hleft htsec) htR
  exact ⟨u, hu.symm, ρ u, hρ u, fun z hz => heq.subset (hleft hz), heq⟩

namespace CodexW30487

lemma angle_mem {v : V3} (hv : v ∈ S2) {ρ θ γ r β : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) ρ) (hγ : 0 < γ) (hβ : β ∈ Icc (0 : ℝ) γ) :
    nrm (v + r • (Real.cos (θ + β) • frame1 v +
      Real.sin (θ + β) • (v ⨯₃ frame1 v))) ∈ closure (sector v ρ θ γ) := by
  let F : ℝ → V3 := fun t => nrm (v + r • (Real.cos (θ + t) • frame1 v +
    Real.sin (θ + t) • (v ⨯₃ frame1 v)))
  have hc : ContinuousAt F β :=
    (CodexW69834.continuous_nrm (CodexW76254.dir_ne hv hr.1 (θ + β))).comp
      (f := fun t : ℝ => v + r • (Real.cos (θ + t) • frame1 v +
        Real.sin (θ + t) • (v ⨯₃ frame1 v))) (by fun_prop)
  have hb : β ∈ closure (Ioo (0 : ℝ) γ) := by
    rw [closure_Ioo hγ.ne]
    exact hβ
  apply closure_mono (s := F '' Ioo (0 : ℝ) γ) _ (mem_closure_image hc hb)
  rintro z ⟨t, ht, rfl⟩
  exact ⟨r, hr, t, ht, rfl⟩

end CodexW30487

/-- If a sector at `v` turns by at least `π`, its closure contains two points `nrm (pos v ± r τ)`. -/
theorem sector_opposite {v : V3} (hv : v ∈ S2) {ρ θ γ : ℝ} (hρ : 0 < ρ) (hγ : Real.pi ≤ γ) :
    ∃ τ : V3, (∀ a : ℝ, τ ≠ a • v) ∧ ∃ r > 0, (∀ s ∈ Icc (0 : ℝ) 1, 0 < (v + (s * r) • τ) ⬝ᵥ v) ∧
      nrm (v + r • τ) ∈ closure (sector v ρ θ γ) ∧ nrm (v - r • τ) ∈ closure (sector v ρ θ γ) ∧
      ∀ r' ∈ Ioc (0 : ℝ) r, nrm (v + r' • τ) ∈ closure (sector v ρ θ γ) ∧
        nrm (v - r' • τ) ∈ closure (sector v ρ θ γ) := by
  let τ : V3 := Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v)
  have hτ : ∀ a : ℝ, τ ≠ a • v := by
    intro a he
    have hh := congrArg (CodexW76254.coord v) he
    change CodexW76254.coord v
      (Real.cos θ • frame1 v + Real.sin θ • (v ⨯₃ frame1 v)) =
      CodexW76254.coord v (a • v) at hh
    rw [CodexW76254.coord_dir hv, CodexW76254.coord_smul,
      CodexW76254.coord_self hv, mul_zero] at hh
    exact Complex.exp_ne_zero _ hh
  have horth : τ ⬝ᵥ v = 0 := by
    rw [dotProduct_comm]
    dsimp [τ]
    simp [dotProduct_add, dotProduct_smul, (CodexW76254.frame_facts hv).2,
      dot_self_cross]
  have hpos : ∀ t : ℝ, 0 < (v + t • τ) ⬝ᵥ v := by
    intro t
    simp [add_dotProduct, smul_dotProduct, horth, show v ⬝ᵥ v = 1 from hv]
  have hγpos : 0 < γ := lt_of_lt_of_le Real.pi_pos hγ
  have hboth : ∀ r' ∈ Ioo (0 : ℝ) ρ,
      nrm (v + r' • τ) ∈ closure (sector v ρ θ γ) ∧
      nrm (v - r' • τ) ∈ closure (sector v ρ θ γ) := by
    intro r' hr'
    constructor
    · simpa [τ] using
        (CodexW30487.angle_mem hv (θ := θ) hr' hγpos
          (show (0 : ℝ) ∈ Icc (0 : ℝ) γ from ⟨le_rfl, hγpos.le⟩))
    · have hh := CodexW30487.angle_mem hv (θ := θ) hr' hγpos
          (show Real.pi ∈ Icc (0 : ℝ) γ from ⟨Real.pi_pos.le, hγ⟩)
      have he : Real.cos (θ + Real.pi) • frame1 v +
          Real.sin (θ + Real.pi) • (v ⨯₃ frame1 v) = -τ := by
        simp [τ, Real.cos_add_pi, Real.sin_add_pi, add_comm]
      rw [he, smul_neg, ← sub_eq_add_neg] at hh
      exact hh
  refine ⟨τ, hτ, ρ / 2, by positivity, ?_, ?_, ?_, ?_⟩
  · intro s hs
    exact hpos (s * (ρ / 2))
  · exact (hboth (ρ / 2) ⟨by positivity, by linarith⟩).1
  · exact (hboth (ρ / 2) ⟨by positivity, by linarith⟩).2
  · intro r' hr'
    exact hboth r' ⟨hr'.1, by linarith [hr'.2]⟩

namespace CodexW37217

noncomputable def A (a b y : V3) : ℝ :=
  (y ⬝ᵥ a - (a ⬝ᵥ b) * (y ⬝ᵥ b)) / (1 - (a ⬝ᵥ b)^2)

noncomputable def C (a b y : V3) : ℝ :=
  (y ⬝ᵥ (a ⨯₃ b)) / (1 - (a ⬝ᵥ b)^2)

lemma coords {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hn : a ⨯₃ b ≠ 0) :
    (∀ y, y = A a b y • a + A b a y • b + C a b y • (a ⨯₃ b)) ∧
    (∀ r s t : ℝ, A a b (r • a + s • b + t • (a ⨯₃ b)) = r ∧
      A b a (r • a + s • b + t • (a ⨯₃ b)) = s ∧
      C a b (r • a + s • b + t • (a ⨯₃ b)) = t) := by
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  have hn' : (a ⨯₃ b) ⬝ᵥ (a ⨯₃ b) = 1 - (a ⬝ᵥ b)^2 := by
    rw [cross_dot_cross, ha', hb', dotProduct_comm b a]
    ring
  have hD : 1 - (a ⬝ᵥ b)^2 ≠ 0 := by
    rw [← hn']
    exact (ne_of_gt (CodexW69834.self_pos hn))
  have hna : (a ⨯₃ b) ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact dot_self_cross _ _
  have hnb : (a ⨯₃ b) ⬝ᵥ b = 0 := by rw [dotProduct_comm]; exact dot_cross_self _ _
  constructor
  · intro y
    apply sub_eq_zero.mp
    by_contra hz
    apply CodexW69834.basis_dot hn hz
      (by
        rw [dotProduct_comm]
        simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
          ha', hb', hna, hnb, mul_zero, add_zero, mul_one, A, dotProduct_comm b a]
        field_simp
        <;> ring)
      (by
        rw [dotProduct_comm]
        simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
          ha', hb', hna, hnb, mul_zero, add_zero, mul_one, A, dotProduct_comm b a]
        field_simp
        <;> ring)
    rw [dotProduct_comm]
    simp only [sub_dotProduct, add_dotProduct, smul_dotProduct, smul_eq_mul,
      dot_self_cross, dot_cross_self, mul_zero, zero_add, hn', C]
    rw [div_mul_cancel₀ _ hD, sub_self]
  · intro r s t
    simp only [A, C, add_dotProduct, smul_dotProduct, smul_eq_mul, ha', hb', hna,
      hnb, dot_self_cross, dot_cross_self, hn', dotProduct_comm b a]
    constructor
    · field_simp
      <;> ring
    constructor
    · field_simp
      <;> ring
    · field_simp
      <;> ring

lemma unit_nrm {y : V3} (hy : y ∈ S2) : nrm y = y := by
  have h : y ⬝ᵥ y = 1 := hy
  simp [nrm, h]

lemma boundary {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a + b ≠ 0)
    {ε : ℝ} (hε : 0 < ε) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    nrm (a + s • (b-a)) ∈ closure (CodexW18681.strip a b ε) := by
  have hp : 0 < ε * min s (1-s) := mul_pos hε (lt_min hs.1 (sub_pos.mpr hs.2))
  have hc : ContinuousAt (fun t : ℝ => nrm (a+s • (b-a)+t • (a ⨯₃ b))) 0 := by
    apply ContinuousAt.comp (CodexW18681.nrm_cont ?_) (by fun_prop)
    simpa using CodexW69834.chord_ne ha hb hab s
  apply mem_closure_of_tendsto (b := 𝓝[>] (0 : ℝ))
    (by simpa using hc.tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hp).filter_mono nhdsWithin_le_nhds] with t ht ht'
  exact ⟨s, hs, t, ⟨ht, ht'⟩, rfl⟩

lemma cone_eq (a b : V3) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) (t : ℝ) :
    r • a + s • b + t • (a ⨯₃ b) =
      (r+s) • (a + (s/(r+s)) • (b-a) + (t/(r+s)) • (a ⨯₃ b)) := by
  have hh : r+s ≠ 0 := ne_of_gt (add_pos hr hs)
  ext i
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

lemma cone_strip (a b : V3) {r s t ε : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (he : t < ε * min r s) :
    nrm (r • a+s • b+t • (a ⨯₃ b)) ∈ CodexW18681.strip a b ε := by
  have hh : 0 < r+s := add_pos hr hs
  rw [cone_eq a b hr hs t, CodexW18681.nrm_scale _ hh]
  refine ⟨s/(r+s), ⟨div_pos hs hh, (div_lt_one hh).mpr (by linarith)⟩,
    t/(r+s), ⟨div_pos ht hh, ?_⟩, rfl⟩
  have heq : min (s/(r+s)) (1-s/(r+s)) = min r s / (r+s) := by
    rw [show 1-s/(r+s) = r/(r+s) by field_simp; ring]
    rw [min_div_div_right hh.le, min_comm]
  rw [heq, ← mul_div_assoc]
  exact (div_lt_div_iff_of_pos_right hh).mpr he

lemma cone_arc {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0)
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) : nrm (r • a+s • b) ∈ sarc a b := by
  have he := cone_eq a b hr hs 0
  simp only [zero_smul, add_zero, zero_div] at he
  rw [he, CodexW18681.nrm_scale _ (add_pos hr hs)]
  apply CodexW69834.chord_mem ha hb hab
  exact ⟨(div_pos hs (add_pos hr hs)).le,
    ((div_lt_one (add_pos hr hs)).mpr (by linarith)).le⟩

lemma strip_closure [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {u v : α} (huv : G.Adj u v) {ε : ℝ} (hε : 0 < ε)
    (hs : CodexW18681.strip (pos u) (pos v) ε ⊆ S2 \ drawSet G pos)
    {x y : V3} (hy : y ∈ connectedComponentIn (S2 \ drawSet G pos) x)
    (hy' : y ∈ CodexW18681.strip (pos u) (pos v) ε) :
    ∀ r s : ℝ, 0 < r → 0 < s → nrm (r • pos u+s • pos v) ∈
      closure (connectedComponentIn (S2 \ drawSet G pos) x) := by
  have hh : CodexW18681.strip (pos u) (pos v) ε ⊆
      connectedComponentIn (S2 \ drawSet G pos) x := by
    rw [connectedComponentIn_eq hy]
    exact (CodexW18681.strip_preconnected (hd.unit u) (hd.unit v)
      (hd.anti huv) hε).subset_connectedComponentIn hy' hs
  intro r s hr hs'
  have he := cone_eq (pos u) (pos v) hr hs' 0
  simp only [zero_smul, add_zero, zero_div] at he
  rw [he, CodexW18681.nrm_scale _ (add_pos hr hs')]
  apply closure_mono hh
  exact boundary (hd.unit u) (hd.unit v) (hd.anti huv) hε
    ⟨div_pos hs' (add_pos hr hs'), (div_lt_one (add_pos hr hs')).mpr (by linarith)⟩

lemma meet {a b q : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0)
    (hn : a ⨯₃ b ≠ 0) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : q = r • a+s • b) {R : Set V3} (hR : R ⊆ S2 \ sarc a b)
    (hcl : q ∈ closure R) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ y ∈ R, y ∈ CodexW18681.strip a b ε ∨ y ∈ CodexW18681.strip b a δ := by
  obtain ⟨hrep, hval⟩ := coords ha hb hn
  have hq' : q = r • a+s • b+(0 : ℝ) • (a ⨯₃ b) := by simpa using hq
  have hvals := hval r s 0
  rw [← hq'] at hvals
  have hA : Continuous (A a b) := by unfold A; fun_prop
  have hB : Continuous (A b a) := by unfold A; fun_prop
  have hC : Continuous (C a b) := by unfold C; fun_prop
  let U : Set V3 := {y | 0 < A a b y ∧ 0 < A b a y ∧
    |C a b y| < min ε δ * min (A a b y) (A b a y)}
  have hU : IsOpen U := (isOpen_lt continuous_const hA).inter
    ((isOpen_lt continuous_const hB).inter
      (isOpen_lt hC.abs (continuous_const.mul (hA.min hB))))
  have hqU : q ∈ U := by
    change 0 < A a b q ∧ 0 < A b a q ∧
      |C a b q| < min ε δ * min (A a b q) (A b a q)
    rw [hvals.1, hvals.2.1, hvals.2.2, abs_zero]
    exact ⟨hr, hs, mul_pos (lt_min hε hδ) (lt_min hr hs)⟩
  obtain ⟨y, hyU, hyR⟩ := mem_closure_iff_nhds.mp hcl U (hU.mem_nhds hqU)
  obtain ⟨hyA, hyB, hyC⟩ := hyU
  have hyS := (hR hyR).1
  have hyN := (hR hyR).2
  have hyrep := hrep y
  have hcy : C a b y ≠ 0 := by
    intro hz
    have he : y = A a b y • a+A b a y • b := by simpa [hz] using hyrep
    apply hyN
    rw [← unit_nrm hyS, he]
    exact cone_arc ha hb hab hyA hyB
  refine ⟨y, hyR, ?_⟩
  rcases lt_or_gt_of_ne hcy with ht | ht
  · right
    have he : y = A b a y • b+A a b y • a+(-C a b y) • (b ⨯₃ a) := by
      calc
        y = A a b y • a+A b a y • b+C a b y • (a ⨯₃ b) := hyrep
        _ = _ := by rw [← cross_anticomm a b]; module
    rw [← unit_nrm hyS, he]
    apply cone_strip b a hyB hyA (neg_pos.mpr ht)
    have hh : min ε δ * min (A a b y) (A b a y) ≤
        δ * min (A a b y) (A b a y) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min hyA.le hyB.le)
    rw [abs_of_neg ht] at hyC
    simpa [min_comm] using hyC.trans_le hh
  · left
    rw [← unit_nrm hyS, hyrep]
    apply cone_strip a b hyA hyB ht
    have hh : min ε δ * min (A a b y) (A b a y) ≤
        ε * min (A a b y) (A b a y) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min hyA.le hyB.le)
    rw [abs_of_pos ht] at hyC
    exact hyC.trans_le hh

lemma opposite {a b q : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hn : a ⨯₃ b ≠ 0) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hq : q = r • a+s • b) {R : Set V3}
    (hR : ∀ c d : ℝ, 0 < c → 0 < d → nrm (c • a+d • b) ∈ R) :
    ∃ τ : V3, (∀ k : ℝ, τ ≠ k • q) ∧ ∀ ε > 0, ∃ t ∈ Ioo (0 : ℝ) ε,
      nrm (q+t • τ) ∈ R ∧ nrm (q-t • τ) ∈ R := by
  refine ⟨b-a, ?_, ?_⟩
  · intro k he
    have hval := (coords ha hb hn).2
    have hleft : b-a = (-1 : ℝ) • a+(1 : ℝ) • b+(0 : ℝ) • (a ⨯₃ b) := by module
    have hright : k • q = (k*r) • a+(k*s) • b+(0 : ℝ) • (a ⨯₃ b) := by rw [hq]; module
    have h1 := congrArg (A a b) he
    have h2 := congrArg (A b a) he
    rw [hleft, hright, (hval (-1) 1 0).1, (hval (k*r) (k*s) 0).1] at h1
    rw [hleft, hright, (hval (-1) 1 0).2.1, (hval (k*r) (k*s) 0).2.1] at h2
    have hk : 0 < k := (mul_pos_iff_of_pos_right hs).mp (by linarith)
    nlinarith [mul_pos hk hr]
  · intro ε hε
    let t := min ε (min r s) / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htε : t < ε := by have := min_le_left ε (min r s); dsimp [t]; linarith
    have htr : t < r := by
      have := (min_le_right ε (min r s)).trans (min_le_left r s)
      dsimp [t]
      linarith
    have hts : t < s := by
      have := (min_le_right ε (min r s)).trans (min_le_right r s)
      dsimp [t]
      linarith
    refine ⟨t, ⟨ht, htε⟩, ?_, ?_⟩
    · rw [show q+t • (b-a) = (r-t) • a+(s+t) • b by rw [hq]; module]
      exact hR (r-t) (s+t) (by linarith) (by linarith)
    · rw [show q-t • (b-a) = (r+t) • a+(s-t) • b by rw [hq]; module]
      exact hR (r+t) (s-t) (by linarith) (by linarith)

end CodexW37217

/-- A point inside an edge (not a vertex) that lies in the closure of a face has, on both sides along the edge,
points of that closure. -/
theorem edge_point_opposite [Finite α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {x q : V3} (hq : q ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x)) (hq₁ : q ∈ drawSet G pos)
    (hq₂ : q ∉ range pos) :
    ∃ τ : V3, (∀ a : ℝ, τ ≠ a • q) ∧ ∀ ε > 0, ∃ r ∈ Ioo (0 : ℝ) ε,
      nrm (q + r • τ) ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x) ∧
      nrm (q - r • τ) ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x) := by
  classical
  rcases hq₁ with hv | he
  · exact (hq₂ hv).elim
  obtain ⟨u, he⟩ := mem_iUnion.mp he
  obtain ⟨v, he⟩ := mem_iUnion.mp he
  obtain ⟨huv, hqarc⟩ := mem_iUnion.mp he
  have hn : pos u ⨯₃ pos v ≠ 0 := CodexW69834.cross_ne (hd.unit u) (hd.unit v)
    (fun he => huv.ne (hd.inj he)) (hd.anti huv)
  obtain ⟨hqS, p, hp, c, hc, he⟩ := hqarc
  have hp0 : 0 < p := by
    apply lt_of_le_of_ne hp.1
    intro hz
    have hqv : q = pos u := by
      calc
        q = nrm q := (CodexW37217.unit_nrm hqS).symm
        _ = pos u := by
          rw [he, ← hz]
          simp only [sub_zero, one_smul, zero_smul, add_zero]
          rw [CodexW18681.nrm_scale _ hc, CodexW37217.unit_nrm (hd.unit u)]
    exact hq₂ ⟨u, hqv.symm⟩
  have hp1 : p < 1 := by
    apply lt_of_le_of_ne hp.2
    intro hz
    have hqv : q = pos v := by
      calc
        q = nrm q := (CodexW37217.unit_nrm hqS).symm
        _ = pos v := by
          rw [he, hz]
          simp only [sub_self, zero_smul, one_smul, zero_add]
          rw [CodexW18681.nrm_scale _ hc, CodexW37217.unit_nrm (hd.unit v)]
    exact hq₂ ⟨v, hqv.symm⟩
  have hqr : q = (c*(1-p)) • pos u+(c*p) • pos v := by rw [he]; module
  have hr : 0 < c*(1-p) := mul_pos hc (sub_pos.mpr hp1)
  have hs : 0 < c*p := mul_pos hc hp0
  obtain ⟨ε, hε, hstrip⟩ := exists_left_strip hd huv
  obtain ⟨δ, hδ, hstrip'⟩ := exists_left_strip hd huv.symm
  have hsub : CodexW18681.strip (pos u) (pos v) ε ⊆ S2 \ drawSet G pos := by
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit u) (hd.unit v) (hd.anti huv) s t),
      hstrip s hs t ht⟩
  have hsub' : CodexW18681.strip (pos v) (pos u) δ ⊆ S2 \ drawSet G pos := by
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit v) (hd.unit u) (hd.anti huv.symm) s t),
      hstrip' s hs t ht⟩
  have hface : connectedComponentIn (S2 \ drawSet G pos) x ⊆
      S2 \ sarc (pos u) (pos v) := by
    intro y hy
    have hy' := connectedComponentIn_subset (F := S2 \ drawSet G pos) (x := x) hy
    refine ⟨hy'.1, ?_⟩
    intro hya
    exact hy'.2 (Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr
      ⟨v, mem_iUnion.mpr ⟨huv, hya⟩⟩⟩))
  obtain ⟨y, hy, hy'⟩ := CodexW37217.meet (hd.unit u) (hd.unit v) (hd.anti huv)
    hn hr hs hqr hface hq hε hδ
  apply CodexW37217.opposite (hd.unit u) (hd.unit v) hn hr hs hqr
  rcases hy' with hleft | hright
  · exact CodexW37217.strip_closure hd huv hε hsub hy hleft
  · intro r s hr hs
    simpa [add_comm] using CodexW37217.strip_closure hd huv.symm hδ hsub' hy hright s r hs hr


namespace CodexW16071

lemma sphere_closed : IsClosed S2 := by
  exact isClosed_eq (continuous_id.dotProduct continuous_id) continuous_const

lemma sphere_compact : IsCompact S2 := by
  apply (isCompact_Icc : IsCompact (Icc (fun _ : Fin 3 => (-1 : ℝ))
    (fun _ : Fin 3 => (1 : ℝ)))).of_isClosed_subset sphere_closed
  intro x hx
  have hx' : x 0 * x 0 + x 1 * x 1 + x 2 * x 2 = 1 := by
    simpa [S2, dotProduct, Fin.sum_univ_succ, add_assoc] using hx
  constructor <;> intro i <;> fin_cases i <;>
    dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

lemma norm_eq {q : V3} (hq : q ∈ S2) : nrm q = q := by
  simp [nrm, show q ⬝ᵥ q = 1 from hq]

lemma norm_ne {q : V3} (hq : q ∈ S2) : q ≠ 0 := by
  intro he
  simpa [S2, he] using hq

lemma proj_scale (c x : V3) {a : ℝ} (ha : a ≠ 0) :
    gnom c (a • x) = gnom c x := by
  simp [gnom, smul_dotProduct, smul_smul, _root_.mul_inv_rev, mul_assoc, ha]

lemma pair_not_extreme {R : Set V3} {c q τ : V3} {r : ℝ}
    (hcap : ∀ x ∈ R, 0 < x ⬝ᵥ c) (hq : 0 < q ⬝ᵥ c)
    (hr : 0 < r) (hτ : ∀ a : ℝ, τ ≠ a • q)
    (hp : nrm (q + r • τ) ∈ R) (hm : nrm (q - r • τ) ∈ R) :
    gnom c q ∉ extremePoints ℝ (convexHull ℝ (gnom c '' R)) := by
  have aux : ∀ x : V3, nrm x ∈ R →
      0 < x ⬝ᵥ c ∧ gnom c x ∈ gnom c '' R := by
    intro x hx
    have hn : x ≠ 0 := by
      intro he
      have := hcap (nrm x) hx
      simp [he, nrm] at this
    have hs : 0 < (Real.sqrt (x ⬝ᵥ x))⁻¹ :=
      inv_pos.mpr (Real.sqrt_pos.mpr (CodexW27112.dot_pos hn))
    have hd := hcap (nrm x) hx
    rw [nrm, smul_dotProduct] at hd
    refine ⟨(mul_pos_iff_of_pos_left hs).mp hd, ?_⟩
    refine ⟨nrm x, hx, ?_⟩
    exact proj_scale c x (ne_of_gt hs)
  exact gnom_not_extreme hq hr (aux _ hp).1 (aux _ hm).1 hτ
    (aux _ hp).2 (aux _ hm).2

lemma open_pair {U : Set V3} (hU : IsOpen U) {q : V3} (hq : q ∈ U ∩ S2) :
    ∃ τ : V3, (∀ a : ℝ, τ ≠ a • q) ∧ ∃ r : ℝ, 0 < r ∧
      nrm (q + r • τ) ∈ U ∩ S2 ∧ nrm (q - r • τ) ∈ U ∩ S2 := by
  let τ := frame1 q
  obtain ⟨hτunit, hτorth⟩ := CodexW76254.frame_facts hq.2
  have hind : ∀ a : ℝ, τ ≠ a • q := by
    intro a he
    have he' : frame1 q = a • q := he
    have ha : a = 0 := by
      rw [he', dotProduct_smul, show q ⬝ᵥ q = 1 from hq.2] at hτorth
      simpa using hτorth
    simp [he', ha] at hτunit
  have hn := norm_ne hq.2
  have hc₁ : ContinuousAt (fun t : ℝ => nrm (q + t • τ)) 0 := by
    apply (CodexW27112.cont_nrm (v := q + (0 : ℝ) • τ) (by simpa using hn)).comp (f := fun t : ℝ => q + t • τ) (x := 0)
    fun_prop
  have hc₂ : ContinuousAt (fun t : ℝ => nrm (q - t • τ)) 0 := by
    apply (CodexW27112.cont_nrm (v := q - (0 : ℝ) • τ) (by simpa using hn)).comp (f := fun t : ℝ => q - t • τ) (x := 0)
    fun_prop
  have he₁ : ∀ᶠ t in 𝓝 (0 : ℝ), nrm (q + t • τ) ∈ U :=
    hc₁.eventually (hU.mem_nhds (by simpa [norm_eq hq.2] using hq.1))
  have he₂ : ∀ᶠ t in 𝓝 (0 : ℝ), nrm (q - t • τ) ∈ U :=
    hc₂.eventually (hU.mem_nhds (by simpa [norm_eq hq.2] using hq.1))
  have hn₁ : ∀ᶠ t in 𝓝 (0 : ℝ), q + t • τ ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => q + t • τ) 0 := by fun_prop
    exact hc.eventually (isOpen_ne.mem_nhds (by simpa using hn))
  have hn₂ : ∀ᶠ t in 𝓝 (0 : ℝ), q - t • τ ≠ 0 := by
    have hc : ContinuousAt (fun t : ℝ => q - t • τ) 0 := by fun_prop
    exact hc.eventually (isOpen_ne.mem_nhds (by simpa using hn))
  have he := (he₁.and he₂).and (hn₁.and hn₂)
  obtain ⟨ε, hε, heε⟩ := Metric.eventually_nhds_iff.mp he
  let r := ε / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hdist : dist r 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr]
    dsimp [r]
    linarith
  have hh := heε (y := r) hdist
  exact ⟨τ, hind, r, hr, ⟨hh.1.1, nrm_mem_S2 hh.2.1⟩,
    ⟨hh.1.2, nrm_mem_S2 hh.2.2⟩⟩

lemma closure_mem_face [Finite α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {x q : V3}
    (hq : q ∈ closure (connectedComponentIn (S2 \ drawSet G pos) x))
    (hs : q ∈ S2 \ drawSet G pos) :
    q ∈ connectedComponentIn (S2 \ drawSet G pos) x := by
  obtain ⟨U, hU, heU⟩ := isOpen_face hd q
  have hqq : q ∈ connectedComponentIn (S2 \ drawSet G pos) q :=
    mem_connectedComponentIn hs
  have hqU : q ∈ U := (heU ▸ hqq).1
  obtain ⟨z, hzU, hzx⟩ := mem_closure_iff.mp hq U hU hqU
  have hzq : z ∈ connectedComponentIn (S2 \ drawSet G pos) q := by
    rw [← heU]
    exact ⟨hzU, (connectedComponentIn_subset _ _ hzx).1⟩
  rw [CodexW92893.component_eq hzx hzq]
  exact hqq

end CodexW16071

/-- **Three convex corners.** In a geodesic drawing with no isolated vertex, a face next to an edge that lies in a
closed cap of an open hemisphere is on the left of three darts with convex corners at three different vertices. -/
theorem three_convexCorners [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    (hdeg : ∀ w, ∃ u, G.Adj w u) (d : G.Dart) {c : V3} {δ : ℝ} (hδ : 0 < δ)
    (hcap : leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c}) :
    ∃ d₁ d₂ d₃ : G.Dart, d₁.snd ≠ d₂.snd ∧ d₁.snd ≠ d₃.snd ∧ d₂.snd ≠ d₃.snd ∧
      ∀ e ∈ ({d₁, d₂, d₃} : Set G.Dart), leftFace G pos e.fst e.snd = leftFace G pos d.fst d.snd ∧
        IsConvexCorner G pos e.fst e.snd := by
  classical
  let R := leftFace G pos d.fst d.snd
  have hRS : R ⊆ S2 := fun x hx => (connectedComponentIn_subset _ _ hx).1
  have hclS : closure R ⊆ S2 := closure_minimal hRS CodexW16071.sphere_closed
  have hclcap : closure R ⊆ {x | δ ≤ x ⬝ᵥ c} :=
    closure_minimal hcap (isClosed_le continuous_const (continuous_id.dotProduct continuous_const))
  have hpos : ∀ x ∈ closure R, 0 < x ⬝ᵥ c := fun x hx => lt_of_lt_of_le hδ (hclcap hx)
  let K := gnom c '' closure R
  have hcompact : IsCompact K := by
    apply (CodexW16071.sphere_compact.of_isClosed_subset isClosed_closure hclS).image_of_continuousOn
    intro x hx
    exact (((continuous_id.dotProduct continuous_const).continuousAt.inv₀
      (ne_of_gt (hpos x hx))).smul continuousAt_id).continuousWithinAt
  obtain ⟨U, hU, heU⟩ := isOpen_face hd (leftPt pos d.fst d.snd (leftT G pos d.fst d.snd))
  have heR : U ∩ S2 = R := heU
  obtain ⟨x, hx⟩ := CodexW92893.face_nonempty hd d.adj
  obtain ⟨y₁, hy₁, y₂, hy₂, y₃, hy₃, hnon⟩ :=
    gnom_three_noncollinear hU (heR ▸ hx) (hpos x (subset_closure hx))
  have hyK : ∀ y ∈ U ∩ S2, gnom c y ∈ K := by
    intro y hy
    exact ⟨y, subset_closure (heR ▸ hy), rfl⟩
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
    three_extremePoints hcompact (hyK _ hy₁) (hyK _ hy₂) (hyK _ hy₃) hnon
  have corner : ∀ p ∈ extremePoints ℝ (convexHull ℝ K),
      ∃ e : G.Dart, gnom c (pos e.snd) = p ∧ leftFace G pos e.fst e.snd = R ∧
        IsConvexCorner G pos e.fst e.snd := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := extremePoints_convexHull_subset hp
    have hqR : q ∉ R := by
      intro hh
      obtain ⟨τ, hτ, r, hr, hplus, hminus⟩ := CodexW16071.open_pair hU (heR ▸ hh)
      exact CodexW16071.pair_not_extreme hpos (hpos q hq) hr hτ
        (subset_closure (heR ▸ hplus)) (subset_closure (heR ▸ hminus)) hp
    have hdraw : q ∈ drawSet G pos := by
      by_contra hn
      exact hqR (CodexW16071.closure_mem_face hd hq ⟨hclS hq, hn⟩)
    have hvert : q ∈ range pos := by
      by_contra hn
      obtain ⟨τ, hτ, hh⟩ := edge_point_opposite hd hq hdraw hn
      obtain ⟨r, hr, hplus, hminus⟩ := hh 1 zero_lt_one
      exact CodexW16071.pair_not_extreme hpos (hpos q hq) hr.1 hτ hplus hminus hp
    obtain ⟨w, rfl⟩ := hvert
    obtain ⟨u, huw, ρ, hρ, hsec, hface⟩ := exists_dart_of_vertex_mem_closure hd (hdeg w) hq
    refine ⟨⟨(u, w), huw⟩, rfl, hface, ?_⟩
    change gap pos w u (nextNb G pos w u) < Real.pi
    by_contra hn
    obtain ⟨τ, hτ, r, hr, _, hplus, hminus, _⟩ :=
      sector_opposite (hd.unit w) hρ (le_of_not_gt hn)
    exact CodexW16071.pair_not_extreme hpos (hpos (pos w) hq) hr hτ
      (closure_mono hsec hplus) (closure_mono hsec hminus) hp
  obtain ⟨d₁, he₁, hf₁, hc₁⟩ := corner p₁ hp₁
  obtain ⟨d₂, he₂, hf₂, hc₂⟩ := corner p₂ hp₂
  obtain ⟨d₃, he₃, hf₃, hc₃⟩ := corner p₃ hp₃
  refine ⟨d₁, d₂, d₃, ?_, ?_, ?_, ?_⟩
  · intro hh
    apply h12
    rw [← he₁, ← he₂, hh]
  · intro hh
    apply h13
    rw [← he₁, ← he₃, hh]
  · intro hh
    apply h23
    rw [← he₂, ← he₃, hh]
  · intro e he
    simp only [mem_insert_iff, mem_singleton_iff] at he
    rcases he with rfl | rfl | rfl
    · exact ⟨hf₁, hc₁⟩
    · exact ⟨hf₂, hc₂⟩
    · exact ⟨hf₃, hc₃⟩

/-- When every face next to an edge lies in a closed cap of an open hemisphere, there are at least three convex
corners per face. -/
theorem three_mul_nFaces_le_convex [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) (hdeg : ∀ w, ∃ u, G.Adj w u)
    (hcap : ∀ d : G.Dart, ∃ c : V3, ∃ δ > 0, leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c}) :
    3 * nFaces G pos ≤ {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard := by
  classical
  let f : G.Dart → Set V3 := fun d => leftFace G pos d.fst d.snd
  let s : Finset G.Dart := Finset.univ.filter fun d => IsConvexCorner G pos d.fst d.snd
  have hfaces : nFaces G pos = (Finset.univ.image f).card := by
    have hset : Set.range f = (↑(Finset.univ.image f) : Set (Set V3)) := by
      ext x
      simp
    change (Set.range f).ncard = _
    rw [hset, Set.ncard_coe_finset]
  have hcorners : {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard = s.card := by
    have hset : {d : G.Dart | IsConvexCorner G pos d.fst d.snd} = (↑s : Set G.Dart) := by
      ext d
      simp [s]
    rw [hset, Set.ncard_coe_finset]
  rw [hfaces, hcorners]
  apply Finset.mul_card_image_le_card_of_maps_to (f := f)
    (fun d _ => Finset.mem_image.mpr ⟨d, Finset.mem_univ d, rfl⟩)
  intro F hF
  obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hF
  obtain ⟨c, δ, hδ, hδcap⟩ := hcap d
  obtain ⟨d₁, d₂, d₃, h12, h13, h23, hmem⟩ := three_convexCorners hd hdeg d hδ hδcap
  have hd12 : d₁ ≠ d₂ := fun h => h12 (congrArg (fun e : G.Dart => e.snd) h)
  have hd13 : d₁ ≠ d₃ := fun h => h13 (congrArg (fun e : G.Dart => e.snd) h)
  have hd23 : d₂ ≠ d₃ := fun h => h23 (congrArg (fun e : G.Dart => e.snd) h)
  have hcard : ({d₁, d₂, d₃} : Finset G.Dart).card = 3 := by
    simp [hd12, hd13, hd23]
  rw [← hcard]
  apply Finset.card_le_card
  intro e he
  have he' : e ∈ ({d₁, d₂, d₃} : Set G.Dart) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] using he
  obtain ⟨hf, hc⟩ := hmem e he'
  simpa [s, f] using And.intro hc hf

/-- **Corner excess.** A connected geodesic drawing whose faces lie in closed caps of open hemispheres has
`3 (E + 2) ≤ 3 V + #(convex corners)`. -/
theorem corner_excess [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) (hc : G.Connected) (h2 : 2 ≤ Fintype.card α)
    (hcap : ∀ d : G.Dart, ∃ c : V3, ∃ δ > 0, leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c}) :
    3 * (G.edgeFinset.card + 2) ≤
      3 * Fintype.card α + {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard := by
  have hnt : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hdeg : ∀ w, ∃ u, G.Adj w u :=
    @SimpleGraph.Preconnected.exists_adj_of_nontrivial α hnt G hc.preconnected
  have he := euler_lower hd hc h2
  have hf := three_mul_nFaces_le_convex hd hdeg hcap
  omega


/-! ## Part 6. Six pieces

Arcs of a drawing join into pieces: two edges at a vertex that leave it in opposite directions continue each other
(`IsStraightAt`). If every face lies in a closed cap of an open hemisphere and no vertex has degree one (no piece
ends freely), then `6 + Σ_v passes v ≤ E` (`six_pieces`), where `passes v` is `1` when some pair of edges passes
straight through `v`. When at most one pair passes through each vertex, the left side is `6` plus the number of
straight passages, so there are at least six pieces. This is the spherical core of "a light inside a polyhedron
sees six edges" (Tóth–Urrutia–Viglietta); the per-vertex budget is `budget`. -/

/-- The edges from `v` to `a` and to `b` leave `v` in opposite directions. -/
def IsStraightAt (pos : α → V3) (v a b : α) : Prop := gap pos v a b = Real.pi ∧ gap pos v b a = Real.pi

open Classical in
/-- `1` if some pair of edges passes straight through `v`, else `0`. -/
noncomputable def passes (G : SimpleGraph α) (pos : α → V3) (v : α) : ℕ :=
  if ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ IsStraightAt pos v a b then 1 else 0

/-- The number of convex corners at `v`. -/
noncomputable def convAt [Fintype α] (G : SimpleGraph α) (pos : α → V3) (v : α) : ℕ :=
  {u | G.Adj u v ∧ IsConvexCorner G pos u v}.ncard

theorem convAt_le_degree [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3} (v : α) :
    convAt G pos v ≤ G.degree v := by
  classical
  calc
    convAt G pos v ≤ (G.neighborFinset v : Set α).ncard := by
      apply Set.ncard_le_ncard
      · intro u hu
        exact (G.mem_neighborFinset v u).mpr hu.1.symm
      · exact (G.neighborFinset v).finite_toSet
    _ = G.degree v := by
      rw [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree]

/-- The two clockwise turns at a vertex of degree two add up to a full turn. -/
theorem gap_add_gap {pos : α → V3} {v a b : α} (hab : ang pos v a ≠ ang pos v b) :
    gap pos v a b + gap pos v b a = 2 * Real.pi := by
  have ha₁ : -Real.pi < ang pos v a := Complex.neg_pi_lt_arg _
  have ha₂ : ang pos v a ≤ Real.pi := Complex.arg_le_pi _
  have hb₁ : -Real.pi < ang pos v b := Complex.neg_pi_lt_arg _
  have hb₂ : ang pos v b ≤ Real.pi := Complex.arg_le_pi _
  unfold gap
  rcases lt_or_gt_of_ne hab with h | h
  · have h₁ : toIocMod Real.two_pi_pos 0 (ang pos v a - ang pos v b) =
        ang pos v a - ang pos v b + 2 * Real.pi := by
      apply (toIocMod_eq_iff Real.two_pi_pos).2
      refine ⟨⟨by linarith, by linarith⟩, -1, ?_⟩
      simp
    have h₂ : toIocMod Real.two_pi_pos 0 (ang pos v b - ang pos v a) =
        ang pos v b - ang pos v a := by
      apply (toIocMod_eq_self Real.two_pi_pos).2
      exact ⟨by linarith, by linarith⟩
    rw [h₁, h₂]
    ring
  · have h₁ : toIocMod Real.two_pi_pos 0 (ang pos v a - ang pos v b) =
        ang pos v a - ang pos v b := by
      apply (toIocMod_eq_self Real.two_pi_pos).2
      exact ⟨by linarith, by linarith⟩
    have h₂ : toIocMod Real.two_pi_pos 0 (ang pos v b - ang pos v a) =
        ang pos v b - ang pos v a + 2 * Real.pi := by
      apply (toIocMod_eq_iff Real.two_pi_pos).2
      refine ⟨⟨by linarith, by linarith⟩, -1, ?_⟩
      simp
    rw [h₁, h₂]
    ring

/-- At a vertex of degree two without a straight passage, at most one corner is convex. -/
theorem convAt_two [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v : α} (h2 : G.degree v = 2) (hp : passes G pos v = 0) :
    convAt G pos v ≤ 1 := by
  classical
  obtain ⟨a, b, hab, hn⟩ := Finset.card_eq_two.mp
    (show (G.neighborFinset v).card = 2 by
      simpa only [SimpleGraph.card_neighborFinset_eq_degree] using h2)
  have hnb : ∀ u, G.Adj v u ↔ u = a ∨ u = b := by
    intro u
    rw [← G.mem_neighborFinset, hn]
    simp
  have hva : G.Adj v a := (hnb a).2 (Or.inl rfl)
  have hvb : G.Adj v b := (hnb b).2 (Or.inr rfl)
  have hna : nextNb G pos v a = b := by
    rcases (hnb _).1 (nextNb_adj (pos := pos) hva) with he | he
    · exact False.elim (hab (nextNb_eq_self hd hva he b hvb).symm)
    · exact he
  have hnb' : nextNb G pos v b = a := by
    rcases (hnb _).1 (nextNb_adj (pos := pos) hvb) with he | he
    · exact he
    · exact False.elim (hab (nextNb_eq_self hd hvb he a hva))
  have hsum := gap_add_gap (ang_ne hd hva hvb hab)
  have hnot : ¬ (IsConvexCorner G pos a v ∧ IsConvexCorner G pos b v) := by
    rintro ⟨ha, hb⟩
    unfold IsConvexCorner at ha hb
    rw [hna] at ha
    rw [hnb'] at hb
    linarith
  unfold convAt
  rw [Set.ncard_le_one]
  rintro x ⟨hx, hcx⟩ y ⟨hy, hcy⟩
  rcases (hnb x).1 hx.symm with rfl | rfl <;>
    rcases (hnb y).1 hy.symm with rfl | rfl
  · rfl
  · exact False.elim (hnot ⟨hcx, hcy⟩)
  · exact False.elim (hnot ⟨hcy, hcx⟩)
  · rfl

/-- At a vertex of degree two with a straight passage, no corner is convex. -/
theorem convAt_two_straight [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v : α} (h2 : G.degree v = 2) (hp : passes G pos v = 1) :
    convAt G pos v = 0 := by
  classical
  have hex : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ IsStraightAt pos v a b := by
    by_contra hn
    simp only [passes, if_neg hn, Nat.zero_ne_one] at hp
  obtain ⟨a, b, ha, hb, hab, hstraight⟩ := hex
  have hpair : ({a, b} : Finset α) = G.neighborFinset v := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact (G.mem_neighborFinset v _).mpr ha
      · have hw' : w = b := Finset.mem_singleton.mp hw
        subst w
        exact (G.mem_neighborFinset v _).mpr hb
    · change G.degree v ≤ ({a, b} : Finset α).card
      simp [h2, hab]
  have hall : ∀ w, G.Adj v w → w = a ∨ w = b := by
    intro w hw
    have hm := (G.mem_neighborFinset v _).mpr hw
    rw [← hpair] at hm
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
  have hnexta : nextNb G pos v a = b := by
    rcases hall _ (nextNb_adj (pos := pos) ha) with he | he
    · exact False.elim (hab ((nextNb_eq_self hd ha he b hb).symm))
    · exact he
  have hnextb : nextNb G pos v b = a := by
    rcases hall _ (nextNb_adj (pos := pos) hb) with he | he
    · exact he
    · exact False.elim (hab (nextNb_eq_self hd hb he a ha))
  have hempty : {u | G.Adj u v ∧ IsConvexCorner G pos u v} = (∅ : Set α) := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    rcases hu with ⟨hu, hc⟩
    rcases hall u hu.symm with rfl | rfl
    · have hg := hstraight.1
      simp only [IsConvexCorner, hnexta, hg, lt_self_iff_false] at hc
    · have hg := hstraight.2
      simp only [IsConvexCorner, hnextb, hg, lt_self_iff_false] at hc
  unfold convAt
  rw [hempty]
  exact Set.ncard_empty _

namespace CodexW63392

lemma gap_cases {pos : α → V3} (v a b : α) :
    gap pos v a b = ang pos v a - ang pos v b ∨
      gap pos v a b = ang pos v a - ang pos v b + 2 * Real.pi := by
  have ha₁ : -Real.pi < ang pos v a := Complex.neg_pi_lt_arg _
  have ha₂ : ang pos v a ≤ Real.pi := Complex.arg_le_pi _
  have hb₁ : -Real.pi < ang pos v b := Complex.neg_pi_lt_arg _
  have hb₂ : ang pos v b ≤ Real.pi := Complex.arg_le_pi _
  by_cases h : 0 < ang pos v a - ang pos v b
  · left
    exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨h, by linarith⟩
  · right
    unfold gap
    rw [← toIocMod_add_right Real.two_pi_pos 0 (ang pos v a - ang pos v b)]
    exact (toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩

lemma opposed {pos : α → V3} {v a b c : α}
    (hab : gap pos v a b = Real.pi)
    (hac : gap pos v a c < Real.pi) (hbc : gap pos v b c < Real.pi) : False := by
  have ha : 0 < gap pos v a c :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have hb : 0 < gap pos v b c :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  rcases CodexW63392.gap_cases (pos := pos) v a b with h₁ | h₁ <;>
    rcases CodexW63392.gap_cases (pos := pos) v a c with h₂ | h₂ <;>
    rcases CodexW63392.gap_cases (pos := pos) v b c with h₃ | h₃ <;> linarith

end CodexW63392

/-- At a vertex of degree three with a straight passage, at most two corners are convex (the corner on the
empty side of the passage is a straight angle). -/
theorem convAt_three_straight [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v : α} (h3 : G.degree v = 3) (hp : passes G pos v = 1) :
    convAt G pos v ≤ 2 := by
  classical
  have hex : ∃ a b, G.Adj v a ∧ G.Adj v b ∧ a ≠ b ∧ IsStraightAt pos v a b := by
    by_contra hn
    rw [passes, if_neg hn] at hp
    omega
  obtain ⟨a, b, hva, hvb, hab, hs⟩ := hex
  have hnot : ∃ u, G.Adj v u ∧ ¬ IsConvexCorner G pos u v := by
    by_contra! hall
    have ha : gap pos v a (nextNb G pos v a) < Real.pi := hall a hva
    have hb : gap pos v b (nextNb G pos v b) < Real.pi := hall b hvb
    let c := nextNb G pos v a
    let d := nextNb G pos v b
    have hc : G.Adj v c := nextNb_adj hva
    have hd' : G.Adj v d := nextNb_adj hvb
    have hca : c ≠ a := by
      intro he
      change gap pos v a c < Real.pi at ha
      rw [he] at ha
      simp only [gap, sub_self, toIocMod_apply_left, zero_add] at ha
      linarith [Real.pi_pos]
    have hcb : c ≠ b := by
      intro he
      change gap pos v a c < Real.pi at ha
      rw [he, hs.1] at ha
      exact lt_irrefl _ ha
    have hda : d ≠ a := by
      intro he
      change gap pos v b d < Real.pi at hb
      rw [he, hs.2] at hb
      exact lt_irrefl _ hb
    have hdb : d ≠ b := by
      intro he
      change gap pos v b d < Real.pi at hb
      rw [he] at hb
      simp only [gap, sub_self, toIocMod_apply_left, zero_add] at hb
      linarith [Real.pi_pos]
    have hcd : c = d := by
      by_contra hne
      have hsub : ({a, b, c, d} : Finset α) ⊆ G.neighborFinset v := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · simpa only [SimpleGraph.mem_neighborFinset] using hva
        · simpa only [SimpleGraph.mem_neighborFinset] using hvb
        · simpa only [SimpleGraph.mem_neighborFinset] using hc
        · simpa only [SimpleGraph.mem_neighborFinset] using hd'
      have hcard := Finset.card_le_card hsub
      have hfour : ({a, b, c, d} : Finset α).card = 4 := by
        simp [hab, Ne.symm hca, Ne.symm hda, Ne.symm hcb, Ne.symm hdb, hne]
      rw [hfour, G.card_neighborFinset_eq_degree, h3] at hcard
      omega
    apply CodexW63392.opposed hs.1 ha
    change gap pos v b d < Real.pi at hb
    rwa [← hcd] at hb
  obtain ⟨u, hu, hnu⟩ := hnot
  have hsub : {w | G.Adj w v ∧ IsConvexCorner G pos w v} ⊂ G.neighborSet v := by
    refine ⟨?_, ?_⟩
    · intro w hw
      exact hw.1.symm
    · intro hh
      exact hnu (hh hu).2
  have hlt := Set.ncard_lt_ncard hsub
  have hn : (G.neighborSet v).ncard = G.degree v := by
    rw [Set.ncard_eq_toFinset_card']
    exact G.card_neighborFinset_eq_degree v
  rw [hn, h3] at hlt
  change convAt G pos v < 3 at hlt
  omega

/-- The per-vertex budget. -/
theorem budget [Fintype α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) {v : α} (h0 : G.degree v ≠ 0) (h1 : G.degree v ≠ 1) :
    2 * convAt G pos v + 6 + 2 * passes G pos v ≤ 4 * G.degree v := by
  classical
  have hp : passes G pos v = 0 ∨ passes G pos v = 1 := by
    unfold passes
    split <;> simp
  have hc : convAt G pos v ≤ G.degree v := convAt_le_degree v
  by_cases h2 : G.degree v = 2
  · rcases hp with hp | hp
    · have ht := convAt_two hd h2 hp
      omega
    · have ht := convAt_two_straight hd h2 hp
      omega
  · by_cases h3 : G.degree v = 3
    · rcases hp with hp | hp
      · omega
      · have ht := convAt_three_straight hd h3 hp
        omega
    · omega

theorem sum_convAt [Fintype α] {G : SimpleGraph α} {pos : α → V3} :
    ∑ v, convAt G pos v = {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard := by
  classical
  let e : (Σ v, {u // G.Adj u v ∧ IsConvexCorner G pos u v}) ≃
      {d : G.Dart // IsConvexCorner G pos d.fst d.snd} :=
    { toFun := fun x => ⟨⟨(x.2.1, x.1), x.2.2.1⟩, x.2.2.2⟩
      invFun := fun d => ⟨d.1.snd, d.1.fst, d.1.adj, d.2⟩
      left_inv := by
        rintro ⟨v, u, hu⟩
        rfl
      right_inv := by
        rintro ⟨⟨⟨u, v⟩, huv⟩, hd⟩
        rfl }
  calc
    ∑ v, convAt G pos v =
        ∑ v, Fintype.card {u // G.Adj u v ∧ IsConvexCorner G pos u v} := by
      apply Finset.sum_congr rfl
      intro v hv
      exact (Set.fintypeCard_eq_ncard {u | G.Adj u v ∧ IsConvexCorner G pos u v}).symm
    _ = Fintype.card (Σ v, {u // G.Adj u v ∧ IsConvexCorner G pos u v}) :=
      Fintype.card_sigma.symm
    _ = Fintype.card {d : G.Dart // IsConvexCorner G pos d.fst d.snd} :=
      Fintype.card_congr e
    _ = _ := Set.fintypeCard_eq_ncard _

/-- **Six pieces.** -/
theorem six_pieces [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → V3}
    (hd : IsSphereDrawing G pos) (hc : G.Connected) (h2 : 2 ≤ Fintype.card α)
    (hcap : ∀ d : G.Dart, ∃ c : V3, ∃ δ > 0, leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c})
    (hdeg : ∀ v, G.degree v ≠ 1) :
    6 + ∑ v, passes G pos v ≤ G.edgeFinset.card := by
  classical
  have h0 : ∀ v, G.degree v ≠ 0 := by
    intro v
    obtain ⟨w, hw⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card α) v
    exact Nat.ne_of_gt ((hc v w).degree_pos_left hw.symm)
  have hb : ∑ v, (2 * convAt G pos v + 6 + 2 * passes G pos v) ≤
      ∑ v, 4 * G.degree v :=
    Finset.sum_le_sum fun v _ => budget hd (h0 v) (hdeg v)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at hb
  have he := corner_excess hd hc h2 hcap
  rw [← sum_convAt] at he
  have hs := G.sum_degrees_eq_twice_card_edges
  omega


/-! ## Part 7. Drawings that need not be connected

The same bounds without connectivity: a spanning forest replaces the spanning tree. For a drawing with at least one
edge, `E + 2 ≤ V + F` (`euler_lower_general`); with faces in caps and no vertex of degree `0` or `1`, at least six pieces
(`six_pieces_general`). The visibility map of a light inside a polyhedron need not be connected (a mushroom-shaped
protrusion shows an island), so the application uses these forms. -/

theorem nFaces_le_of_le_reach [Fintype α] [DecidableEq α] {G H : SimpleGraph α} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {pos : α → V3} (h : IsSphereDrawing G pos) (hHG : H ≤ G)
    (hreach : H.Reachable = G.Reachable) :
    nFaces H pos + (G.edgeFinset.card - H.edgeFinset.card) ≤ nFaces G pos := by
  classical
  suffices aux : ∀ n (K : SimpleGraph α) [DecidableRel K.Adj],
      K ≤ G → K.Reachable = G.Reachable → G.edgeFinset.card - K.edgeFinset.card = n →
      nFaces K pos + n ≤ nFaces G pos by
    exact aux _ H hHG hreach rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro K inst hKG hK hn
    by_cases he : K = G
    · subst K
      have hn0 : n = 0 := by
        simpa only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card', Nat.sub_self]
          using hn.symm
      simp only [hn0, Nat.add_zero, le_refl]
    · have hex : ∃ u v, G.Adj u v ∧ ¬ K.Adj u v := by
        by_contra! hh
        apply he
        apply le_antisymm hKG
        intro u v huv
        exact hh u v huv
      obtain ⟨u, v, huv, hnot⟩ := hex
      let L := K ⊔ SimpleGraph.edge u v
      have hKL : K ≤ L := le_sup_left
      have hLG : L ≤ G := sup_le hKG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
      have hL : L.Reachable = G.Reachable := by
        funext a b
        apply propext
        constructor
        · intro hab
          exact hab.mono hLG
        · intro hab
          have habK : K.Reachable a b := by
            rw [hK]
            exact hab
          exact habK.mono hKL
      have hc : L.edgeFinset.card = K.edgeFinset.card + 1 :=
        K.card_edgeFinset_sup_edge hnot huv.ne
      have hcard : L.edgeFinset.card ≤ G.edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono hLG)
      have hlt : G.edgeFinset.card - L.edgeFinset.card < n := by omega
      have hi := ih (G.edgeFinset.card - L.edgeFinset.card) hlt L hLG hL (by
        simp only [SimpleGraph.edgeFinset, ← Set.ncard_eq_toFinset_card'])
      have hr : K.Reachable u v := by
        rw [hK]
        exact huv.reachable
      have hf := nFaces_add_edge h hKG huv hnot hr
      change nFaces K pos + 1 ≤ nFaces L pos at hf
      omega

theorem card_edgeFinset_add_one_le_of_isAcyclic [Fintype α] [DecidableEq α] [Nonempty α]
    {T : SimpleGraph α} [DecidableRel T.Adj] (hT : T.IsAcyclic) :
    T.edgeFinset.card + 1 ≤ Fintype.card α := by
  classical
  obtain ⟨F, hTF, _, hF⟩ :=
    SimpleGraph.Connected.exists_isTree_le_of_le_of_isAcyclic
      (SimpleGraph.connected_top : (⊤ : SimpleGraph α).Connected) le_top hT
  calc
    T.edgeFinset.card + 1 ≤ F.edgeFinset.card + 1 :=
      Nat.add_le_add_right (Finset.card_le_card (SimpleGraph.edgeFinset_mono hTF)) 1
    _ = Fintype.card α := hF.card_edgeFinset

/-- **Euler's bound** for any geodesic drawing with at least one edge. -/
theorem euler_lower_general [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (h : IsSphereDrawing G pos) (hE : 1 ≤ G.edgeFinset.card) :
    G.edgeFinset.card + 2 ≤ Fintype.card α + nFaces G pos := by
  classical
  have hG : G ≠ ⊥ := G.edgeFinset_nonempty.mp (Finset.card_pos.mp (by omega))
  obtain ⟨u, v, huv⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hG
  letI : Nonempty α := ⟨u⟩
  obtain ⟨T, hTG, hT, hreach⟩ := G.exists_isAcyclic_reachable_eq_le
  have hTr : T.Reachable u v := by
    rw [hreach]
    exact huv.reachable
  have hTne : T ≠ ⊥ := by
    intro he
    rw [he, SimpleGraph.reachable_bot] at hTr
    exact huv.ne hTr
  obtain ⟨a, b, hab⟩ := SimpleGraph.ne_bot_iff_exists_adj.mp hTne
  have hfaces : 1 ≤ nFaces T pos := one_le_nFaces hab
  have hbound := nFaces_le_of_le_reach h hTG hreach
  have hcard := card_edgeFinset_add_one_le_of_isAcyclic hT
  have hle : T.edgeFinset.card ≤ G.edgeFinset.card :=
    Finset.card_le_card (SimpleGraph.edgeFinset_mono hTG)
  omega

theorem corner_excess_general [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) (hE : 1 ≤ G.edgeFinset.card)
    (hdeg : ∀ w, ∃ u, G.Adj w u)
    (hcap : ∀ d : G.Dart, ∃ c : V3, ∃ δ > 0, leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c}) :
    3 * (G.edgeFinset.card + 2) ≤
      3 * Fintype.card α + {d : G.Dart | IsConvexCorner G pos d.fst d.snd}.ncard := by
  have he := euler_lower_general hd hE
  have hc := three_mul_nFaces_le_convex hd hdeg hcap
  omega

/-- **Six pieces**, any drawing: faces in caps, every vertex of degree at least two. -/
theorem six_pieces_general [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → V3} (hd : IsSphereDrawing G pos) [Nonempty α]
    (hcap : ∀ d : G.Dart, ∃ c : V3, ∃ δ > 0, leftFace G pos d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c})
    (hdeg0 : ∀ v, G.degree v ≠ 0) (hdeg1 : ∀ v, G.degree v ≠ 1) :
    6 + ∑ v, passes G pos v ≤ G.edgeFinset.card := by
  classical
  have hdeg : ∀ v, ∃ u, G.Adj v u := fun v =>
    (G.degree_pos_iff_exists_adj v).mp (Nat.pos_of_ne_zero (hdeg0 v))
  have hE : 1 ≤ G.edgeFinset.card := by
    obtain ⟨v⟩ := ‹Nonempty α›
    obtain ⟨u, hu⟩ := hdeg v
    apply Finset.card_pos.mpr
    exact ⟨s(v, u), SimpleGraph.mem_edgeFinset.mpr hu⟩
  have hc := corner_excess_general hd hE hdeg hcap
  have hb :
      2 * (∑ v, convAt G pos v) + 6 * Fintype.card α +
        2 * (∑ v, passes G pos v) ≤ 4 * (∑ v, G.degree v) := by
    have h := Finset.sum_le_sum (s := Finset.univ)
      (fun v _ => budget hd (hdeg0 v) (hdeg1 v))
    simpa only [Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_comm] using h
  rw [sum_convAt, G.sum_degrees_eq_twice_card_edges] at hb
  omega


/-! ## Part 8. Arrangements of great circles

The great circles `gcircle n = {x ∈ S2 | x ⬝ᵥ n = 0}` (`n ∈ N`) meet in the points `arrPts N`; the arcs between
consecutive points form a geodesic drawing (`isSphereDrawing_arr`) lying on the circles (`drawSet_arr_subset`) and
covering every circle that meets two others in different pairs of points (`gcircle_subset_drawSet_arr`). For the
visibility map of a light (mo-171439) the circles are those through the light and the edges of the polyhedron. -/

/-- The great circle with normal `n`. -/
def gcircle (n : V3) : Set V3 := {x | x ∈ S2 ∧ x ⬝ᵥ n = 0}

open Classical in
/-- The points where two of the circles meet. -/
noncomputable def arrPts (N : Finset V3) : Finset V3 :=
  ((N ×ˢ N).filter fun p => p.1 ⨯₃ p.2 ≠ 0).image fun p => nrm (p.1 ⨯₃ p.2)

/-- The arrangement graph: two points are joined when they lie on a common circle, are not antipodal, and no other
point of the arrangement lies on the arc between them. -/
def arrGraph (N : Finset V3) : SimpleGraph {p // p ∈ arrPts N} :=
  SimpleGraph.fromRel fun p q => p.1 + q.1 ≠ 0 ∧ (∃ n ∈ N, p.1 ⬝ᵥ n = 0 ∧ q.1 ⬝ᵥ n = 0) ∧
    ∀ r ∈ arrPts N, r ∈ sarc p.1 q.1 → r = p.1 ∨ r = q.1

theorem sarc_comm (a b : V3) : sarc a b = sarc b a := by
  ext x
  constructor <;> rintro ⟨hx, t, ht, c, hc, rfl⟩
  all_goals
    refine ⟨hx, 1 - t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, c, hc, ?_⟩
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    ring

namespace CodexW52400

lemma unit {N : Finset V3} {p : V3} (hp : p ∈ arrPts N) : p ∈ S2 := by
  obtain ⟨⟨n, m⟩, h, rfl⟩ := Finset.mem_image.mp hp
  exact nrm_mem_S2 (Finset.mem_filter.mp h).2

lemma ray {a z : V3} (ha : a ∈ S2) (hz : z ∈ S2) {c : ℝ}
    (hc : 0 ≤ c) (he : z = c • a) : z = a := by
  have hh : c * c = 1 := by
    have h : z ⬝ᵥ z = 1 := hz
    rw [he, smul_dotProduct, dotProduct_smul] at h
    simpa only [smul_eq_mul, show a ⬝ᵥ a = 1 from ha, mul_one] using h
  have : c = 1 := by nlinarith
  simpa [this] using he

lemma cone {a b z : V3} (hz : z ∈ S2) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : z = r • a + s • b) : z ∈ sarc a b := by
  by_cases hp : 0 < s
  · exact CodexW63033.cone_mem hz hr hp he
  have hsz : s = 0 := by linarith
  have hp : 0 < r := by
    by_contra hh
    have hrz : r = 0 := by linarith
    have : z = 0 := by simpa [hrz, hsz] using he
    have h : z ⬝ᵥ z = 1 := hz
    simp [this] at h
  rw [sarc_comm]
  apply CodexW63033.cone_mem hz hs hp
  simpa [add_comm] using he

lemma strict_cone {a b z : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hz : z ∈ sarc a b) (hza : z ≠ a) (hzb : z ≠ b) :
    ∃ r s : ℝ, 0 < r ∧ 0 < s ∧ z = r • a + s • b := by
  obtain ⟨hz, t, ht, c, hc, he⟩ := hz
  have he' : z = (c * (1-t)) • a + (c*t) • b := by rw [he]; module
  have hr : 0 ≤ c * (1-t) := mul_nonneg hc.le (sub_nonneg.mpr ht.2)
  have hs : 0 ≤ c*t := mul_nonneg hc.le ht.1
  refine ⟨c*(1-t), c*t, lt_of_le_of_ne hr ?_, lt_of_le_of_ne hs ?_, he'⟩
  · intro h
    apply hzb
    exact ray hb hz hs (by simpa [← h] using he')
  · intro h
    apply hza
    exact ray ha hz hr (by simpa [← h] using he')

lemma arc_plane {a b z n : V3} (ha : a ⬝ᵥ n = 0) (hb : b ⬝ᵥ n = 0)
    (hz : z ∈ sarc a b) : z ⬝ᵥ n = 0 := by
  obtain ⟨_, t, _, c, _, rfl⟩ := hz
  simp [smul_dotProduct, add_dotProduct, ha, hb]

lemma parallel {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hc : a ⨯₃ b = 0) : a = b ∨ a = -b := by
  by_cases h : a = b
  · exact Or.inl h
  right
  have hp : a + b = 0 := by
    by_contra hp
    exact CodexW69834.cross_ne ha hb h hp hc
  exact eq_neg_of_add_eq_zero_left hp

lemma meet_arr {N : Finset V3} {n m z : V3} (hn : n ∈ N) (hm : m ∈ N)
    (hc : n ⨯₃ m ≠ 0) (hz : z ∈ S2) (hzn : z ⬝ᵥ n = 0) (hzm : z ⬝ᵥ m = 0) :
    z ∈ arrPts N := by
  have hp : z ⨯₃ nrm (n ⨯₃ m) = 0 := by
    simp [nrm, cross_cross_eq_smul_sub_smul', hzn, hzm, dotProduct_comm n z]
  have hswap : m ⨯₃ n = -(n ⨯₃ m) := (cross_anticomm n m).symm
  have hm' : m ⨯₃ n ≠ 0 := by rw [hswap]; exact neg_ne_zero.mpr hc
  rcases parallel hz (nrm_mem_S2 hc) hp with he | he
  · apply Finset.mem_image.mpr
    exact ⟨(n,m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hm⟩,hc⟩, he.symm⟩
  · have he' : nrm (m ⨯₃ n) = z := by
      rw [hswap]
      simpa only [nrm, neg_dotProduct, dotProduct_neg, neg_neg, smul_neg] using he.symm
    exact Finset.mem_image.mpr ⟨(m,n),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hn⟩,hm'⟩, he'⟩

lemma plane_rep {a b n y : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hab : a ⨯₃ b ≠ 0) (hn : n ≠ 0) (han : a ⬝ᵥ n = 0)
    (hbn : b ⬝ᵥ n = 0) (hyn : y ⬝ᵥ n = 0) :
    y = CodexW37217.A a b y • a + CodexW37217.A b a y • b := by
  have he := (CodexW37217.coords ha hb hab).1 y
  have hd := congrArg (fun x : V3 => x ⬝ᵥ n) he
  simp only [hyn, add_dotProduct, smul_dotProduct, han, hbn, smul_eq_mul,
    mul_zero, zero_add] at hd
  have hC : CodexW37217.C a b y = 0 :=
    (mul_eq_zero.mp hd.symm).resolve_right (CodexW69834.basis_dot hab hn han hbn)
  simpa [hC] using he

lemma same_plane {n m y : V3} (hn : n ≠ 0) (hc : n ⨯₃ m = 0)
    (hym : y ⬝ᵥ m = 0) (hm : m ≠ 0) : y ⬝ᵥ n = 0 := by
  have he := cross_cross_eq_smul_sub_smul' y n m
  rw [hc] at he
  simp only [map_zero, hym, zero_smul, zero_sub, dotProduct_comm n y] at he
  have hh := congrArg (fun x : V3 => x ⬝ᵥ m) he
  simp only [zero_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul,
    eq_neg_iff_add_eq_zero, zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt (CodexW69834.self_pos hm))

lemma coeff_eq {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a ⨯₃ b ≠ 0)
    {r s u v : ℝ} (he : r • a + s • b = u • a + v • b) : r = u ∧ s = v := by
  have h₁ := (CodexW37217.coords ha hb hab).2 r s 0
  have h₂ := (CodexW37217.coords ha hb hab).2 u v 0
  simp only [zero_smul, add_zero] at h₁ h₂
  rw [he] at h₁
  exact ⟨h₁.1.symm.trans h₂.1, h₁.2.1.symm.trans h₂.2.1⟩

lemma first_nonneg {a b c d : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hd : d ∈ S2) (hab : a ⨯₃ b ≠ 0)
    {A B C D r s u v : ℝ} (hr : 0 < r) (hs : 0 < s) (hu : 0 < u) (hv : 0 < v)
    (hc : c = A • a + B • b) (hdd : d = C • a + D • b)
    (he : r • a + s • b = u • c + v • d)
    (ed : d ∈ sarc a b → d = a ∨ d = b)
    (eb : b ∈ sarc c d → b = c ∨ b = d) : 0 ≤ A := by
  have hh : r = u*A+v*C ∧ s = u*B+v*D := by
    apply coeff_eq ha hb hab
    calc
      r • a+s • b = u • c+v • d := he
      _ = (u*A+v*C) • a+(u*B+v*D) • b := by rw [hc,hdd]; module
  by_contra hn
  have hA : A < 0 := lt_of_not_ge hn
  have hC : 0 < C := by
    by_contra hn
    have : C ≤ 0 := le_of_not_gt hn
    have := mul_nonpos_of_nonneg_of_nonpos hv.le this
    have := mul_neg_of_pos_of_neg hu hA
    nlinarith [hh.1]
  have hD : D ≤ 0 := by
    by_contra hn
    have hD : 0 < D := lt_of_not_ge hn
    rcases ed (cone hd hC.le hD.le hdd) with he | he
    · have hcoef : C = 1 ∧ D = 0 := coeff_eq ha hb hab (by simpa [he] using hdd.symm)
      linarith [hcoef.2]
    · have hcoef : C = 0 ∧ D = 1 := coeff_eq ha hb hab (by simpa [he] using hdd.symm)
      linarith [hcoef.1]
  have hK : 0 < B*C-A*D := by
    have hpos : 0 < C*s-D*r := by
      have := mul_pos hC hs
      have := mul_nonpos_of_nonpos_of_nonneg hD hr.le
      linarith
    have heq : C*s-D*r = u*(B*C-A*D) := by rw [hh.1,hh.2]; ring
    rw [heq] at hpos
    exact (mul_pos_iff_of_pos_left hu).mp hpos
  have hbcd : b ∈ sarc c d := by
    apply cone hb (div_pos hC hK).le (div_pos (neg_pos.mpr hA) hK).le
    rw [hc,hdd]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc
      b i = ((B*C-A*D)*(B*C-A*D)⁻¹)*b i := by rw [mul_inv_cancel₀ (ne_of_gt hK), one_mul]
      _ = _ := by ring
  rcases eb hbcd with he | he
  · have hcoef : A = 0 ∧ B = 1 := coeff_eq ha hb hab (by simpa [← he] using hc.symm)
    linarith [hcoef.1]
  · have hcoef : C = 0 ∧ D = 1 := coeff_eq ha hb hab (by simpa [← he] using hdd.symm)
    linarith [hcoef.1]

lemma same_circle {a b c d z n : V3} (ha : a ∈ S2) (hb : b ∈ S2)
    (hc : c ∈ S2) (hd : d ∈ S2) (hab : a ⨯₃ b ≠ 0) (hn : n ≠ 0)
    (han : a ⬝ᵥ n = 0) (hbn : b ⬝ᵥ n = 0) (hcn : c ⬝ᵥ n = 0) (hdn : d ⬝ᵥ n = 0)
    (hz : z ∈ sarc a b) (hz' : z ∈ sarc c d)
    (hza : z ≠ a) (hzb : z ≠ b) (hzc : z ≠ c) (hzd : z ≠ d)
    (ea : a ∈ sarc c d → a = c ∨ a = d) (eb : b ∈ sarc c d → b = c ∨ b = d)
    (ec : c ∈ sarc a b → c = a ∨ c = b) (ed : d ∈ sarc a b → d = a ∨ d = b) :
    (c = a ∨ c = b) ∧ (d = a ∨ d = b) := by
  obtain ⟨r,s,hr,hs,he⟩ := strict_cone ha hb hz hza hzb
  obtain ⟨u,v,hu,hv,he'⟩ := strict_cone hc hd hz' hzc hzd
  have hcr := plane_rep ha hb hab hn han hbn hcn
  have hdr := plane_rep ha hb hab hn han hbn hdn
  have heq := he.symm.trans he'
  have hab' : b ⨯₃ a ≠ 0 := by rw [← cross_anticomm a b]; exact neg_ne_zero.mpr hab
  have hA := first_nonneg ha hb hd hab hr hs hu hv hcr hdr heq ed eb
  have hB := first_nonneg hb ha hd hab'
    (A := CodexW37217.A b a c) (B := CodexW37217.A a b c)
    (C := CodexW37217.A b a d) (D := CodexW37217.A a b d) hs hr hu hv
    (by simpa [add_comm] using hcr) (by simpa [add_comm] using hdr)
    (by simpa [add_comm] using heq)
    (by simpa only [sarc_comm b a, or_comm] using ed) ea
  have hC := first_nonneg ha hb hc hab hr hs hv hu hdr hcr
    (by simpa [add_comm] using heq) ec
    (by simpa only [sarc_comm d c, or_comm] using eb)
  have hD := first_nonneg hb ha hc hab'
    (A := CodexW37217.A b a d) (B := CodexW37217.A a b d)
    (C := CodexW37217.A b a c) (D := CodexW37217.A a b c) hs hr hv hu
    (by simpa [add_comm] using hdr) (by simpa [add_comm] using hcr)
    (by simpa [add_comm] using heq)
    (by simpa only [sarc_comm b a, or_comm] using ec)
    (by simpa only [sarc_comm d c, or_comm] using ea)
  exact ⟨ec (cone hc hA hB hcr), ed (cone hd hC hD hdr)⟩

lemma adj {N : Finset V3} {p q : {p // p ∈ arrPts N}} (h : (arrGraph N).Adj p q) :
    p.1 + q.1 ≠ 0 ∧ (∃ n ∈ N, p.1 ⬝ᵥ n = 0 ∧ q.1 ⬝ᵥ n = 0) ∧
      ∀ r ∈ arrPts N, r ∈ sarc p.1 q.1 → r = p.1 ∨ r = q.1 := by
  rcases h with ⟨_, h | h⟩
  · exact h
  · refine ⟨?_, ?_, ?_⟩
    · simpa only [add_comm] using h.1
    · obtain ⟨n,hn,hqn,hpn⟩ := h.2.1
      exact ⟨n,hn,hpn,hqn⟩
    · intro r hr hmem
      exact (h.2.2 r hr (by rwa [sarc_comm] at hmem)).symm

end CodexW52400

theorem isSphereDrawing_arr {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) :
    IsSphereDrawing (arrGraph N) Subtype.val := by
  classical
  refine ⟨fun v => CodexW52400.unit v.property, Subtype.val_injective, ?_, ?_, ?_⟩
  · intro u v huv
    exact (CodexW52400.adj huv).1
  · intro u v w huv hw
    exact ((CodexW52400.adj huv).2.2 w w.property hw).imp Subtype.ext Subtype.ext
  · intro u v u' v' huv huv' hne z hz hz'
    have hu := CodexW52400.unit u.property
    have hv := CodexW52400.unit v.property
    have hu' := CodexW52400.unit u'.property
    have hv' := CodexW52400.unit v'.property
    have he := CodexW52400.adj huv
    have he' := CodexW52400.adj huv'
    have hmem : z ∈ arrPts N := by
      by_contra hnot
      obtain ⟨n, hn, hun, hvn⟩ := he.2.1
      obtain ⟨m, hm, hum, hvm⟩ := he'.2.1
      by_cases hcross : n ⨯₃ m = 0
      · have hab : u.val ⨯₃ v.val ≠ 0 :=
          CodexW69834.cross_ne hu hv (fun h => huv.ne (Subtype.ext h)) he.1
        have hcu : u'.val ⬝ᵥ n = 0 := CodexW52400.same_plane (hN n hn) hcross hum (hN m hm)
        have hcv : v'.val ⬝ᵥ n = 0 := CodexW52400.same_plane (hN n hn) hcross hvm (hN m hm)
        have ha : z ≠ u.val := fun h => hnot (h ▸ u.property)
        have hb : z ≠ v.val := fun h => hnot (h ▸ v.property)
        have hc : z ≠ u'.val := fun h => hnot (h ▸ u'.property)
        have hd : z ≠ v'.val := fun h => hnot (h ▸ v'.property)
        obtain ⟨hc',hd'⟩ := CodexW52400.same_circle hu hv hu' hv' hab (hN n hn)
          hun hvn hcu hcv hz hz' ha hb hc hd
          (he'.2.2 _ u.property) (he'.2.2 _ v.property)
          (he.2.2 _ u'.property) (he.2.2 _ v'.property)
        have hc'' : u' = u ∨ u' = v := hc'.imp Subtype.ext Subtype.ext
        have hd'' : v' = u ∨ v' = v := hd'.imp Subtype.ext Subtype.ext
        rcases hc'' with h₁ | h₁ <;> rcases hd'' with h₂ | h₂
        · exact huv'.ne (h₁.trans h₂.symm)
        · exact hne (Sym2.eq_iff.mpr (Or.inl ⟨h₁.symm,h₂.symm⟩))
        · exact hne (Sym2.eq_iff.mpr (Or.inr ⟨h₂.symm,h₁.symm⟩))
        · exact huv'.ne (h₁.trans h₂.symm)
      · exact hnot (CodexW52400.meet_arr hn hm hcross hz.1
          (CodexW52400.arc_plane hun hvn hz) (CodexW52400.arc_plane hum hvm hz'))
    refine ⟨⟨z,hmem⟩, rfl, ?_, ?_⟩
    · exact (he.2.2 _ hmem hz).imp Subtype.ext Subtype.ext
    · exact (he'.2.2 _ hmem hz').imp Subtype.ext Subtype.ext

theorem drawSet_arr_subset {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) :
    drawSet (arrGraph N) Subtype.val ⊆ ⋃ n ∈ N, gcircle n := by
  classical
  intro x hx
  simp only [drawSet, Set.mem_union, Set.mem_range, Set.mem_iUnion] at hx
  simp only [Set.mem_iUnion]
  rcases hx with ⟨p, rfl⟩ | ⟨p, q, hpq, hx⟩
  · obtain ⟨⟨n, m⟩, hnm, heq⟩ := Finset.mem_image.mp p.property
    obtain ⟨hmem, hcross⟩ := Finset.mem_filter.mp hnm
    obtain ⟨hn, hm⟩ := Finset.mem_product.mp hmem
    refine ⟨n, hn, ?_⟩
    change p.val ∈ S2 ∧ p.val ⬝ᵥ n = 0
    rw [← heq]
    refine ⟨nrm_mem_S2 hcross, ?_⟩
    have hz : (n ⨯₃ m) ⬝ᵥ n = 0 := by
      rw [dotProduct_comm]
      exact dot_self_cross n m
    simp [nrm, smul_dotProduct, hz]
  · have hc : ∃ n ∈ N, p.val ⬝ᵥ n = 0 ∧ q.val ⬝ᵥ n = 0 := by
      rcases hpq.2 with h | h
      · exact h.2.1
      · obtain ⟨n, hn, hq, hp⟩ := h.2.1
        exact ⟨n, hn, hp, hq⟩
    obtain ⟨n, hn, hp, hq⟩ := hc
    refine ⟨n, hn, hx.1, ?_⟩
    obtain ⟨t, ht, c, hc, rfl⟩ := hx.2
    simp [smul_dotProduct, add_dotProduct, hp, hq]

namespace CodexW79356

lemma unit_ne {x : V3} (hx : x ∈ S2) : x ≠ 0 := by
  intro h
  have h' : x ⬝ᵥ x = 1 := hx
  simp [h] at h'

lemma cone {x a b : V3} (hx : x ∈ S2) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) (he : x = r • a + s • b) : x ∈ sarc a b := by
  have hp : 0 < r + s := by
    by_contra h
    have hr0 : r = 0 := by linarith
    have hs0 : s = 0 := by linarith
    exact unit_ne hx (by simpa [hr0, hs0] using he)
  refine ⟨hx, s / (r+s), ⟨div_nonneg hs hp.le, (div_le_one hp).mpr (by linarith)⟩,
    r+s, hp, ?_⟩
  rw [he]
  ext i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp
  <;> ring

noncomputable def path (a b : V3) (t : ℝ) : V3 := nrm ((1-t) • a + t • b)

lemma path_unit {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0) (t : ℝ) :
    path a b t ∈ S2 :=
  nrm_mem_S2 (CodexW76254.chord_ne ha hb hab t)

lemma norm_eq {x v : V3} (hx : x ∈ S2) {c : ℝ} (hc : 0 < c) (he : x = c • v) :
    nrm v = x := by
  rw [← CodexW18681.nrm_scale v hc, ← he]
  exact CodexW37217.unit_nrm hx

lemma arc_path {a b x : V3} (hx : x ∈ sarc a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, path a b t = x := by
  obtain ⟨hx, t, ht, c, hc, he⟩ := hx
  exact ⟨t, ht, norm_eq hx hc he⟩

lemma path_dot {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0) (t : ℝ) :
    0 < path a b t ⬝ᵥ (a+b) := by
  have hpos := CodexW69834.self_pos hab
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  have hd : 0 < 1 + a ⬝ᵥ b := by
    simp only [add_dotProduct, dotProduct_add, ha', hb', dotProduct_comm b a] at hpos
    linarith
  have hscale := CodexW76254.scale_pos (CodexW76254.chord_ne ha hb hab t)
  unfold path nrm
  rw [smul_dotProduct]
  simp only [smul_eq_mul]
  apply mul_pos hscale
  simp only [add_dotProduct, smul_dotProduct, dotProduct_add, ha', hb',
    dotProduct_comm b a, smul_eq_mul]
  nlinarith

lemma path_inj {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0)
    (hne : a ≠ b) : Function.Injective (path a b) := by
  intro u v he
  let k := fun t : ℝ => (Real.sqrt (((1-t) • a + t • b) ⬝ᵥ ((1-t) • a + t • b)))⁻¹
  have hk : ∀ t, 0 < k t := fun t => CodexW76254.scale_pos (CodexW76254.chord_ne ha hb hab t)
  have hd := congrArg (fun z : V3 => z ⬝ᵥ (a+b)) he
  have ha' : a ⬝ᵥ a = 1 := ha
  have hb' : b ⬝ᵥ b = 1 := hb
  have hp := CodexW69834.self_pos hab
  simp only [add_dotProduct, dotProduct_add, ha', hb', dotProduct_comm b a] at hp
  change (k u • ((1-u) • a+u • b)) ⬝ᵥ (a+b) =
    (k v • ((1-v) • a+v • b)) ⬝ᵥ (a+b) at hd
  simp only [smul_dotProduct, add_dotProduct, dotProduct_add, ha', hb',
    dotProduct_comm b a, smul_eq_mul] at hd
  have hkv : k u = k v := by nlinarith
  change k u • ((1-u) • a+u • b) = k v • ((1-v) • a+v • b) at he
  rw [hkv] at he
  have he' := (smul_right_injective _ (hk v).ne').eq_iff.mp he
  have hz : (u-v) • (b-a) = 0 := by
    calc
      _ = ((1-u) • a+u • b) - ((1-v) • a+v • b) := by module
      _ = 0 := sub_eq_zero.mpr he' 
  rcases smul_eq_zero.mp hz with hz | hz
  · linarith
  · exact (hne (sub_eq_zero.mp hz).symm).elim

lemma between {a b : V3} (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0)
    {u v : ℝ} (huv : u < v) {x : V3} :
    x ∈ sarc (path a b u) (path a b v) ↔ ∃ t ∈ Icc u v, path a b t = x := by
  let k := fun t : ℝ => (Real.sqrt (((1-t) • a + t • b) ⬝ᵥ ((1-t) • a + t • b)))⁻¹
  have hk : ∀ t, 0 < k t := fun t => CodexW76254.scale_pos (CodexW76254.chord_ne ha hb hab t)
  have hf : ∀ t, path a b t = k t • ((1-t) • a+t • b) := fun _ => rfl
  constructor
  · rintro ⟨hx, s, hs, c, hc, he⟩
    let d := (1-s)*k u+s*k v
    have hd : 0 < d := by
      dsimp [d]
      nlinarith [hk u, hk v, mul_nonneg (sub_nonneg.mpr hs.2) (hk u).le,
        mul_nonneg hs.1 (hk v).le]
    let t := ((1-s)*k u*u+s*k v*v)/d
    have ht : t ∈ Icc u v := by
      dsimp [t]
      constructor
      · apply (le_div_iff₀ hd).mpr
        dsimp [d]
        nlinarith [mul_nonneg (mul_nonneg hs.1 (hk v).le) (sub_nonneg.mpr huv.le)]
      · apply (div_le_iff₀ hd).mpr
        dsimp [d]
        nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) (hk u).le)
          (sub_nonneg.mpr huv.le)]
    refine ⟨t, ht, norm_eq hx (mul_pos hc hd) ?_⟩
    rw [he, hf u, hf v]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    dsimp [t]
    field_simp
    dsimp [d]
    ring
  · rintro ⟨t, ht, rfl⟩
    apply cone (path_unit ha hb hab t)
      (r := k t*(v-t)/(k u*(v-u))) (s := k t*(t-u)/(k v*(v-u)))
    · exact div_nonneg (mul_nonneg (hk t).le (sub_nonneg.mpr ht.2))
        (mul_nonneg (hk u).le (sub_nonneg.mpr huv.le))
    · exact div_nonneg (mul_nonneg (hk t).le (sub_nonneg.mpr ht.1))
        (mul_nonneg (hk v).le (sub_nonneg.mpr huv.le))
    · rw [hf t, hf u, hf v]
      ext i
      simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
      field_simp [(hk u).ne', (hk v).ne', sub_ne_zero.mpr huv.ne']
      <;> ring

lemma cover_arc {N : Finset V3} {n a b x : V3} (hn : n ∈ N)
    (ha : a ∈ S2) (hb : b ∈ S2) (hab : a+b ≠ 0) (hne : a ≠ b)
    (haN : a ∈ arrPts N) (hbN : b ∈ arrPts N)
    (han : a ⬝ᵥ n = 0) (hbn : b ⬝ᵥ n = 0) (hx : x ∈ sarc a b) :
    x ∈ drawSet (arrGraph N) Subtype.val := by
  classical
  by_cases hxN : x ∈ arrPts N
  · exact Or.inl ⟨⟨x, hxN⟩, rfl⟩
  have hinj := path_inj ha hb hab hne
  have hfin := Set.Finite.preimage hinj.injOn (arrPts N).finite_toSet
  let T := hfin.toFinset
  have hT : ∀ t, t ∈ T ↔ path a b t ∈ arrPts N := by
    intro t
    exact hfin.mem_toFinset
  have hzero : path a b 0 = a := by simp [path, CodexW37217.unit_nrm ha]
  have hone : path a b 1 = b := by simp [path, CodexW37217.unit_nrm hb]
  obtain ⟨t, ht, htx⟩ := arc_path hx
  have hnot : t ∉ T := by simpa [hT, htx] using hxN
  obtain ⟨u, hu, humax⟩ := Finset.exists_max_image (T.filter (· ≤ t)) id
    ⟨0, Finset.mem_filter.mpr ⟨(hT 0).mpr (by rw [hzero]; exact haN), ht.1⟩⟩
  obtain ⟨v, hv, hvmin⟩ := Finset.exists_min_image (T.filter (t ≤ ·)) id
    ⟨1, Finset.mem_filter.mpr ⟨(hT 1).mpr (by rw [hone]; exact hbN), ht.2⟩⟩
  obtain ⟨huT, hut⟩ := Finset.mem_filter.mp hu
  obtain ⟨hvT, htv⟩ := Finset.mem_filter.mp hv
  have hut' : u < t := lt_of_le_of_ne hut (fun he => hnot (he ▸ huT))
  have htv' : t < v := lt_of_le_of_ne htv (fun he => hnot (he.symm ▸ hvT))
  have huv : u < v := hut'.trans htv'
  let p : {p // p ∈ arrPts N} := ⟨path a b u, (hT u).mp huT⟩
  let q : {p // p ∈ arrPts N} := ⟨path a b v, (hT v).mp hvT⟩
  have hpq : (arrGraph N).Adj p q := by
    refine ⟨?_, Or.inl ⟨?_, ⟨n, hn, ?_, ?_⟩, ?_⟩⟩
    · intro he
      exact huv.ne (hinj (congrArg Subtype.val he))
    · intro he
      have hz := congrArg (fun z : V3 => z ⬝ᵥ (a+b)) he
      have hu := path_dot ha hb hab u
      have hv := path_dot ha hb hab v
      change (path a b u+path a b v) ⬝ᵥ (a+b) = 0 ⬝ᵥ (a+b) at hz
      rw [add_dotProduct, zero_dotProduct] at hz
      linarith
    · change path a b u ⬝ᵥ n = 0
      simp [path, nrm, smul_dotProduct, add_dotProduct, han, hbn]
    · change path a b v ⬝ᵥ n = 0
      simp [path, nrm, smul_dotProduct, add_dotProduct, han, hbn]
    · intro r hr hrarc
      obtain ⟨w, hw, hwr⟩ := (between ha hb hab huv).mp hrarc
      have hwT : w ∈ T := (hT w).mpr (by rw [hwr]; exact hr)
      rcases le_total w t with hwt | htw
      · have hwu := humax w (Finset.mem_filter.mpr ⟨hwT, hwt⟩)
        have he : w = u := le_antisymm hwu hw.1
        exact Or.inl (by simpa [p, he] using hwr.symm)
      · have hvw := hvmin w (Finset.mem_filter.mpr ⟨hwT, htw⟩)
        have he : w = v := le_antisymm hw.2 hvw
        exact Or.inr (by simpa [q, he] using hwr.symm)
  exact Or.inr (mem_iUnion.mpr ⟨p, mem_iUnion.mpr ⟨q,
    mem_iUnion.mpr ⟨hpq, (between ha hb hab huv).mpr ⟨t, ⟨hut, htv⟩, htx⟩⟩⟩⟩)

lemma neg_mem {N : Finset V3} {a : V3} (ha : a ∈ arrPts N) : -a ∈ arrPts N := by
  classical
  obtain ⟨⟨n, m⟩, hnm, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hnm, hne⟩ := Finset.mem_filter.mp hnm
  obtain ⟨hn, hm⟩ := Finset.mem_product.mp hnm
  apply Finset.mem_image.mpr
  refine ⟨(m,n), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hm,hn⟩, ?_⟩, ?_⟩
  · simpa only [← cross_anticomm n m, neg_ne_zero] using hne
  · change nrm (m ⨯₃ n) = -nrm (n ⨯₃ m)
    rw [← cross_anticomm n m]
    simp only [nrm, neg_dotProduct, dotProduct_neg, neg_neg, smul_neg]

lemma signed_cover {N : Finset V3} {n a b x : V3} (hn : n ∈ N)
    (ha : a ∈ S2) (hb : b ∈ S2) (hc : a ⨯₃ b ≠ 0)
    (haN : a ∈ arrPts N) (hbN : b ∈ arrPts N)
    (han : a ⬝ᵥ n = 0) (hbn : b ⬝ᵥ n = 0) (hx : x ∈ S2)
    {r s : ℝ} (he : x = r • a + s • b) :
    x ∈ drawSet (arrGraph N) Subtype.val := by
  classical
  let p := if 0 ≤ r then a else -a
  let q := if 0 ≤ s then b else -b
  have hp : p = a ∨ p = -a := by dsimp [p]; split_ifs <;> simp
  have hq : q = b ∨ q = -b := by dsimp [q]; split_ifs <;> simp
  have hpunit : p ∈ S2 := by
    rcases hp with h | h
    · rw [h]; exact ha
    · rw [h]; simpa [S2] using ha
  have hqunit : q ∈ S2 := by
    rcases hq with h | h
    · rw [h]; exact hb
    · rw [h]; simpa [S2] using hb
  have hpN : p ∈ arrPts N := hp.elim (fun h => h.symm ▸ haN) (fun h => h.symm ▸ neg_mem haN)
  have hqN : q ∈ arrPts N := hq.elim (fun h => h.symm ▸ hbN) (fun h => h.symm ▸ neg_mem hbN)
  have hpn : p ⬝ᵥ n = 0 := by rcases hp with h | h <;> simp [h, han]
  have hqn : q ⬝ᵥ n = 0 := by rcases hq with h | h <;> simp [h, hbn]
  have hpq : p ⨯₃ q ≠ 0 := by
    rcases hp with h | h <;> rcases hq with h' | h' <;>
      simpa only [h, h', map_neg, LinearMap.neg_apply, neg_neg, neg_ne_zero] using hc
  have hne : p ≠ q := by intro h; apply hpq; simp [h]
  have hanti : p+q ≠ 0 := by
    intro h
    have he : p = -q := eq_neg_of_add_eq_zero_left h
    apply hpq
    simp [he]
  apply cover_arc hn hpunit hqunit hanti hne hpN hqN hpn hqn
  apply cone hx (abs_nonneg r) (abs_nonneg s)
  have hrp : |r| • p = r • a := by
    dsimp [p]
    split_ifs with hr
    · rw [abs_of_nonneg hr]
    · rw [abs_of_neg (lt_of_not_ge hr)]
      simp
  have hsq : |s| • q = s • b := by
    dsimp [q]
    split_ifs with hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg (lt_of_not_ge hs)]
      simp
  rw [hrp, hsq]
  exact he

lemma crosses {n m m' : V3} :
    (n ⨯₃ m) ⨯₃ (n ⨯₃ m') = det3 n m m' • n := by
  rw [cross_cross_eq_smul_sub_smul']
  rw [dot_self_cross, zero_smul, sub_zero]
  congr 1
  rw [dotProduct_comm, triple_product_permutation]
  rfl

lemma initial {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) {n m m' : V3}
    (hn : n ∈ N) (hm : m ∈ N) (hm' : m' ∈ N) (hind : det3 n m m' ≠ 0)
    {x : V3} (hx : x ∈ gcircle n) : x ∈ drawSet (arrGraph N) Subtype.val := by
  classical
  have hc : (n ⨯₃ m) ⨯₃ (n ⨯₃ m') ≠ 0 := by
    rw [crosses]
    exact smul_ne_zero hind (hN n hn)
  have ha0 : n ⨯₃ m ≠ 0 := by intro h; apply hc; simp [h]
  have hb0 : n ⨯₃ m' ≠ 0 := by intro h; apply hc; simp [h]
  let a := nrm (n ⨯₃ m)
  let b := nrm (n ⨯₃ m')
  have ha : a ∈ S2 := nrm_mem_S2 ha0
  have hb : b ∈ S2 := nrm_mem_S2 hb0
  have haN : a ∈ arrPts N := Finset.mem_image.mpr
    ⟨(n,m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hm⟩, ha0⟩, rfl⟩
  have hbN : b ∈ arrPts N := Finset.mem_image.mpr
    ⟨(n,m'), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn,hm'⟩, hb0⟩, rfl⟩
  have han : a ⬝ᵥ n = 0 := by simp [a, nrm, smul_dotProduct, dotProduct_comm _ n, dot_self_cross]
  have hbn : b ⬝ᵥ n = 0 := by simp [b, nrm, smul_dotProduct, dotProduct_comm _ n, dot_self_cross]
  have hab : a ⨯₃ b ≠ 0 := by
    dsimp [a, b, nrm]
    simp only [map_smul, LinearMap.smul_apply]
    exact smul_ne_zero (CodexW76254.scale_pos hb0).ne'
      (smul_ne_zero (CodexW76254.scale_pos ha0).ne' hc)
  have hxc : x ⬝ᵥ (a ⨯₃ b) = 0 := by
    dsimp [a, b, nrm]
    simp only [map_smul, LinearMap.smul_apply, crosses]
    simp [dotProduct_smul, hx.2]
  have hD : 1 - (a ⬝ᵥ b)^2 ≠ 0 := by
    have hh := CodexW69834.self_pos hab
    have ha' : a ⬝ᵥ a = 1 := ha
    have hb' : b ⬝ᵥ b = 1 := hb
    rw [cross_dot_cross, ha', hb', dotProduct_comm b a] at hh
    nlinarith
  exact signed_cover hn ha hb hab haN hbN han hbn hx.1
    (CodexW23432.plane_repr ha hb hxc hD)

end CodexW79356

theorem gcircle_subset_drawSet_arr {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) {n m m' : V3} (hn : n ∈ N)
    (hm : m ∈ N) (hm' : m' ∈ N) (hind : det3 n m m' ≠ 0) :
    gcircle n ⊆ drawSet (arrGraph N) Subtype.val := by
  intro x hx
  exact CodexW79356.initial hN hn hm hm' hind hx


/-! ## Part 9. Labelled arrangements: six pieces

A labelling `L` of the sphere that is locally constant off finitely many great circles (for a light inside a
polyhedron: the face hit first) and whose label classes lie in closed caps of open hemispheres gives a drawing:
the arcs of the arrangement whose two sides carry different labels (`sepGraph`), on the vertices they touch (`SepV`).
Its faces carry one label each and lie in caps, and no vertex has degree one, so `six_pieces_general` applies
(`arrangement_six_pieces`). -/

section Labels

variable {β : Type*}

/-- The union of the circles of the arrangement. -/
def circUnion (N : Finset V3) : Set V3 := ⋃ n ∈ N, gcircle n

/-- `L` is locally constant on the sphere off the circles. -/
def LocConstOff (N : Finset V3) (L : V3 → β) : Prop :=
  ∀ x ∈ S2, x ∉ circUnion N → ∃ ε > 0, ∀ y ∈ S2, y ∉ circUnion N → dist y x < ε → L y = L x

/-- Every circle meets two others in different pairs of points. -/
def Covers (N : Finset V3) : Prop := ∀ n ∈ N, ∃ m ∈ N, ∃ m' ∈ N, det3 n m m' ≠ 0

/-- The arc from `p` to `q` separates two labels: the points just left and just right of its midpoint differ. -/
def SepArc (N : Finset V3) (L : V3 → β) (p q : {p // p ∈ arrPts N}) : Prop :=
  L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)) ≠
    L (leftPt Subtype.val q p (leftT (arrGraph N) Subtype.val q p))

/-- The separating arcs. -/
def sepGraph (N : Finset V3) (L : V3 → β) : SimpleGraph {p // p ∈ arrPts N} :=
  SimpleGraph.fromRel fun p q => (arrGraph N).Adj p q ∧ SepArc N L p q

/-- The vertices touched by separating arcs. -/
def SepV (N : Finset V3) (L : V3 → β) : Type := {p : {p // p ∈ arrPts N} // ∃ q, (sepGraph N L).Adj p q}

/-- The drawing of the separating arcs on the vertices they touch. -/
def sepG (N : Finset V3) (L : V3 → β) : SimpleGraph (SepV N L) := (sepGraph N L).comap Subtype.val

/-- Positions of `SepV`. -/
def sepPos (N : Finset V3) (L : V3 → β) : SepV N L → V3 := fun p => p.1.1

noncomputable instance (N : Finset V3) (L : V3 → β) : Fintype (SepV N L) := by
  classical
  unfold SepV
  infer_instance

/-- Near an inner point of an edge, the points off the drawing lie in the faces on the two sides of the edge. -/
theorem exists_two_sides [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {u v : α} (huv : G.Adj u v) {x : V3} (hx : x ∈ sarc (pos u) (pos v)) (hxu : x ≠ pos u) (hxv : x ≠ pos v) :
    ∃ ε > 0, ∀ y ∈ S2 \ drawSet G pos, dist y x < ε → y ∈ leftFace G pos u v ∨ y ∈ leftFace G pos v u := by
  classical
  have hn : pos u ⨯₃ pos v ≠ 0 := CodexW69834.cross_ne (hd.unit u) (hd.unit v)
    (fun he => huv.ne (hd.inj he)) (hd.anti huv)
  obtain ⟨hxS, p, hp, c, hc, he⟩ := hx
  have hp0 : 0 < p := by
    apply lt_of_le_of_ne hp.1
    intro hz
    apply hxu
    calc
      x = nrm x := (CodexW37217.unit_nrm hxS).symm
      _ = pos u := by
        rw [he, ← hz]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [CodexW18681.nrm_scale _ hc, CodexW37217.unit_nrm (hd.unit u)]
  have hp1 : p < 1 := by
    apply lt_of_le_of_ne hp.2
    intro hz
    apply hxv
    calc
      x = nrm x := (CodexW37217.unit_nrm hxS).symm
      _ = pos v := by
        rw [he, hz]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        rw [CodexW18681.nrm_scale _ hc, CodexW37217.unit_nrm (hd.unit v)]
  have hxr : x = (c*(1-p)) • pos u+(c*p) • pos v := by rw [he]; module
  have hr : 0 < c*(1-p) := mul_pos hc (sub_pos.mpr hp1)
  have hs : 0 < c*p := mul_pos hc hp0
  obtain ⟨ε, hε, hstrip⟩ := exists_left_strip hd huv
  obtain ⟨δ, hδ, hstrip'⟩ := exists_left_strip hd huv.symm
  have hleft : CodexW18681.strip (pos u) (pos v) ε ⊆ leftFace G pos u v := by
    apply CodexW18681.strip_subset_face hd huv hε
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit u) (hd.unit v) (hd.anti huv) s t),
      hstrip s hs t ht⟩
  have hright : CodexW18681.strip (pos v) (pos u) δ ⊆ leftFace G pos v u := by
    apply CodexW18681.strip_subset_face hd huv.symm hδ
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact ⟨nrm_mem_S2 (CodexW18681.vec_ne (hd.unit v) (hd.unit u) (hd.anti huv.symm) s t),
      hstrip' s hs t ht⟩
  obtain ⟨hrep, hval⟩ := CodexW37217.coords (hd.unit u) (hd.unit v) hn
  have hx' : x = (c*(1-p)) • pos u+(c*p) • pos v+(0 : ℝ) • (pos u ⨯₃ pos v) := by
    simpa using hxr
  have hvals := hval (c*(1-p)) (c*p) 0
  rw [← hx'] at hvals
  have hA : Continuous (CodexW37217.A (pos u) (pos v)) := by
    unfold CodexW37217.A
    fun_prop
  have hB : Continuous (CodexW37217.A (pos v) (pos u)) := by
    unfold CodexW37217.A
    fun_prop
  have hC : Continuous (CodexW37217.C (pos u) (pos v)) := by
    unfold CodexW37217.C
    fun_prop
  let U : Set V3 := {y | 0 < CodexW37217.A (pos u) (pos v) y ∧
    0 < CodexW37217.A (pos v) (pos u) y ∧
    |CodexW37217.C (pos u) (pos v) y| < min ε δ *
      min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y)}
  have hU : IsOpen U := (isOpen_lt continuous_const hA).inter
    ((isOpen_lt continuous_const hB).inter
      (isOpen_lt hC.abs (continuous_const.mul (hA.min hB))))
  have hxU : x ∈ U := by
    change 0 < CodexW37217.A (pos u) (pos v) x ∧
      0 < CodexW37217.A (pos v) (pos u) x ∧
      |CodexW37217.C (pos u) (pos v) x| < min ε δ *
        min (CodexW37217.A (pos u) (pos v) x) (CodexW37217.A (pos v) (pos u) x)
    rw [hvals.1, hvals.2.1, hvals.2.2, abs_zero]
    exact ⟨hr, hs, mul_pos (lt_min hε hδ) (lt_min hr hs)⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hxU)
  refine ⟨ρ, hρ, ?_⟩
  intro y hy hdist
  obtain ⟨hyA, hyB, hyC⟩ := hball hdist
  have hyrep := hrep y
  have hyN : y ∉ sarc (pos u) (pos v) := by
    intro hya
    exact hy.2 (Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr
      ⟨v, mem_iUnion.mpr ⟨huv, hya⟩⟩⟩))
  have hcy : CodexW37217.C (pos u) (pos v) y ≠ 0 := by
    intro hz
    have he : y = CodexW37217.A (pos u) (pos v) y • pos u+
        CodexW37217.A (pos v) (pos u) y • pos v := by simpa [hz] using hyrep
    apply hyN
    rw [← CodexW37217.unit_nrm hy.1, he]
    exact CodexW37217.cone_arc (hd.unit u) (hd.unit v) (hd.anti huv) hyA hyB
  rcases lt_or_gt_of_ne hcy with ht | ht
  · right
    apply hright
    have he : y = CodexW37217.A (pos v) (pos u) y • pos v+
        CodexW37217.A (pos u) (pos v) y • pos u+
        (-CodexW37217.C (pos u) (pos v) y) • (pos v ⨯₃ pos u) := by
      calc
        y = CodexW37217.A (pos u) (pos v) y • pos u+
            CodexW37217.A (pos v) (pos u) y • pos v+
            CodexW37217.C (pos u) (pos v) y • (pos u ⨯₃ pos v) := hyrep
        _ = _ := by rw [← cross_anticomm (pos u) (pos v)]; module
    rw [← CodexW37217.unit_nrm hy.1, he]
    apply CodexW37217.cone_strip (pos v) (pos u) hyB hyA (neg_pos.mpr ht)
    have hh : min ε δ * min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y) ≤
        δ * min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (le_min hyA.le hyB.le)
    rw [abs_of_neg ht] at hyC
    simpa [min_comm] using hyC.trans_le hh
  · left
    apply hleft
    rw [← CodexW37217.unit_nrm hy.1, hyrep]
    apply CodexW37217.cone_strip (pos u) (pos v) hyA hyB ht
    have hh : min ε δ * min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y) ≤
        ε * min (CodexW37217.A (pos u) (pos v) y) (CodexW37217.A (pos v) (pos u) y) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (le_min hyA.le hyB.le)
    rw [abs_of_pos ht] at hyC
    exact hyC.trans_le hh

/-- Near a vertex with a neighbour, the points off the drawing lie in faces on the left of darts ending there. -/
theorem exists_vertex_faces [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {p : α} (hp : ∃ u, G.Adj p u) :
    ∃ ε > 0, ∀ y ∈ S2 \ drawSet G pos, dist y (pos p) < ε → ∃ u, G.Adj u p ∧ y ∈ leftFace G pos u p := by
  classical
  have hrho : ∀ u : α, ∃ ρ : ℝ, 0 < ρ ∧ (G.Adj p u →
      sector (pos p) ρ (ang pos p (nextNb G pos p u)) (gap pos p u (nextNb G pos p u)) ⊆
        S2 \ drawSet G pos) := by
    intro u
    by_cases hu : G.Adj p u
    · obtain ⟨ρ, hρ, hs⟩ := exists_sector hd hu
      exact ⟨ρ, hρ, fun _ => hs⟩
    · exact ⟨1, zero_lt_one, fun h => (hu h).elim⟩
  choose ρ hρ hs using hrho
  let v := pos p
  let rad : V3 → ℝ := fun y => ‖CodexW76254.coord v y‖ / (y ⬝ᵥ v)
  have hv : v ∈ S2 := hd.unit p
  have hvv : v ⬝ᵥ v = 1 := hv
  have hc : Continuous (fun y : V3 => CodexW76254.coord v y) := by
    simp only [CodexW76254.coord, Complex.mk_eq_add_mul_I]
    fun_prop
  have hdot : Continuous (fun y : V3 => y ⬝ᵥ v) := by fun_prop
  have hrad : ContinuousAt rad v := hc.norm.continuousAt.div hdot.continuousAt (by rw [hvv]; norm_num)
  have hrad0 : rad v = 0 := by simp [rad, CodexW76254.coord_self hv]
  have hnear : ∀ᶠ y in 𝓝 v, 0 < y ⬝ᵥ v ∧ ∀ u : α, rad y < ρ u := by
    apply Filter.Eventually.and
    · exact hdot.continuousAt.eventually (Ioi_mem_nhds (by simpa only [hvv] using zero_lt_one (α := ℝ)))
    · rw [Filter.eventually_all]
      intro u
      exact hrad.eventually (Iio_mem_nhds (by rw [hrad0]; exact hρ u))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  refine ⟨ε, hε, ?_⟩
  intro y hyS hyball
  have hloc := hball hyball
  let R := connectedComponentIn (S2 \ drawSet G pos) y
  have hyR : y ∈ R := mem_connectedComponentIn hyS
  have hyne : y ≠ v := by
    intro he
    apply hyS.2
    exact Or.inl ⟨p, he.symm⟩
  obtain ⟨r, hr, hre, θ, hye⟩ := CodexW81113.chart hv hyS.1 hloc.1 hyne
  have hrsmall : ∀ u : α, r < ρ u := by
    intro u
    rw [hre]
    exact hloc.2 u
  obtain ⟨U, hU, hUR⟩ := isOpen_face hd y
  let F : ℝ → V3 := fun t => nrm (v + r •
    (Real.cos t • frame1 v + Real.sin t • (v ⨯₃ frame1 v)))
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hraw : Continuous (fun s : ℝ => v + r •
        (Real.cos s • frame1 v + Real.sin s • (v ⨯₃ frame1 v))) := by fun_prop
    exact ContinuousAt.comp (f := fun s : ℝ => v + r •
      (Real.cos s • frame1 v + Real.sin s • (v ⨯₃ frame1 v)))
      (CodexW69834.continuous_nrm (CodexW76254.dir_ne hv hr t)) hraw.continuousAt
  have hFU : IsOpen (F ⁻¹' U) := hU.preimage hF
  have hθ : θ ∈ F ⁻¹' U := by
    have hyU : y ∈ U ∩ S2 := by rw [hUR]; exact hyR
    simpa only [mem_preimage, F, ← hye] using hyU.1
  let A : Set ℝ := range (fun q : α × ℤ => ang pos p q.1 + q.2 * (2 * Real.pi))
  have hA : A.Countable := Set.countable_range _
  obtain ⟨t, htU, htA⟩ := (hA.dense_compl ℝ).inter_open_nonempty _ hFU ⟨θ, hθ⟩
  have ht : ∀ u : α, ∀ n : ℤ, t ≠ ang pos p u + n * (2 * Real.pi) := by
    intro u n he
    exact htA ⟨(u, n), he.symm⟩
  obtain ⟨u, hu, β, hβ, hcos, hsin⟩ := CodexW81113.angles hp ht
  have htsec : F t ∈ sector (pos p) (ρ u) (ang pos p (nextNb G pos p u))
      (gap pos p u (nextNb G pos p u)) := by
    refine ⟨r, ⟨hr, hrsmall u⟩, β, hβ, ?_⟩
    simp only [F, v, hcos, hsin]
  have htR : F t ∈ R := by
    change F t ∈ connectedComponentIn (S2 \ drawSet G pos) y
    rw [← hUR]
    exact ⟨htU, nrm_mem_S2 (CodexW76254.dir_ne hv hr t)⟩
  have hleft := sector_subset_leftFace hd hu.symm (hρ u) (hs u hu)
  have heq : leftFace G pos u p = R :=
    CodexW92893.component_eq (hleft htsec) htR
  exact ⟨u, hu.symm, heq.symm.subset hyR⟩

namespace CodexW9125

lemma gap_shrink {pos : α → V3} {v a b c : α}
    (hbc : ang pos v b ≠ ang pos v c)
    (hle : gap pos v a b ≤ gap pos v a c) :
    gap pos v b c < gap pos v a c := by
  have hab : 0 < gap pos v a b :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have hac : gap pos v a c ≤ 2 * Real.pi := by
    simpa only [gap, zero_add] using
      (toIocMod_mem_Ioc Real.two_pi_pos 0 (ang pos v a - ang pos v c)).2
  have hpos : 0 < gap pos v b c :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have hrev : 0 < gap pos v c b :=
    (toIocMod_mem_Ioc Real.two_pi_pos 0 _).1
  have hsum := gap_add_gap hbc
  rcases CodexW63392.gap_cases (pos := pos) v a b with h₁ | h₁ <;>
    rcases CodexW63392.gap_cases (pos := pos) v a c with h₂ | h₂ <;>
    rcases CodexW63392.gap_cases (pos := pos) v b c with h₃ | h₃ <;> linarith

end CodexW9125

/-- Turning clockwise around a vertex reaches every neighbour. -/
theorem nextNb_orbit [Fintype α] {G : SimpleGraph α} {pos : α → V3} (hd : IsSphereDrawing G pos)
    {p u w : α} (hu : G.Adj p u) (hw : G.Adj p w) : ∃ k : ℕ, (nextNb G pos p)^[k] u = w := by
  classical
  let f := nextNb G pos p
  let S := Finset.univ.filter (fun x => ∃ k : ℕ, f^[k] u = x)
  have hS : S.Nonempty := ⟨u, by simp [S]; exact ⟨0, rfl⟩⟩
  obtain ⟨a, ha, hmin⟩ := S.exists_min_image (fun x => gap pos p x w) hS
  obtain ⟨k, hk⟩ := (Finset.mem_filter.mp ha).2
  have hadj : ∀ n : ℕ, G.Adj p (f^[n] u) := by
    intro n
    induction n with
    | zero => exact hu
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact nextNb_adj ih
  have ha' : G.Adj p a := hk ▸ hadj k
  by_cases haw : a = w
  · exact ⟨k, hk.trans haw⟩
  have hnext : f^[k + 1] u = f a := by
    rw [Function.iterate_succ_apply', hk]
  by_cases hnw : f a = w
  · exact ⟨k + 1, hnext.trans hnw⟩
  have hn : f a ∈ S := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, k + 1, hnext⟩
  have hle := hmin (f a) hn
  have hlt := CodexW9125.gap_shrink (ang_ne hd (nextNb_adj ha') hw hnw)
    (gap_nextNb_le (pos := pos) ha' hw)
  exact False.elim (not_lt_of_ge hle hlt)

/-- With every circle covered, faces of the arrangement miss the circles, so the labelling is constant on them. -/
theorem label_const_leftFace {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L) {p q : {p // p ∈ arrPts N}} (hpq : (arrGraph N).Adj p q) :
    ∀ y ∈ leftFace (arrGraph N) Subtype.val p q,
      L y = L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)) := by
  have hcover : circUnion N ⊆ drawSet (arrGraph N) Subtype.val := by
    intro z hz
    rcases Set.mem_iUnion.1 hz with ⟨n, hz⟩
    rcases Set.mem_iUnion.1 hz with ⟨hn, hz⟩
    obtain ⟨m, hm, m', hm', hind⟩ := hcov n hn
    exact gcircle_subset_drawSet_arr hN hn hm hm' hind hz
  let S := S2 \ drawSet (arrGraph N) Subtype.val
  have hlocal : IsLocallyConstant (fun z : S => L z.val) := by
    apply (IsLocallyConstant.iff_exists_open _).2
    intro z
    obtain ⟨ε, hε, heq⟩ := hL z.val z.property.1 (fun hz => z.property.2 (hcover hz))
    refine ⟨Metric.ball z ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
    intro w hw
    exact heq w.val w.property.1 (fun hw => w.property.2 (hcover hw)) hw
  intro y hy
  change y ∈ connectedComponentIn S
    (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)) at hy
  have hx := connectedComponentIn_nonempty_iff.1 ⟨y, hy⟩
  rw [connectedComponentIn_eq_image hx] at hy
  obtain ⟨z, hz, rfl⟩ := hy
  exact hlocal.apply_eq_of_isPreconnected isPreconnected_connectedComponent hz
    mem_connectedComponent

namespace CodexW39870

theorem circle_neighbor [Fintype α] {G : SimpleGraph α} {pos : α → V3}
    (hd : IsSphereDrawing G pos) {p : α} {n : V3} (hn : n ≠ 0)
    (hp : pos p ∈ gcircle n) (hc : gcircle n ⊆ drawSet G pos) :
    ∃ u, G.Adj p u := by
  classical
  let a := pos p
  let d := n ⨯₃ a
  have haa : a ⬝ᵥ a = 1 := hp.1
  have han : a ⬝ᵥ n = 0 := hp.2
  have hna : n ⬝ᵥ a = 0 := by rw [dotProduct_comm]; exact han
  have hda : d ⬝ᵥ a = 0 := by simp [d, dotProduct_comm, dot_cross_self]
  have hdn : d ⬝ᵥ n = 0 := by simp [d, dotProduct_comm, dot_self_cross]
  have hdd : 0 < d ⬝ᵥ d := by
    dsimp [d]
    rw [cross_dot_cross, haa, han, hna]
    simpa using CodexW69834.self_pos hn
  have hw (t : ℝ) : a + t • d ≠ 0 := by
    intro he
    have hh := congrArg (fun v : V3 => v ⬝ᵥ a) he
    simpa [add_dotProduct, smul_dotProduct, haa, hda] using hh
  let f : ℝ → V3 := fun t => nrm (a + t • d)
  have hf : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro t
    exact (CodexW69834.continuous_nrm (hw t)).comp
      (f := fun r : ℝ => a + r • d) (by fun_prop)
  have hproj (t : ℝ) : gnom a (f t) = a + t • d := by
    have hs : Real.sqrt ((a + t • d) ⬝ᵥ (a + t • d)) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr (CodexW69834.self_pos (hw t)))
    have ha : (a + t • d) ⬝ᵥ a = 1 := by
      simp [add_dotProduct, smul_dotProduct, haa, hda]
    simp only [f, gnom, nrm, smul_dotProduct, ha, smul_eq_mul, mul_one,
      inv_inv, smul_smul, mul_inv_cancel₀ hs, one_smul]
  have hinj : Function.Injective f := by
    intro s t he
    have hh := congrArg (fun x => gnom a x) he
    rw [hproj, hproj] at hh
    have he' := congrArg (fun v : V3 => v ⬝ᵥ d) (add_left_cancel hh)
    simp only [smul_dotProduct, smul_eq_mul] at he'
    exact mul_right_cancel₀ (ne_of_gt hdd) he'
  let E : Set V3 := ⋃ (u : α) (v : α) (_ : G.Adj u v), sarc (pos u) (pos v)
  have hE : IsClosed E := by
    apply isClosed_iUnion_of_finite
    intro u
    apply isClosed_iUnion_of_finite
    intro v
    apply isClosed_iUnion_of_finite
    intro huv
    apply isClosed_sarc
    intro t ht
    have hh := CodexW69834.chord_ne (hd.unit u) (hd.unit v) (hd.anti huv) t
    convert hh using 1 <;> module
  have hfin : (f ⁻¹' range pos).Finite :=
    Set.Finite.preimage hinj.injOn (Set.finite_range pos)
  have hdense : Dense (f ⁻¹' range pos)ᶜ := hfin.countable.dense_compl ℝ
  have hsub : (f ⁻¹' range pos)ᶜ ⊆ f ⁻¹' E := by
    intro t ht
    have hft : f t ∈ gcircle n := by
      refine ⟨nrm_mem_S2 (hw t), ?_⟩
      simp [f, nrm, smul_dotProduct, add_dotProduct, han, hdn]
    exact (hc hft).resolve_left ht
  have hpE : f 0 ∈ E :=
    (hE.preimage hf).closure_subset (closure_mono hsub (hdense 0))
  have haE : pos p ∈ E := by simpa [f, nrm, haa, a] using hpE
  obtain ⟨u, hu⟩ := mem_iUnion.mp haE
  obtain ⟨v, hv⟩ := mem_iUnion.mp hu
  obtain ⟨huv, hpv⟩ := mem_iUnion.mp hv
  rcases hd.vert huv hpv with rfl | rfl
  · exact ⟨v, huv⟩
  · exact ⟨u, huv.symm⟩

theorem sep_adj {N : Finset V3} {L : V3 → β} {p q : {p // p ∈ arrPts N}}
    (hpq : (arrGraph N).Adj p q) (hs : SepArc N L p q) : (sepGraph N L).Adj p q := by
  exact ⟨hpq.ne, Or.inl ⟨hpq, hs⟩⟩

theorem sep_arc_mem {N : Finset V3} {L : V3 → β} {p q : {p // p ∈ arrPts N}}
    (hpq : (arrGraph N).Adj p q) (hs : SepArc N L p q) {z : V3}
    (hz : z ∈ sarc p.val q.val) : z ∈ drawSet (sepG N L) (sepPos N L) := by
  have he := sep_adj hpq hs
  let P : SepV N L := ⟨p, q, he⟩
  let Q : SepV N L := ⟨q, p, he.symm⟩
  exact Or.inr (mem_iUnion.mpr ⟨P, mem_iUnion.mpr ⟨Q,
    mem_iUnion.mpr ⟨he, hz⟩⟩⟩)

theorem vertex_labels {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N)
    {L : V3 → β} (hL : LocConstOff N L) {p : {p // p ∈ arrPts N}}
    (hs : ∀ q, (arrGraph N).Adj p q → ¬ SepArc N L p q)
    {u w : {p // p ∈ arrPts N}} (hu : (arrGraph N).Adj p u) (hw : (arrGraph N).Adj p w) :
    L (leftPt Subtype.val w p (leftT (arrGraph N) Subtype.val w p)) =
      L (leftPt Subtype.val u p (leftT (arrGraph N) Subtype.val u p)) := by
  classical
  let G := arrGraph N
  let c := fun v => L (leftPt Subtype.val v p (leftT G Subtype.val v p))
  have hd := isSphereDrawing_arr hN
  have hstep (v : {p // p ∈ arrPts N}) (hv : G.Adj p v) :
      c (nextNb G Subtype.val p v) = c v := by
    let q := nextNb G Subtype.val p v
    have hpq : G.Adj p q := nextNb_adj hv
    have he : L (leftPt Subtype.val p q (leftT G Subtype.val p q)) = c q :=
      not_not.mp (hs q hpq)
    have hface : leftFace G Subtype.val p q = leftFace G Subtype.val v p :=
      leftFace_phi hd ⟨(v, p), hv.symm⟩
    obtain ⟨ε, hε, hm⟩ := exists_leftPt_mem hd hv.symm
    have hmem := hm (ε / 2) (show ε / 2 ∈ Ioo (0 : ℝ) ε by constructor <;> linarith)
    have hmem' : leftPt Subtype.val v p (ε / 2) ∈ leftFace G Subtype.val p q := by
      rw [hface]
      exact hmem
    have h₁ := label_const_leftFace hN hcov hL hpq _ hmem'
    have h₂ := label_const_leftFace hN hcov hL hv.symm _ hmem
    exact he.symm.trans (h₁.symm.trans h₂)
  have hiter (k : ℕ) : G.Adj p ((nextNb G Subtype.val p)^[k] u) ∧
      c ((nextNb G Subtype.val p)^[k] u) = c u := by
    induction k with
    | zero => exact ⟨hu, rfl⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨nextNb_adj ih.1, (hstep _ ih.1).trans ih.2⟩
  obtain ⟨k, hk⟩ := nextNb_orbit hd hu hw
  change c w = c u
  rw [← hk]
  exact (hiter k).2

end CodexW39870

/-- Off the separating drawing, the labelling is locally constant up to the circles. -/
theorem locally_one_label {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L) {z : V3} (hz : z ∈ S2 \ drawSet (sepG N L) (sepPos N L)) :
    ∃ ε > 0, ∃ b : β, ∀ y ∈ S2, y ∉ circUnion N → dist y z < ε → L y = b := by
  classical
  by_cases hzc : z ∈ circUnion N
  · have hd := isSphereDrawing_arr hN
    have hcover : circUnion N ⊆ drawSet (arrGraph N) Subtype.val := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      obtain ⟨hnN, hxn⟩ := mem_iUnion.mp hn
      obtain ⟨m, hm, m', hm', hi⟩ := hcov n hnN
      exact gcircle_subset_drawSet_arr hN hnN hm hm' hi hxn
    have hoff (y : V3) (hy : y ∈ S2) (hyc : y ∉ circUnion N) :
        y ∈ S2 \ drawSet (arrGraph N) Subtype.val :=
      ⟨hy, fun he => hyc (drawSet_arr_subset hN he)⟩
    by_cases hv : z ∈ range (Subtype.val : {p // p ∈ arrPts N} → V3)
    · obtain ⟨p, rfl⟩ := hv
      have hs (q : {p // p ∈ arrPts N}) (hpq : (arrGraph N).Adj p q) :
          ¬ SepArc N L p q := by
        intro he
        have hsep := CodexW39870.sep_adj hpq he
        exact hz.2 (Or.inl ⟨⟨p, q, hsep⟩, rfl⟩)
      obtain ⟨n, hn⟩ := mem_iUnion.mp hzc
      obtain ⟨hnN, hpn⟩ := mem_iUnion.mp hn
      have hcn : gcircle n ⊆ drawSet (arrGraph N) Subtype.val := by
        intro x hx
        exact hcover (mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hnN, hx⟩⟩)
      obtain ⟨u, hu⟩ := CodexW39870.circle_neighbor hd (hN n hnN) hpn hcn
      obtain ⟨ε, hε, hnear⟩ := exists_vertex_faces hd ⟨u, hu⟩
      refine ⟨ε, hε, L (leftPt Subtype.val u p (leftT (arrGraph N) Subtype.val u p)), ?_⟩
      intro y hy hyc hyd
      obtain ⟨w, hw, hyw⟩ := hnear y (hoff y hy hyc) hyd
      exact (label_const_leftFace hN hcov hL hw y hyw).trans
        (CodexW39870.vertex_labels hN hcov hL hs hu hw.symm)
    · have he := (hcover hzc).resolve_left hv
      obtain ⟨p, hp⟩ := mem_iUnion.mp he
      obtain ⟨q, hq⟩ := mem_iUnion.mp hp
      obtain ⟨hpq, hzarc⟩ := mem_iUnion.mp hq
      have hzp : z ≠ p.val := fun he => hv ⟨p, he.symm⟩
      have hzq : z ≠ q.val := fun he => hv ⟨q, he.symm⟩
      have hs : ¬ SepArc N L p q := fun hs => hz.2 (CodexW39870.sep_arc_mem hpq hs hzarc)
      have heq : L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)) =
          L (leftPt Subtype.val q p (leftT (arrGraph N) Subtype.val q p)) := not_not.mp hs
      obtain ⟨ε, hε, hnear⟩ := exists_two_sides hd hpq hzarc hzp hzq
      refine ⟨ε, hε, L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q)), ?_⟩
      intro y hy hyc hyd
      rcases hnear y (hoff y hy hyc) hyd with hyf | hyf
      · exact label_const_leftFace hN hcov hL hpq y hyf
      · exact (label_const_leftFace hN hcov hL hpq.symm y hyf).trans heq.symm
  · obtain ⟨ε, hε, hm⟩ := hL z hz.1 hzc
    exact ⟨ε, hε, L z, hm⟩

namespace CodexW37291

theorem dense_plane_compl {n : V3} (hn : n ≠ 0) :
    Dense {v : V3 | v ⬝ᵥ n ≠ 0} := by
  apply dense_iff_inter_open.mpr
  rintro U hU ⟨x, hx⟩
  by_cases hxn : x ⬝ᵥ n = 0
  · have hc : ContinuousAt (fun t : ℝ => x + t • n) 0 := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • n ∈ U := by
      apply hc.eventually
      simpa using hU.mem_nhds hx
    have he' : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • n ∈ U :=
      he.filter_mono nhdsWithin_le_nhds
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htU, htpos⟩ := (he'.and ht).exists
    refine ⟨x + t • n, htU, ?_⟩
    simp only [mem_ofPred_eq, add_dotProduct, smul_dotProduct, smul_eq_mul, hxn, zero_add]
    exact (mul_pos htpos (CodexW69834.self_pos hn)).ne'
  · exact ⟨x, hx, hxn⟩

theorem near_off {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0)
    {z : V3} (hz : z ∈ S2) {ε : ℝ} (hε : 0 < ε) :
    ∃ w ∈ S2, w ∉ circUnion N ∧ dist w z < ε := by
  have hd : Dense (⋂ n ∈ (N : Set V3), {v : V3 | v ⬝ᵥ n ≠ 0}) := by
    apply dense_biInter_of_isOpen
    · intro n hn
      exact (isClosed_eq (by fun_prop : Continuous (fun v : V3 => v ⬝ᵥ n))
        continuous_const).isOpen_compl
    · exact N.finite_toSet.countable
    · intro n hn
      exact CodexW37291.dense_plane_compl (hN n hn)
  have hz0 : z ≠ 0 := by
    intro he
    have hzz : z ⬝ᵥ z = 1 := hz
    simp [he] at hzz
  have hfix : nrm z = z := by
    simp [nrm, show z ⬝ᵥ z = 1 from hz]
  have hc : ContinuousAt (fun v : V3 => dist (nrm v) z) z :=
    (CodexW69834.continuous_nrm hz0).dist continuousAt_const
  have hb : ∀ᶠ v : V3 in 𝓝 z, dist (nrm v) z < ε :=
    hc.eventually_lt continuousAt_const (by simpa [hfix] using hε)
  have hn : ∀ᶠ v : V3 in 𝓝 z, v ≠ 0 := isOpen_ne.mem_nhds hz0
  obtain ⟨v, hv, hv0, hvd⟩ := hd.inter_nhds_nonempty (hn.and hb)
  refine ⟨nrm v, nrm_mem_S2 hv0, ?_, hvd⟩
  intro hh
  obtain ⟨n, hn, hh⟩ := mem_iUnion₂.mp hh
  exact (mem_iInter₂.mp hv n hn) (CodexW69834.nrm_dot_zero hv0 hh.2)

end CodexW37291

/-- Each face of the separating drawing carries one label. -/
theorem label_const_face {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L) (x₀ : V3) {x y : V3}
    (hx : x ∈ connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀)
    (hy : y ∈ connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀)
    (hxU : x ∉ circUnion N) (hyU : y ∉ circUnion N) : L x = L y := by
  classical
  let R := connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀
  have hsub : R ⊆ S2 \ drawSet (sepG N L) (sepPos N L) :=
    connectedComponentIn_subset _ _
  have hlocal (z : R) := locally_one_label hN hcov hL (hsub z.property)
  choose ε hε b hb using hlocal
  have heq (z w : R) (hw : dist (w : V3) (z : V3) < ε z) : b w = b z := by
    obtain ⟨p, hpS, hpU, hp⟩ := CodexW37291.near_off hN (hsub w.property).1
      (lt_min (hε w) (sub_pos.mpr hw))
    have hpw : dist p (w : V3) < ε w := lt_of_lt_of_le hp (min_le_left _ _)
    have hpz : dist p (z : V3) < ε z := by
      have hpd := lt_of_lt_of_le hp (min_le_right (ε w) (ε z - dist (w : V3) (z : V3)))
      have ht := dist_triangle p (w : V3) (z : V3)
      linarith
    exact (hb w p hpS hpU hpw).symm.trans (hb z p hpS hpU hpz)
  have hconst : IsLocallyConstant b := by
    apply (IsLocallyConstant.iff_eventually_eq b).mpr
    intro z
    filter_upwards [Metric.ball_mem_nhds z (hε z)] with w hw
    exact heq z w hw
  have hpre : IsPreconnected (Set.univ : Set R) :=
    (Subtype.preconnectedSpace (isPreconnected_connectedComponentIn : IsPreconnected R)).isPreconnected_univ
  have hxy : b ⟨x, hx⟩ = b ⟨y, hy⟩ :=
    hconst.apply_eq_of_isPreconnected hpre (Set.mem_univ _) (Set.mem_univ _)
  have hbx : L x = b ⟨x, hx⟩ := hb ⟨x, hx⟩ x (hsub hx).1 hxU (by simpa using hε ⟨x, hx⟩)
  have hby : L y = b ⟨y, hy⟩ := hb ⟨y, hy⟩ y (hsub hy).1 hyU (by simpa using hε ⟨y, hy⟩)
  exact hbx.trans (hxy.trans hby.symm)

namespace CodexW63390

theorem drawing {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (L : V3 → β) :
    IsSphereDrawing (sepG N L) (sepPos N L) := by
  have hd := isSphereDrawing_arr hN
  have hadj {u v : SepV N L} (h : (sepG N L).Adj u v) :
      (arrGraph N).Adj u.1 v.1 := by
    change u.1 ≠ v.1 ∧
      (((arrGraph N).Adj u.1 v.1 ∧ SepArc N L u.1 v.1) ∨
        ((arrGraph N).Adj v.1 u.1 ∧ SepArc N L v.1 u.1)) at h
    exact h.2.elim (fun h => h.1) (fun h => h.1.symm)
  refine ⟨fun v => hd.unit v.1, ?_, fun {_ _} h => hd.anti (hadj h), ?_, ?_⟩
  · intro u v h
    exact Subtype.ext (Subtype.ext h)
  · intro u v w h hw
    exact (hd.vert (hadj h) hw).imp Subtype.ext Subtype.ext
  · intro u v u' v' h h' hne z hz hz'
    have hne' : s(u.1, v.1) ≠ s(u'.1, v'.1) := by
      intro he
      apply hne
      rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩)
    obtain ⟨w, hzw, hw, hw'⟩ := hd.edge (hadj h) (hadj h') hne' z hz hz'
    rcases hw with rfl | rfl
    · exact ⟨u, hzw, Or.inl rfl, hw'.imp Subtype.ext Subtype.ext⟩
    · exact ⟨v, hzw, Or.inr rfl, hw'.imp Subtype.ext Subtype.ext⟩

theorem dense_plane {n : V3} (hn : n ≠ 0) : Dense {x : V3 | x ⬝ᵥ n ≠ 0} := by
  apply dense_iff_inter_open.mpr
  intro U hU hne
  obtain ⟨x, hx⟩ := hne
  by_cases hxn : x ⬝ᵥ n = 0
  · have hc : ContinuousAt (fun t : ℝ => x + t • n) 0 := by fun_prop
    have he : ∀ᶠ t : ℝ in 𝓝 0, x + t • n ∈ U := by
      apply hc.eventually
      simpa using hU.mem_nhds hx
    have hp : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t, htU, ht⟩ := ((he.filter_mono nhdsWithin_le_nhds).and hp).exists
    refine ⟨x + t • n, htU, ?_⟩
    change (x + t • n) ⬝ᵥ n ≠ 0
    rw [add_dotProduct, smul_dotProduct, hxn, zero_add]
    exact ne_of_gt (mul_pos ht (CodexW69834.self_pos hn))
  · exact ⟨x, hx, hxn⟩

theorem dense_planes {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) :
    Dense {x : V3 | ∀ n ∈ N, x ⬝ᵥ n ≠ 0} := by
  have h := dense_biInter_of_isOpen
    (S := (N : Set V3)) (f := fun n => {x : V3 | x ⬝ᵥ n ≠ 0})
    (fun n _ => isOpen_ne_fun (by fun_prop) continuous_const)
    N.countable_toSet (fun n hn => CodexW63390.dense_plane (hN n hn))
  convert h using 1
  ext x
  simp

theorem face_dense {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0)
    {U : Set V3} (hU : IsOpen U) {x : V3} (hx : x ∈ U ∩ S2) :
    x ∈ closure ((U ∩ S2) \ circUnion N) := by
  have hx0 : x ≠ 0 := by
    intro he
    have hh : x ⬝ᵥ x = 1 := hx.2
    simp [he] at hh
  have hfix : nrm x = x := by
    simp [nrm, show x ⬝ᵥ x = 1 from hx.2]
  apply mem_closure_iff.mpr
  intro W hW hxW
  have hn : {z : V3 | z ≠ 0} ∈ 𝓝 x := isOpen_ne.mem_nhds hx0
  have hp : nrm ⁻¹' (U ∩ W) ∈ 𝓝 x :=
    (CodexW69834.continuous_nrm hx0).preimage_mem_nhds
      ((hU.inter hW).mem_nhds (by rw [hfix]; exact ⟨hx.1, hxW⟩))
  obtain ⟨z, hz, hz0, hzU, hzW⟩ := (CodexW63390.dense_planes hN).inter_nhds_nonempty (inter_mem hn hp)
  refine ⟨nrm z, hzW, ⟨hzU, nrm_mem_S2 hz0⟩, ?_⟩
  intro he
  obtain ⟨n, he⟩ := mem_iUnion.mp he
  obtain ⟨hnN, he⟩ := mem_iUnion.mp he
  exact hz n hnN (CodexW69834.nrm_dot_zero hz0 he.2)

end CodexW63390

/-- If every label class lies in a closed cap, so does every face of the separating drawing. -/
theorem sep_face_subset_cap {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L)
    (hcap : ∀ b : β, ∃ c : V3, ∃ δ > 0, ∀ x ∈ S2, x ∉ circUnion N → L x = b → δ ≤ x ⬝ᵥ c)
    (d : (sepG N L).Dart) :
    ∃ c : V3, ∃ δ > 0, leftFace (sepG N L) (sepPos N L) d.fst d.snd ⊆ {x | δ ≤ x ⬝ᵥ c} := by
  classical
  let x₀ := leftPt (sepPos N L) d.fst d.snd (leftT (sepG N L) (sepPos N L) d.fst d.snd)
  obtain ⟨U, hU, hUR⟩ := isOpen_face (CodexW63390.drawing hN L) x₀
  change ∃ c : V3, ∃ δ > 0,
    connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x₀ ⊆ {x | δ ≤ x ⬝ᵥ c}
  rw [← hUR]
  by_cases hne : (U ∩ S2).Nonempty
  · obtain ⟨x, hx⟩ := hne
    have hxc := CodexW63390.face_dense hN hU hx
    obtain ⟨y, hy⟩ := closure_nonempty_iff.mp ⟨x, hxc⟩
    obtain ⟨c, δ, hδ, hc⟩ := hcap (L y)
    refine ⟨c, δ, hδ, ?_⟩
    have hsub : (U ∩ S2) \ circUnion N ⊆ {z | δ ≤ z ⬝ᵥ c} := by
      intro z hz
      apply hc z hz.1.2 hz.2
      apply label_const_face hN hcov hL x₀
      · exact hUR ▸ hz.1
      · exact hUR ▸ hy.1
      · exact hz.2
      · exact hy.2
    have hclosed : IsClosed {z : V3 | δ ≤ z ⬝ᵥ c} :=
      isClosed_le continuous_const (by fun_prop)
    intro z hz
    exact closure_minimal hsub hclosed (CodexW63390.face_dense hN hU hz)
  · refine ⟨0, 1, zero_lt_one, ?_⟩
    intro x hx
    exact (hne ⟨x, hx⟩).elim

theorem isSphereDrawing_sep {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (L : V3 → β) :
    IsSphereDrawing (sepG N L) (sepPos N L) := by
  have hd := isSphereDrawing_arr hN
  have ha : ∀ {u v : SepV N L}, (sepG N L).Adj u v →
      (arrGraph N).Adj u.1 v.1 := by
    intro u v huv
    change u.1 ≠ v.1 ∧
      (((arrGraph N).Adj u.1 v.1 ∧ SepArc N L u.1 v.1) ∨
        ((arrGraph N).Adj v.1 u.1 ∧ SepArc N L v.1 u.1)) at huv
    rcases huv.2 with h | h
    · exact h.1
    · exact h.1.symm
  refine ⟨fun v => hd.unit v.1, ?_, ?_, ?_, ?_⟩
  · intro u v huv
    exact Subtype.ext (Subtype.ext huv)
  · intro u v huv
    exact hd.anti (ha huv)
  · intro u v w huv hw
    exact (hd.vert (ha huv) hw).imp Subtype.ext Subtype.ext
  · intro u v u' v' huv huv' hne z hz hz'
    have hne' : s(u.1, v.1) ≠ s(u'.1, v'.1) := by
      intro he
      apply hne
      rcases Sym2.eq_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hu, Subtype.ext hv⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hu, Subtype.ext hv⟩)
    obtain ⟨w, hwz, hw, hw'⟩ := hd.edge (ha huv) (ha huv') hne' z hz hz'
    rcases hw with hw | hw
    · subst w
      exact ⟨u, hwz, Or.inl rfl, hw'.imp Subtype.ext Subtype.ext⟩
    · subst w
      exact ⟨v, hwz, Or.inr rfl, hw'.imp Subtype.ext Subtype.ext⟩

namespace CodexW89657

lemma sep_adj_iff {N : Finset V3} {L : V3 → β} {p q : {p // p ∈ arrPts N}} :
    (sepGraph N L).Adj p q ↔ (arrGraph N).Adj p q ∧ SepArc N L p q := by
  change (p ≠ q ∧ (((arrGraph N).Adj p q ∧ SepArc N L p q) ∨
    ((arrGraph N).Adj q p ∧ SepArc N L q p))) ↔ _
  constructor
  · rintro ⟨hne, h | h⟩
    · exact h
    · exact ⟨h.1.symm, Ne.symm h.2⟩
  · intro h
    exact ⟨h.1.ne, Or.inl h⟩

lemma turn_label {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N)
    {L : V3 → β} (hL : LocConstOff N L) {p u : {p // p ∈ arrPts N}}
    (hu : (arrGraph N).Adj p u) :
    L (leftPt Subtype.val p (nextNb (arrGraph N) Subtype.val p u)
      (leftT (arrGraph N) Subtype.val p (nextNb (arrGraph N) Subtype.val p u))) =
    L (leftPt Subtype.val u p (leftT (arrGraph N) Subtype.val u p)) := by
  have hd := isSphereDrawing_arr hN
  have he : leftFace (arrGraph N) Subtype.val p (nextNb (arrGraph N) Subtype.val p u) =
      leftFace (arrGraph N) Subtype.val u p :=
    leftFace_phi hd ⟨(u, p), hu.symm⟩
  obtain ⟨ε, hε, hm⟩ := exists_leftPt_mem hd hu.symm
  have hx := hm (ε / 2) (show ε / 2 ∈ Ioo (0 : ℝ) ε by constructor <;> linarith)
  have hy := hx
  rw [← he] at hy
  exact (label_const_leftFace hN hcov hL (nextNb_adj hu) _ hy).symm.trans
    (label_const_leftFace hN hcov hL hu.symm _ hx)

end CodexW89657

/-- No vertex of the separating drawing has degree one: going around it the label must change back. -/
theorem sep_degree_ne_one {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L) [DecidableRel (sepG N L).Adj] (v : SepV N L) :
    (sepG N L).degree v ≠ 1 := by
  classical
  intro hdeg
  obtain ⟨w, hw, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hdeg
  have hwsep : (sepGraph N L).Adj v.1 w.1 := hw
  have hwarr := (CodexW89657.sep_adj_iff.mp hwsep).1
  have hwcut := (CodexW89657.sep_adj_iff.mp hwsep).2
  have honly (q : {p // p ∈ arrPts N}) (hq : (sepGraph N L).Adj v.1 q) : q = w.1 := by
    let z : SepV N L := ⟨q, v.1, hq.symm⟩
    have hz : (sepG N L).Adj v z := hq
    exact congrArg Subtype.val (huniq z hz)
  let f := nextNb (arrGraph N) Subtype.val v.1
  let B := fun p q : {p // p ∈ arrPts N} =>
    L (leftPt Subtype.val p q (leftT (arrGraph N) Subtype.val p q))
  have hturn (u : {p // p ∈ arrPts N}) (hu : (arrGraph N).Adj v.1 u) :
      B v.1 (f u) = B u v.1 := CodexW89657.turn_label hN hcov hL hu
  have hadj (k : ℕ) : (arrGraph N).Adj v.1 (f^[k] w.1) := by
    induction k with
    | zero => exact hwarr
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact nextNb_adj ih
  have hequal (k : ℕ) : B (f^[k] w.1) v.1 = B w.1 v.1 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      by_cases he : f (f^[k] w.1) = w.1
      · rw [he]
      · have hn : ¬ SepArc N L v.1 (f (f^[k] w.1)) := by
          intro hs
          exact he (honly _ (CodexW89657.sep_adj_iff.mpr ⟨nextNb_adj (hadj k), hs⟩))
        have hb : B v.1 (f (f^[k] w.1)) = B (f (f^[k] w.1)) v.1 :=
          not_ne_iff.mp hn
        exact hb.symm.trans ((hturn _ (hadj k)).trans ih)
  obtain ⟨k, hk⟩ := nextNb_orbit (isSphereDrawing_arr hN) (nextNb_adj hwarr) hwarr
  have hreturn : f (f^[k] w.1) = w.1 := by
    exact (Function.iterate_succ_apply' f k w.1).symm.trans hk
  apply hwcut
  change B v.1 w.1 = B w.1 v.1
  calc
    B v.1 w.1 = B v.1 (f (f^[k] w.1)) := by rw [hreturn]
    _ = B (f^[k] w.1) v.1 := hturn _ (hadj k)
    _ = B w.1 v.1 := hequal k

theorem sep_degree_ne_zero {N : Finset V3} (L : V3 → β) [DecidableRel (sepG N L).Adj] (v : SepV N L) :
    (sepG N L).degree v ≠ 0 := by
  obtain ⟨q, hq⟩ := v.property
  apply Nat.ne_of_gt
  apply ((sepG N L).degree_pos_iff_exists_adj v).2
  exact ⟨⟨q, ⟨v.val, hq.symm⟩⟩, hq⟩

namespace CodexW91605

lemma sphere_preconnected : IsPreconnected S2 := by
  have hr : 1 < Module.rank ℝ V3 := by
    simp [V3, rank_fun']
  have hp := (isPathConnected_compl_singleton_of_one_lt_rank hr (0 : V3)).isConnected
  have hc : ContinuousOn nrm ({0}ᶜ : Set V3) := by
    intro x hx
    exact (CodexW27112.cont_nrm (by simpa using hx)).continuousWithinAt
  have he : nrm '' ({0}ᶜ : Set V3) = S2 := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact nrm_mem_S2 (by simpa using hx)
    · intro x hx
      exact ⟨x, by simpa using CodexW16071.norm_ne hx, CodexW16071.norm_eq hx⟩
  rw [← he]
  exact (hp.image nrm hc).isPreconnected

lemma exists_off {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) :
    ∃ x ∈ S2, x ∉ circUnion N := by
  classical
  rcases N.eq_empty_or_nonempty with rfl | ⟨n, hn⟩
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · norm_num [S2, dotProduct, Fin.sum_univ_succ] <;> rfl
    · simp [circUnion]
  let f : {n // n ∈ N} → Module.Dual ℝ V3 := fun n =>
    { toFun := fun x => x ⬝ᵥ n.1
      map_add' := fun x y => add_dotProduct x y n.1
      map_smul' := fun r x => by simp [smul_dotProduct] }
  obtain ⟨x, hx⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f
    (fun m => ⟨m.1, ne_of_gt (CodexW27112.dot_pos (hN m.1 m.2))⟩)
  have hx0 : x ≠ 0 := by
    intro he
    exact hx ⟨n, hn⟩ (by simp [f, he])
  refine ⟨nrm x, nrm_mem_S2 hx0, ?_⟩
  intro h
  rcases mem_iUnion.mp h with ⟨m, hm⟩
  rcases mem_iUnion.mp hm with ⟨hmN, hm⟩
  exact hx ⟨m, hmN⟩ (CodexW69834.nrm_dot_zero hx0 hm.2)

end CodexW91605

/-- Some arc separates: otherwise one label would cover the whole sphere minus the circles, which lies in no cap. -/
theorem sepV_nonempty {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L)
    (hcap : ∀ b : β, ∃ c : V3, ∃ δ > 0, ∀ x ∈ S2, x ∉ circUnion N → L x = b → δ ≤ x ⬝ᵥ c) :
    Nonempty (SepV N L) := by
  classical
  by_contra he
  have hempty : IsEmpty (SepV N L) := ⟨fun v => he ⟨v⟩⟩
  have hd : drawSet (sepG N L) (sepPos N L) = ∅ := by
    ext x
    simp [drawSet]
  obtain ⟨x, hx, hxU⟩ := CodexW91605.exists_off hN
  have hy : -x ∈ S2 := by
    simpa [S2, neg_dotProduct, dotProduct_neg] using hx
  have hyU : -x ∉ circUnion N := by
    intro h
    apply hxU
    rcases mem_iUnion.mp h with ⟨n, hn⟩
    rcases mem_iUnion.mp hn with ⟨hnN, hn⟩
    refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨hnN, hx, ?_⟩⟩
    simpa only [neg_dotProduct, neg_eq_zero] using hn.2
  have hcomp : connectedComponentIn (S2 \ drawSet (sepG N L) (sepPos N L)) x = S2 := by
    rw [hd, diff_empty]
    exact CodexW91605.sphere_preconnected.connectedComponentIn hx
  have heq : L (-x) = L x :=
    label_const_face hN hcov hL x (hcomp.symm ▸ hy) (hcomp.symm ▸ hx) hyU hxU
  obtain ⟨c, δ, hδ, hb⟩ := hcap (L x)
  have hpos := hb x hx hxU rfl
  have hneg := hb (-x) hy hyU heq
  rw [neg_dotProduct] at hneg
  linarith

/-- **Six pieces for labelled arrangements.** -/
theorem arrangement_six_pieces {N : Finset V3} (hN : ∀ n ∈ N, n ≠ 0) (hcov : Covers N) {L : V3 → β}
    (hL : LocConstOff N L)
    (hcap : ∀ b : β, ∃ c : V3, ∃ δ > 0, ∀ x ∈ S2, x ∉ circUnion N → L x = b → δ ≤ x ⬝ᵥ c)
    [DecidableEq (SepV N L)] [DecidableRel (sepG N L).Adj] :
    6 + ∑ v, passes (sepG N L) (sepPos N L) v ≤ (sepG N L).edgeFinset.card := by
  letI : Nonempty (SepV N L) := sepV_nonempty hN hcov hL hcap
  exact six_pieces_general (isSphereDrawing_sep hN L)
    (sep_face_subset_cap hN hcov hL hcap)
    (sep_degree_ne_zero L) (sep_degree_ne_one hN hcov hL)

end Labels

end SphereGeometry
