/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib

/-!
# Plane graphs: straight-line drawings, winding numbers, Euler's bound, K₅ and K₃,₃

The plane is `ℂ`. A straight-line plane drawing of a finite simple graph puts the vertices at distinct
points and the edges on segments that meet only in common ends (`IsPlaneDrawing`).

* Part 1. Winding numbers of closed polygons by principal arguments: `windSum E z` is the angle swept at
  `z` by a list of segments. It is continuous off the segments, a multiple of `2π` for a closed chain
  (`windSum_mem_int`), hence constant on every preconnected set off the chain, and it jumps across a
  segment at a point that lies on no other segment (`windSum_jump`). This is the separation half of the
  Jordan curve theorem for polygons; nothing else from topology is needed.
* Part 2. Faces next to edges: `leftFace G pos u v` is the connected component of the complement of the
  drawing that contains the points just to the left of the edge `u → v`; `nFaces` counts these faces.
  Adding an edge between two vertices that are already joined adds a face (`nFaces_add_edge`), by the
  winding jump; hence Euler's bound `E + 2 ≤ V + F` for connected drawings (`euler_lower`).
* Part 3. Turning around faces: `phi` sends the dart `u → v` to `v → w` where `w` is the first neighbour of
  `v` clockwise after `u`; both darts see the same face on their left (`leftFace_phi`). In a connected
  drawing with at least three vertices the darts `d, φ d, φ² d` are distinct, so every face is on the left
  of at least three darts: `3 F ≤ 2 E`; without triangles four darts: `4 F ≤ 2 E`.
* Part 4. `E ≤ 3V − 6`, `E ≤ 2V − 4` without triangles, a vertex of degree at most five, and neither `K₅`
  nor `K₃,₃` has a straight-line plane drawing.
-/

open Complex Set Filter Topology

namespace PlanarGraphs

/-! ## Part 1. Winding numbers of closed polygons -/

/-- The angle swept at `z` by the segment from `a` to `b` (a principal value in `(-π, π]`). -/
noncomputable def sweep (z a b : ℂ) : ℝ := arg ((b - z) / (a - z))

/-- The union of the segments of a list of edges. -/
def edgeUnion (E : List (ℂ × ℂ)) : Set ℂ := ⋃ e ∈ E, segment ℝ e.1 e.2

/-- The total angle swept at `z` by a list of edges. -/
noncomputable def windSum (E : List (ℂ × ℂ)) (z : ℂ) : ℝ := (E.map fun e => sweep z e.1 e.2).sum

/-- A list of edges is a closed chain when its heads are a rearrangement of its tails (for example the
edges of a closed polygon). -/
def IsClosedChain (E : List (ℂ × ℂ)) : Prop := (E.map Prod.snd).Perm (E.map Prod.fst)

theorem div_mem_slitPlane {a b z : ℂ} (hz : z ∉ segment ℝ a b) : (b - z) / (a - z) ∈ slitPlane := by
  have haz : a - z ≠ 0 := by
    intro h
    have ha : a = z := sub_eq_zero.mp h
    exact hz (ha ▸ left_mem_segment ℝ a b)
  rw [Complex.mem_slitPlane_iff]
  by_contra h
  push_neg at h
  let r : ℝ := ((b - z) / (a - z)).re
  have hr : r ≤ 0 := h.1
  have hq : (b - z) / (a - z) = (r : ℂ) := by
    apply Complex.ext
    · rfl
    · simpa using h.2
  have hm : (r : ℂ) * (a - z) = b - z := by
    rw [← hq]
    exact div_mul_cancel₀ _ haz
  have hd : 0 < 1 - r := by linarith
  have hdc : (1 - (r : ℂ)) ≠ 0 := by
    exact_mod_cast (ne_of_gt hd)
  apply hz
  refine ⟨-r / (1 - r), 1 / (1 - r), div_nonneg (neg_nonneg.mpr hr) hd.le,
    div_nonneg zero_le_one hd.le, ?_, ?_⟩
  · field_simp
    ring
  · simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_one]
    field_simp
    linear_combination -hm

theorem continuousOn_windSum (E : List (ℂ × ℂ)) : ContinuousOn (windSum E) (edgeUnion E)ᶜ := by
  have h : ∀ (L : List (ℂ × ℂ)) (z : ℂ),
      z ∉ edgeUnion L → ContinuousAt (windSum L) z := by
    intro L
    induction L with
    | nil =>
        intro z hz
        change ContinuousAt (fun _ : ℂ => (0 : ℝ)) z
        exact continuousAt_const
    | cons e L ih =>
        intro z hz
        have he : z ∉ segment ℝ e.1 e.2 := by
          intro hze
          exact hz (mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨List.mem_cons_self, hze⟩⟩)
        have hL : z ∉ edgeUnion L := by
          intro hzL
          apply hz
          rcases mem_iUnion.1 hzL with ⟨f, hf⟩
          rcases mem_iUnion.1 hf with ⟨hfL, hzf⟩
          exact mem_iUnion.2 ⟨f, mem_iUnion.2 ⟨List.mem_cons_of_mem e hfL, hzf⟩⟩
        have hne : e.1 - z ≠ 0 := by
          intro hez
          apply he
          rw [← sub_eq_zero.mp hez]
          exact left_mem_segment ℝ e.1 e.2
        have hr : ContinuousAt (fun w : ℂ => (e.2 - w) / (e.1 - w)) z :=
          (continuousAt_const.sub continuousAt_id).div
            (continuousAt_const.sub continuousAt_id) hne
        have hs : ContinuousAt (fun w => sweep w e.1 e.2) z :=
          (Complex.continuousAt_arg (div_mem_slitPlane he)).comp
            (f := fun w : ℂ => (e.2 - w) / (e.1 - w)) hr
        change ContinuousAt (fun w => sweep w e.1 e.2 + windSum L w) z
        exact hs.add (ih z hL)
  intro z hz
  exact (h E z hz).continuousWithinAt

theorem windSum_mem_int {E : List (ℂ × ℂ)} (hE : IsClosedChain E) {z : ℂ} (hz : z ∉ edgeUnion E) :
    ∃ n : ℤ, windSum E z = 2 * Real.pi * n := by
  have hend : ∀ e ∈ E, e.1 - z ≠ 0 := by
    intro e he h
    have hze : z = e.1 := (sub_eq_zero.mp h).symm
    apply hz
    rw [edgeUnion]
    exact mem_iUnion.2 ⟨e, mem_iUnion.2 ⟨he, hze ▸ left_mem_segment ℝ e.1 e.2⟩⟩
  have hnz : (E.map fun e => e.1 - z).prod ≠ 0 := by
    apply List.prod_ne_zero
    intro hx
    obtain ⟨e, he, he0⟩ := List.mem_map.mp hx
    exact hend e he he0
  have hp : (E.map fun e => e.2 - z).prod = (E.map fun e => e.1 - z).prod := by
    simpa only [List.map_map, Function.comp_def] using
      (hE.map (fun x => x - z)).prod_eq
  have hdiv : ∀ L : List (ℂ × ℂ),
      (L.map fun e => (e.2 - z) / (e.1 - z)).prod =
        (L.map fun e => e.2 - z).prod / (L.map fun e => e.1 - z).prod := by
    intro L
    induction L with
    | nil => simp
    | cons e L ih => simp only [List.map_cons, List.prod_cons, ih, div_mul_div_comm]
  have hone : (E.map fun e => (e.2 - z) / (e.1 - z)).prod = 1 := by
    rw [hdiv, hp, div_self hnz]
  have hexp : ∀ L : List (ℂ × ℂ),
      (‖(L.map fun e => (e.2 - z) / (e.1 - z)).prod‖ : ℂ) *
        exp ((windSum L z : ℂ) * I) =
          (L.map fun e => (e.2 - z) / (e.1 - z)).prod := by
    intro L
    induction L with
    | nil => simp [windSum]
    | cons e L ih =>
      have hw : windSum (e :: L) z = sweep z e.1 e.2 + windSum L z := by
        simp [windSum]
      simp only [List.map_cons, List.prod_cons, norm_mul, ofReal_mul, hw,
        ofReal_add, add_mul, exp_add]
      calc
        _ = ((‖(e.2 - z) / (e.1 - z)‖ : ℂ) * exp ((sweep z e.1 e.2 : ℂ) * I)) *
            ((‖(L.map fun e => (e.2 - z) / (e.1 - z)).prod‖ : ℂ) *
              exp ((windSum L z : ℂ) * I)) := by ring
        _ = _ := by rw [ih, sweep, norm_mul_exp_arg_mul_I]
  have hexp1 : exp ((windSum E z : ℂ) * I) = 1 := by
    simpa only [hone, norm_one, ofReal_one, one_mul] using hexp E
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hexp1
  refine ⟨n, ?_⟩
  have hi := congrArg Complex.im hn
  simpa [Complex.mul_im, mul_comm, mul_left_comm, mul_assoc] using hi


theorem windSum_eq_of_isPreconnected {E : List (ℂ × ℂ)} (hE : IsClosedChain E) {S : Set ℂ}
    (hS : IsPreconnected S) (hSE : Disjoint S (edgeUnion E)) {x y : ℂ} (hx : x ∈ S) (hy : y ∈ S) :
    windSum E x = windSum E y := by
  have hc : ContinuousOn (windSum E) S :=
    (continuousOn_windSum E).mono (fun _ hz => hSE.notMem_of_mem_left hz)
  have hr : windSum E '' S ⊆ Set.range (fun n : ℤ => 2 * Real.pi * (n : ℝ)) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨n, hn⟩ := windSum_mem_int hE (hSE.notMem_of_mem_left hz)
    exact ⟨n, hn.symm⟩
  have ht := (Set.countable_range (fun n : ℤ => 2 * Real.pi * (n : ℝ))).isTotallyDisconnected
  exact ht _ hr (hS.image (windSum E) hc) ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩

namespace CodexW22607

theorem cont (E : List (ℂ × ℂ)) {z : ℂ} (hz : z ∉ edgeUnion E) :
    ContinuousAt (windSum E) z := by
  induction E with
  | nil =>
    change ContinuousAt (fun _ : ℂ => (0 : ℝ)) z
    exact continuousAt_const
  | cons e E ih =>
    have he : z ∉ segment ℝ e.1 e.2 := by
      intro h
      apply hz
      simp only [edgeUnion, mem_iUnion]
      exact ⟨e, by simp, h⟩
    have hE : z ∉ edgeUnion E := by
      intro h
      apply hz
      simpa only [edgeUnion, List.mem_cons, iUnion_iUnion_eq_or_left, mem_union] using
        (Or.inr h : z ∈ segment ℝ e.1 e.2 ∪ edgeUnion E)
    have hne : e.1 - z ≠ 0 := by
      intro h
      have heq := sub_eq_zero.mp h
      apply he
      rw [← heq]
      exact left_mem_segment ℝ e.1 e.2
    have hc : ContinuousAt (fun w : ℂ => (e.2 - w) / (e.1 - w)) z :=
      (continuousAt_const.sub continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hne
    change ContinuousAt (fun w : ℂ => arg ((e.2 - w) / (e.1 - w)) + windSum E w) z
    exact ((Complex.continuousAt_arg (div_mem_slitPlane he)).comp
      (f := fun w : ℂ => (e.2 - w) / (e.1 - w)) hc).add (ih hE)

theorem ratio {a b : ℂ} (hab : a ≠ b) (t : ℝ) :
    (b - ((a + b) / 2 + t * I * (b - a))) /
      (a - ((a + b) / 2 + t * I * (b - a))) =
      ((1 : ℂ) / 2 - t * I) / (-1 / 2 - t * I) := by
  have h₁ : b - ((a + b) / 2 + t * I * (b - a)) =
      (b - a) * (1 / 2 - t * I) := by ring
  have h₂ : a - ((a + b) / 2 + t * I * (b - a)) =
      (b - a) * (-1 / 2 - t * I) := by ring
  rw [h₁, h₂, mul_div_mul_left _ _ (sub_ne_zero.mpr hab.symm)]

theorem bounds {a b : ℂ} (hab : a ≠ b) {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) :
    Real.pi / 2 < sweep ((a + b) / 2 + t * I * (b - a)) a b ∧
    sweep ((a + b) / 2 - t * I * (b - a)) a b < -(Real.pi / 2) := by
  have hsq : t * t < 1 / 4 := by
    nlinarith [mul_pos (show 0 < 1 / 2 - t by linarith)
      (show 0 < 1 / 2 + t by linarith)]
  have hr : (((1 : ℂ) / 2 - t * I) / (-1 / 2 - t * I)).re < 0 := by
    simp [Complex.div_re, Complex.normSq_apply]
    rw [← add_div]
    apply div_neg_of_neg_of_pos <;> nlinarith
  have hi : 0 < (((1 : ℂ) / 2 - t * I) / (-1 / 2 - t * I)).im := by
    simp [Complex.div_im, Complex.normSq_apply]
    apply (div_lt_div_iff_of_pos_right (by nlinarith)).2
    norm_num
    linarith
  have hr' : (((1 : ℂ) / 2 - (-t : ℝ) * I) / (-1 / 2 - (-t : ℝ) * I)).re < 0 := by
    simp [Complex.div_re, Complex.normSq_apply]
    rw [← add_div]
    apply div_neg_of_neg_of_pos <;> nlinarith
  have hi' : (((1 : ℂ) / 2 - (-t : ℝ) * I) / (-1 / 2 - (-t : ℝ) * I)).im < 0 := by
    simp [Complex.div_im, Complex.normSq_apply]
    apply (div_lt_div_iff_of_pos_right (by nlinarith)).2
    norm_num
    linarith
  constructor
  · rw [sweep, ratio hab]
    exact lt_of_not_ge (fun h => (Complex.arg_le_pi_div_two_iff.mp h).elim
      (not_le.mpr hr) (not_lt.mpr hi.le))
  · have hn : (a + b) / 2 - t * I * (b - a) =
        (a + b) / 2 + (-t : ℝ) * I * (b - a) := by push_cast; ring
    rw [hn, sweep, ratio hab]
    exact lt_of_not_ge (fun h => (Complex.neg_pi_div_two_le_arg_iff.mp h).elim
      (not_le.mpr hr') (not_le.mpr hi'))

end CodexW22607

theorem windSum_jump (L₁ L₂ : List (ℂ × ℂ)) {a b : ℂ} (hab : a ≠ b)
    (hm : (a + b) / 2 ∉ edgeUnion (L₁ ++ L₂)) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε,
      windSum (L₁ ++ (a, b) :: L₂) ((a + b) / 2 + t * I * (b - a)) ≠
        windSum (L₁ ++ (a, b) :: L₂) ((a + b) / 2 - t * I * (b - a)) := by
  have hc := CodexW22607.cont (L₁ ++ L₂) hm
  have hp : ContinuousAt (fun t : ℝ =>
      windSum (L₁ ++ L₂) ((a + b) / 2 + t * I * (b - a))) 0 := by
    apply ContinuousAt.comp (g := windSum (L₁ ++ L₂))
      (f := fun t : ℝ => (a + b) / 2 + t * I * (b - a))
    · simpa using hc
    · fun_prop
  have hn : ContinuousAt (fun t : ℝ =>
      windSum (L₁ ++ L₂) ((a + b) / 2 - t * I * (b - a))) 0 := by
    apply ContinuousAt.comp (g := windSum (L₁ ++ L₂))
      (f := fun t : ℝ => (a + b) / 2 - t * I * (b - a))
    · simpa using hc
    · fun_prop
  have hd : ContinuousAt (fun t : ℝ =>
      windSum (L₁ ++ L₂) ((a + b) / 2 + t * I * (b - a)) -
      windSum (L₁ ++ L₂) ((a + b) / 2 - t * I * (b - a))) 0 := hp.sub hn
  have he : ∀ᶠ t : ℝ in 𝓝 0,
      -Real.pi < windSum (L₁ ++ L₂) ((a + b) / 2 + t * I * (b - a)) -
      windSum (L₁ ++ L₂) ((a + b) / 2 - t * I * (b - a)) := by
    apply (continuousAt_const.eventually_lt hd)
    simpa using Real.pi_pos
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min ε (1 / 2), lt_min hε (by norm_num), ?_⟩
  intro t ht
  have htε : dist t 0 < ε := by
    simpa [Real.dist_eq, abs_of_pos ht.1] using (lt_min_iff.mp ht.2).1
  have hb := CodexW22607.bounds hab ht.1 (lt_min_iff.mp ht.2).2
  have hh := hε' htε
  intro heq
  simp only [windSum, List.map_append, List.map_cons, List.sum_append,
    List.sum_cons] at heq hh
  linarith

/-! ## Part 2. Straight-line drawings and the faces next to their edges -/

variable {α : Type*}

/-- A straight-line plane drawing of a simple graph `G`: distinct vertices go to distinct points, no vertex
lies on an edge except at its ends, and two different edges meet at most in a common end. -/
structure IsPlaneDrawing (G : SimpleGraph α) (pos : α → ℂ) : Prop where
  inj : Function.Injective pos
  vert : ∀ ⦃u v w : α⦄, G.Adj u v → pos w ∈ segment ℝ (pos u) (pos v) → w = u ∨ w = v
  edge : ∀ ⦃u v u' v' : α⦄, G.Adj u v → G.Adj u' v' → s(u, v) ≠ s(u', v') →
    ∀ z ∈ segment ℝ (pos u) (pos v), z ∈ segment ℝ (pos u') (pos v') →
      ∃ w, z = pos w ∧ (w = u ∨ w = v) ∧ (w = u' ∨ w = v')

/-- The drawing as a set: the vertex points and the edge segments. -/
def drawSet (G : SimpleGraph α) (pos : α → ℂ) : Set ℂ :=
  range pos ∪ ⋃ (u : α) (v : α) (_ : G.Adj u v), segment ℝ (pos u) (pos v)

/-- The point at offset `t` to the left of the midpoint of the edge from `u` to `v`. -/
noncomputable def leftPt (pos : α → ℂ) (u v : α) (t : ℝ) : ℂ := (pos u + pos v) / 2 + t * I * (pos v - pos u)

open Classical in
/-- A positive offset keeping the left points off the drawing (chosen once; `1` if there is none). -/
noncomputable def leftT (G : SimpleGraph α) (pos : α → ℂ) (u v : α) : ℝ :=
  if h : ∃ ε > 0, ∀ t ∈ Ioc (0 : ℝ) ε, leftPt pos u v t ∉ drawSet G pos then Classical.choose h else 1

/-- The face to the left of the edge from `u` to `v`: the component of the complement of the drawing
containing the points just to the left of the midpoint. -/
noncomputable def leftFace (G : SimpleGraph α) (pos : α → ℂ) (u v : α) : Set ℂ :=
  connectedComponentIn (drawSet G pos)ᶜ (leftPt pos u v (leftT G pos u v))

/-- The number of faces next to an edge: the faces on the left of some dart. -/
noncomputable def nFaces (G : SimpleGraph α) (pos : α → ℂ) : ℕ :=
  (Set.range fun d : G.Dart => leftFace G pos d.fst d.snd).ncard

theorem IsPlaneDrawing.mono {G H : SimpleGraph α} {pos : α → ℂ} (h : IsPlaneDrawing G pos)
    (hHG : H ≤ G) : IsPlaneDrawing H pos := by
  refine ⟨h.inj, ?_, ?_⟩
  · intro u v w huv hw
    exact h.vert (hHG huv) hw
  · intro u v u' v' huv hu'v' hne z hz hz'
    exact h.edge (hHG huv) (hHG hu'v') hne z hz hz'

theorem isClosed_drawSet [Finite α] (G : SimpleGraph α) (pos : α → ℂ) : IsClosed (drawSet G pos) := by
  unfold drawSet
  refine (Set.finite_range pos).isClosed.union ?_
  refine isClosed_iUnion_of_finite fun u => ?_
  refine isClosed_iUnion_of_finite fun v => ?_
  refine isClosed_iUnion_of_finite fun _ => ?_
  rw [segment_eq_image]
  exact (isCompact_Icc.image (by fun_prop)).isClosed

namespace CodexW47512

theorem coords {a b z : ℂ} (hz : z ∈ segment ℝ a b) :
    ∃ r ∈ Icc (0 : ℝ) 1,
      z.re = (1-r)*a.re+r*b.re ∧ z.im = (1-r)*a.im+r*b.im := by
  rw [segment_eq_image] at hz
  obtain ⟨r, hr, rfl⟩ := hz
  exact ⟨r, hr, by simp [Complex.real_smul], by simp [Complex.real_smul]⟩

theorem strip_segment (a b : ℂ)
    (h : ∀ x ∈ Ioo (0 : ℝ) 1, (x : ℂ) ∈ segment ℝ a b → a.im = 0 ∧ b.im = 0) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
      (s : ℂ) + t * I ∉ segment ℝ a b := by
  by_cases hz : ∃ z ∈ segment ℝ a b, z.im = 0
  · obtain ⟨z, hz, hzi⟩ := hz
    obtain ⟨r, hr, hzr, hzim⟩ := coords hz
    by_cases hab : a.im = b.im
    · refine ⟨1, zero_lt_one, ?_⟩
      intro s hs t ht hw
      obtain ⟨q, hq, hwr, hwi⟩ := coords hw
      simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
        mul_one, mul_zero, add_zero, zero_add] at hwi
      have ha : a.im = 0 := by rw [← hab] at hzim; nlinarith
      have hb : b.im = 0 := hab.symm.trans ha
      simp [ha, hb] at hwi
      linarith [ht.1]
    · have hd : b.im - a.im ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
      have hzout : z.re ≤ 0 ∨ 1 ≤ z.re := by
        by_contra hn
        push Not at hn
        have he : (z.re : ℂ) = z := by apply Complex.ext <;> simp [hzi]
        have hh := h z.re ⟨hn.1, hn.2⟩ (he.symm ▸ hz)
        exact hab (hh.1.trans hh.2.symm)
      let k : ℝ := (b.re-a.re)/(b.im-a.im)
      refine ⟨1 / (|k|+1), by positivity, ?_⟩
      intro s hs t ht hw
      obtain ⟨q, hq, hwr, hwi⟩ := coords hw
      simp only [add_re, ofReal_re, mul_re, ofReal_im, I_re, I_im,
        mul_zero, zero_mul, sub_self, add_zero, add_im, mul_im, mul_one,
        zero_add] at hwr hwi
      have hline : s = z.re + k*t := by
        dsimp [k]
        have hh : (s-z.re)*(b.im-a.im) = t*(b.re-a.re) := by
          rw [hwr, hzr, hwi]
          linear_combination -(b.re-a.re) * (hzim.symm.trans hzi)
        have hh' := (eq_div_iff hd).mpr hh
        simp only [div_eq_mul_inv] at hh' ⊢
        nlinarith only [hh']
      have he : 0 < |k|+1 := by positivity
      have ht' : t * (|k|+1) < min s (1-s) := (lt_div_iff₀ he).mp (by
        simpa [div_eq_mul_inv, mul_comm, mul_left_comm] using ht.2)
      have ht0 := ht.1
      have hks : k*t ≤ |k| * t := mul_le_mul_of_nonneg_right (le_abs_self k) ht0.le
      have hks' : -(|k| * t) ≤ k*t := by
        nlinarith [neg_abs_le k]
      rcases hzout with hzout | hzout
      · nlinarith [min_le_left s (1-s)]
      · nlinarith [min_le_right s (1-s)]
  · have hc : IsCompact (segment ℝ a b) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    obtain ⟨z, hzmem, hmin⟩ := hc.exists_isMinOn (by exact ⟨a, left_mem_segment ℝ a b⟩)
      (f := fun z : ℂ => |z.im|) (by fun_prop)
    have hp : 0 < |z.im| := abs_pos.mpr (by
      intro he
      exact hz ⟨z, hzmem, he⟩)
    refine ⟨|z.im|, hp, ?_⟩
    intro s hs t ht hw
    have hm : |z.im| ≤ |((s : ℂ)+t*I).im| := hmin hw
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, I_re,
      mul_one, mul_zero, add_zero, zero_add, abs_of_pos ht.1] at hm
    have hsmall : min s (1-s) ≤ 1 := (min_le_left _ _).trans hs.2.le
    have := mul_le_mul_of_nonneg_left hsmall hp.le
    nlinarith [ht.2]

theorem map_seg {a b z A D : ℂ} (hz : z ∈ segment ℝ a b) :
    (z-A)/D ∈ segment ℝ ((a-A)/D) ((b-A)/D) := by
  rw [segment_eq_image] at hz ⊢
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r, hr, ?_⟩
  simp only [Complex.real_smul, ofReal_sub, ofReal_one]
  ring

theorem unmap_seg {a b z A D : ℂ} (hD : D ≠ 0)
    (hz : z ∈ segment ℝ ((a-A)/D) ((b-A)/D)) :
    A+z*D ∈ segment ℝ a b := by
  rw [segment_eq_image] at hz ⊢
  obtain ⟨r, hr, rfl⟩ := hz
  refine ⟨r, hr, ?_⟩
  simp only [Complex.real_smul, ofReal_sub, ofReal_one]
  field_simp [hD]
  <;> ring

end CodexW47512

/-- A thin open triangle on the left of an edge misses the drawing. -/
theorem exists_left_strip [Finite α] {G : SimpleGraph α} {pos : α → ℂ} (h : IsPlaneDrawing G pos)
    {u v : α} (huv : G.Adj u v) :
    ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      pos u + (s + t * I) * (pos v - pos u) ∉ drawSet G pos := by
  classical
  let q : α → ℂ := fun w => (pos w-pos u)/(pos v-pos u)
  have hd : pos v-pos u ≠ 0 := sub_ne_zero.mpr (fun he => huv.ne (h.inj he).symm)
  have qu : q u = 0 := by simp [q]
  have qv : q v = 1 := by simp [q, hd]
  have hp (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      pos u + (s : ℂ)*(pos v-pos u) ∈ segment ℝ (pos u) (pos v) := by
    rw [segment_eq_image']
    exact ⟨s, ⟨hs.1.le, hs.2.le⟩, by simp [Complex.real_smul]⟩
  have hn (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      pos u + (s : ℂ)*(pos v-pos u) ≠ pos u ∧
      pos u + (s : ℂ)*(pos v-pos u) ≠ pos v := by
    constructor
    · intro he
      have he' : (s : ℂ)*(pos v-pos u) = 0 := by linear_combination he
      have := (mul_eq_zero.mp he').resolve_right hd
      exact (ne_of_gt hs.1) (Complex.ofReal_eq_zero.mp this)
    · intro he
      have he' : ((s : ℂ)-1)*(pos v-pos u) = 0 := by linear_combination he
      have := (mul_eq_zero.mp he').resolve_right hd
      have : s = 1 := by exact_mod_cast (sub_eq_zero.mp this)
      linarith [hs.2]
  have each (a b : α) (hab : a = b ∨ G.Adj a b) :
      ∃ ε > 0, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
        (s : ℂ)+t*I ∉ segment ℝ (q a) (q b) := by
    apply CodexW47512.strip_segment
    intro s hs hm
    have hm' := CodexW47512.unmap_seg hd hm
    change pos u + (s : ℂ)*(pos v-pos u) ∈ segment ℝ (pos a) (pos b) at hm'
    rcases hab with rfl | hab
    · have he : pos u + (s : ℂ)*(pos v-pos u) = pos a := by simpa using hm'
      have hv := h.vert huv (he ▸ hp s hs)
      rcases hv with rfl | rfl
      · exact False.elim ((hn s hs).1 he)
      · exact False.elim ((hn s hs).2 he)
    · by_cases he : s(u,v) = s(a,b)
      · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all
      · obtain ⟨w, hw, hwuv, _⟩ := h.edge huv hab he _ (hp s hs) hm'
        rcases hwuv with rfl | rfl
        · exact False.elim ((hn s hs).1 hw)
        · exact False.elim ((hn s hs).2 hw)
  have ev (a b : α) : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      a = b ∨ G.Adj a b → ∀ s ∈ Ioo (0 : ℝ) 1,
      ∀ t ∈ Ioo (0 : ℝ) (ε * min s (1-s)),
        (s : ℂ)+t*I ∉ segment ℝ (q a) (q b) := by
    by_cases hab : a = b ∨ G.Adj a b
    · obtain ⟨δ, hδ, hh⟩ := each a b hab
      filter_upwards [eventually_lt_nhds hδ |>.filter_mono nhdsWithin_le_nhds] with ε hε
      intro _ s hs t ht
      apply hh s hs t
      exact ⟨ht.1, ht.2.trans_le (mul_le_mul_of_nonneg_right hε.le
        (le_min hs.1.le (sub_nonneg.mpr hs.2.le)))⟩
    · exact Filter.Eventually.of_forall (fun _ hh => (hab hh).elim)
  have evall := Filter.eventually_all.mpr (fun a => Filter.eventually_all.mpr (ev a))
  have evpos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  obtain ⟨ε, hε, hh⟩ := (evpos.and evall).exists
  refine ⟨ε, hε, ?_⟩
  intro s hs t ht hm
  have hmap : ((pos u + (s + t*I)*(pos v-pos u))-pos u)/(pos v-pos u) =
      (s : ℂ)+t*I := by field_simp [hd]; ring
  rcases hm with ⟨w, hw⟩ | hm
  · apply hh w w (Or.inl rfl) s hs t ht
    rw [segment_same, mem_singleton_iff]
    dsimp [q]
    rw [hw, hmap]
  · obtain ⟨a, hm⟩ := mem_iUnion.mp hm
    obtain ⟨b, hm⟩ := mem_iUnion.mp hm
    obtain ⟨hab, hm⟩ := mem_iUnion.mp hm
    exact (hh a b (Or.inr hab) s hs t ht) (hmap ▸ CodexW47512.map_seg hm)


theorem exists_leftPt_mem [Finite α] {G : SimpleGraph α} {pos : α → ℂ} (h : IsPlaneDrawing G pos)
    {u v : α} (huv : G.Adj u v) :
    ∃ ε > 0, ∀ t ∈ Ioo (0 : ℝ) ε, leftPt pos u v t ∈ leftFace G pos u v := by
  classical
  obtain ⟨δ, hδ, hstrip⟩ := exists_left_strip h huv
  have hex : ∃ ε > 0, ∀ t ∈ Ioc (0 : ℝ) ε, leftPt pos u v t ∉ drawSet G pos := by
    refine ⟨δ / 4, by positivity, ?_⟩
    intro t ht
    have ht' : t ∈ Ioo (0 : ℝ) (δ * min (1 / 2 : ℝ) (1 - 1 / 2)) := by
      constructor
      · exact ht.1
      · norm_num
        linarith [ht.2]
    have hs := hstrip (1 / 2) (by norm_num) t ht'
    convert hs using 1 <;> unfold leftPt <;> push_cast <;> ring
  have hT : 0 < leftT G pos u v ∧
      ∀ t ∈ Ioc (0 : ℝ) (leftT G pos u v), leftPt pos u v t ∉ drawSet G pos := by
    simpa only [leftT, dif_pos hex] using Classical.choose_spec hex
  refine ⟨leftT G pos u v, hT.1, ?_⟩
  intro t ht
  have hc : Continuous (leftPt pos u v) := by
    unfold leftPt
    fun_prop
  have hp : IsPreconnected (leftPt pos u v '' Ioc (0 : ℝ) (leftT G pos u v)) :=
    isPreconnected_Ioc.image _ hc.continuousOn
  apply hp.subset_connectedComponentIn
    (x := leftPt pos u v (leftT G pos u v))
    (F := (drawSet G pos)ᶜ)
    ⟨leftT G pos u v, ⟨hT.1, le_rfl⟩, rfl⟩
    (by
      rintro z ⟨s, hs, rfl⟩
      exact hT.2 s hs)
  exact ⟨t, ⟨ht.1, ht.2.le⟩, rfl⟩

theorem one_le_nFaces [Finite α] {G : SimpleGraph α} {pos : α → ℂ} {u v : α} (huv : G.Adj u v) :
    1 ≤ nFaces G pos := by
  letI : Finite G.Dart := Finite.of_injective SimpleGraph.Dart.toProd
    SimpleGraph.Dart.toProd_injective
  unfold nFaces
  apply (Set.ncard_pos (Set.finite_range _)).2
  exact ⟨leftFace G pos u v, ⟨⟨(u, v), huv⟩, rfl⟩⟩

/-- Faces shrink when edges are added. -/
theorem leftFace_subset [Finite α] {G H H' : SimpleGraph α} {pos : α → ℂ} (h : IsPlaneDrawing G pos)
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
  exact connectedComponentIn_mono _ (fun z hz hzH => hz (hd hzH))

/-- The midpoint of an edge of `G` that is not an edge of `H` is off the drawing of `H`. -/
theorem mid_not_mem_drawSet {G H : SimpleGraph α} {pos : α → ℂ} (h : IsPlaneDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) :
    (pos u + pos v) / 2 ∉ drawSet H pos := by
  have hne : pos u ≠ pos v := fun he => huv.ne (h.inj he)
  have hm : (pos u + pos v) / 2 ∈ segment ℝ (pos u) (pos v) := by
    convert midpoint_mem_segment (𝕜 := ℝ) (pos u) (pos v) using 1 <;>
      simp [midpoint_eq_smul_add, Complex.real_smul, div_eq_mul_inv, mul_comm, add_mul]
  have hmu : (pos u + pos v) / 2 ≠ pos u := by
    intro he
    apply hne
    linear_combination -2 * he
  have hmv : (pos u + pos v) / 2 ≠ pos v := by
    intro he
    apply hne
    linear_combination 2 * he
  have hnv : ∀ w, (pos u + pos v) / 2 ≠ pos w := by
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

/-- The two faces on either side of a new edge lie in the old face of its midpoint. -/
theorem leftFace_new_subset [Finite α] {G H : SimpleGraph α} {pos : α → ℂ} (h : IsPlaneDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) :
    leftFace (H ⊔ SimpleGraph.edge u v) pos u v ⊆
        connectedComponentIn (drawSet H pos)ᶜ ((pos u + pos v) / 2) ∧
      leftFace (H ⊔ SimpleGraph.edge u v) pos v u ⊆
        connectedComponentIn (drawSet H pos)ᶜ ((pos u + pos v) / 2) := by
  let K := H ⊔ SimpleGraph.edge u v
  have hHK : H ≤ K := le_sup_left
  have hKG : K ≤ G := sup_le hHG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
  have hK : IsPlaneDrawing K pos := h.mono hKG
  have hdraw : drawSet H pos ⊆ drawSet K pos := by
    simp only [drawSet, Set.subset_def, mem_union, mem_iUnion]
    rintro z (hz | ⟨a, b, hab, hz⟩)
    · exact Or.inl hz
    · exact Or.inr ⟨a, b, hHK hab, hz⟩
  have hside : ∀ a b, K.Adj a b → (pos a + pos b) / 2 ∉ drawSet H pos →
      leftFace K pos a b ⊆
        connectedComponentIn (drawSet H pos)ᶜ ((pos a + pos b) / 2) := by
    intro a b hab hm
    have hsub : leftFace K pos a b ⊆ (drawSet H pos)ᶜ := by
      intro z hz hzH
      exact connectedComponentIn_subset _ _ hz (hdraw hzH)
    obtain ⟨ε, hε, ht⟩ := exists_leftPt_mem hK hab
    have hc : Continuous (leftPt pos a b) := by
      unfold leftPt
      fun_prop
    have hzero : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) ε) := by
      rw [closure_Ioo hε.ne]
      exact ⟨le_rfl, hε.le⟩
    have hmid : (pos a + pos b) / 2 ∈ closure (leftFace K pos a b) := by
      have hi : leftPt pos a b '' Ioo (0 : ℝ) ε ⊆ leftFace K pos a b := by
        rintro z ⟨t, ht', rfl⟩
        exact ht t ht'
      have hz := closure_mono hi (mem_closure_image hc.continuousAt hzero)
      simpa only [leftPt, Complex.ofReal_zero, zero_mul, add_zero] using hz
    have hp : IsPreconnected (insert ((pos a + pos b) / 2) (leftFace K pos a b)) := by
      apply (isPreconnected_connectedComponentIn (F := (drawSet K pos)ᶜ)
        (x := leftPt pos a b (leftT K pos a b))).subset_closure
      · exact subset_insert _ _
      · exact insert_subset hmid subset_closure
    exact (subset_insert _ _).trans
      (hp.subset_connectedComponentIn (mem_insert _ _)
        (insert_subset hm hsub))
  have huvK : K.Adj u v := by
    apply (show SimpleGraph.edge u v ≤ K from le_sup_right)
    exact (SimpleGraph.edge_adj u v u v).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩
  have hm := mid_not_mem_drawSet h hHG huv hn
  constructor
  · exact hside u v huvK hm
  · simpa only [add_comm (pos v) (pos u)] using
      hside v u huvK.symm (by simpa only [add_comm (pos v) (pos u)] using hm)

/-- A new edge between two vertices already joined in `H` has different faces on its two sides
(the cycle it closes winds once around one side). -/
theorem leftFace_ne_of_reachable [Finite α] {G H : SimpleGraph α} {pos : α → ℂ}
    (h : IsPlaneDrawing G pos) (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v)
    (hr : H.Reachable u v) :
    leftFace (H ⊔ SimpleGraph.edge u v) pos u v ≠ leftFace (H ⊔ SimpleGraph.edge u v) pos v u := by
  classical
  let K := H ⊔ SimpleGraph.edge u v
  have hedge : SimpleGraph.edge u v ≤ G := by
    intro a b hab
    rcases ((SimpleGraph.edge_adj u v a b).mp hab).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact huv
    · exact huv.symm
  have hKG : K ≤ G := sup_le hHG hedge
  have hK : IsPlaneDrawing K pos := h.mono hKG
  have hk : K.Adj u v := Or.inr ((SimpleGraph.edge_adj u v u v).mpr
    ⟨Or.inl ⟨rfl, rfl⟩, huv.ne⟩)
  let p : H.Walk u v := hr.some
  let L : List (ℂ × ℂ) := p.darts.map fun d => (pos d.fst, pos d.snd)
  let E : List (ℂ × ℂ) := L ++ [(pos v, pos u)]
  have hchain : IsClosedChain E := by
    have hp : (p.darts.map (·.snd) ++ [u]).Perm (p.darts.map (·.fst) ++ [v]) := by
      rw [p.map_fst_darts_append, ← p.cons_map_snd_darts]
      exact List.perm_append_comm
    simpa [IsClosedChain, E, L, List.map_append, List.map_map, Function.comp_def]
      using hp.map pos
  have hL : edgeUnion L ⊆ drawSet H pos := by
    intro z hz
    simp only [edgeUnion, Set.mem_iUnion] at hz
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
  have hE : edgeUnion E ⊆ drawSet K pos := by
    intro z hz
    simp only [edgeUnion, Set.mem_iUnion] at hz
    rcases hz with ⟨e, he, hz⟩
    rcases List.mem_append.mp he with he | he
    · exact hdraw (hL (Set.mem_iUnion.mpr ⟨e, Set.mem_iUnion.mpr ⟨he, hz⟩⟩))
    · have heq : e = (pos v, pos u) := List.mem_singleton.mp he
      subst e
      exact Or.inr (Set.mem_iUnion.mpr ⟨v, Set.mem_iUnion.mpr
        ⟨u, Set.mem_iUnion.mpr ⟨hk.symm, hz⟩⟩⟩)
  have hmid : (pos v + pos u) / 2 ∉ edgeUnion (L ++ []) := by
    simpa only [List.append_nil, add_comm] using
      (fun hz => mid_not_mem_drawSet h hHG huv hn (hL hz))
  obtain ⟨ε, hε, hjump⟩ := windSum_jump L []
    (a := pos v) (b := pos u) (fun he => huv.ne (h.inj he).symm) hmid
  obtain ⟨δ, hδ, hleft⟩ := exists_leftPt_mem hK hk
  obtain ⟨η, hη, hright⟩ := exists_leftPt_mem hK hk.symm
  obtain ⟨t, ht0, ht⟩ := exists_between (lt_min hε (lt_min hδ hη))
  have htε : t < ε := lt_of_lt_of_le ht (min_le_left _ _)
  have htδ : t < δ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_left _ _))
  have htη : t < η := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (min_le_right _ _))
  intro heq
  have hdis : Disjoint (leftFace K pos u v) (edgeUnion E) := by
    apply Set.disjoint_left.mpr
    intro z hz hzE
    exact (connectedComponentIn_subset _ _ hz) (hE hzE)
  have hequal := windSum_eq_of_isPreconnected hchain
    (S := leftFace K pos u v) isPreconnected_connectedComponentIn hdis
    (x := leftPt pos v u t) (y := leftPt pos u v t)
    (by rw [heq]; exact hright t ⟨ht0, htη⟩) (hleft t ⟨ht0, htδ⟩)
  apply hjump t ⟨ht0, htε⟩
  convert hequal using 1 <;> dsimp [E, leftPt] <;> congr 1 <;> ring

namespace CodexW49625

theorem face_nonempty [Finite α] {G : SimpleGraph α} {pos : α → ℂ}
    (h : IsPlaneDrawing G pos) {u v : α} (huv : G.Adj u v) :
    (leftFace G pos u v).Nonempty := by
  obtain ⟨ε, hε, ht⟩ := exists_leftPt_mem h huv
  exact ⟨leftPt pos u v (ε / 2), ht (ε / 2) ⟨by linarith, by linarith⟩⟩

theorem component_eq {S : Set ℂ} {x y z : ℂ}
    (hx : z ∈ connectedComponentIn S x) (hy : z ∈ connectedComponentIn S y) :
    connectedComponentIn S x = connectedComponentIn S y :=
  (connectedComponentIn_eq hx).trans (connectedComponentIn_eq hy).symm

end CodexW49625

theorem nFaces_add_edge [Finite α] {G H : SimpleGraph α} {pos : α → ℂ} (h : IsPlaneDrawing G pos)
    (hHG : H ≤ G) {u v : α} (huv : G.Adj u v) (hn : ¬ H.Adj u v) (hr : H.Reachable u v) :
    nFaces H pos + 1 ≤ nFaces (H ⊔ SimpleGraph.edge u v) pos := by
  classical
  letI : Fintype α := Fintype.ofFinite α
  let K := H ⊔ SimpleGraph.edge u v
  have hHK : H ≤ K := le_sup_left
  have hKG : K ≤ G := sup_le hHG ((SimpleGraph.edge_le_iff G).mpr (Or.inr huv))
  have hK : IsPlaneDrawing K pos := h.mono hKG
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
    CodexW49625.face_nonempty hK (hHK (d R).adj)
  have hfinj : Function.Injective f := by
    intro R S heq
    obtain ⟨z, hz⟩ := hfne R
    have hzR : z ∈ R.val := hfsub R hz
    have hzS : z ∈ S.val := hfsub S (by simpa only [heq] using hz)
    apply Subtype.ext
    rw [← hd R] at hzR
    rw [← hd S] at hzS
    rw [← hd R, ← hd S]
    exact CodexW49625.component_eq hzR hzS
  let a : B := ⟨leftFace K pos u v, ⟨⟨(u, v), huvK⟩, rfl⟩⟩
  let b : B := ⟨leftFace K pos v u, ⟨⟨(v, u), huvK.symm⟩, rfl⟩⟩
  have hab : a ≠ b := by
    intro heq
    exact leftFace_ne_of_reachable h hHG huv hn hr (congrArg Subtype.val heq)
  let C := connectedComponentIn (drawSet H pos)ᶜ ((pos u + pos v) / 2)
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
      exact CodexW49625.component_eq hzR hzC
    have hSC : S.val = C := by
      obtain ⟨z, hz⟩ := hfne S
      have hzS := hfsub S hz
      have hzC : z ∈ C := hbc (by simpa only [hS] using hz)
      rw [← hd S] at hzS ⊢
      exact CodexW49625.component_eq hzS hzC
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
    [DecidableRel H.Adj] {pos : α → ℂ} (h : IsPlaneDrawing G pos) (hHG : H ≤ G) (hH : H.Connected) :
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

/-- **Euler's bound** for a connected straight-line plane drawing: `E + 2 ≤ V + F`, where `F` counts the
faces next to an edge. -/
theorem euler_lower [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj] {pos : α → ℂ}
    (h : IsPlaneDrawing G pos) (hc : G.Connected) (h2 : 2 ≤ Fintype.card α) :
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

/-- The direction of the edge from `v` to `w`. -/
noncomputable def ang (pos : α → ℂ) (v w : α) : ℝ := arg (pos w - pos v)

/-- The clockwise turn at `v` from the edge towards `u` to the edge towards `w`, in `(0, 2π]`. -/
noncomputable def gap (pos : α → ℂ) (v u w : α) : ℝ :=
  toIocMod Real.two_pi_pos 0 (ang pos v u - ang pos v w)

open Classical in
/-- The first neighbour of `v` clockwise after `u` (`u` itself when it is the only neighbour). -/
noncomputable def nextNb [Fintype α] (G : SimpleGraph α) (pos : α → ℂ) (v u : α) : α :=
  if h : (Finset.univ.filter (G.Adj v)).Nonempty then
    Classical.choose ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) h)
  else u

theorem nextNb_adj [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} {v u : α} (h : G.Adj v u) :
    G.Adj v (nextNb G pos v u) := by
  classical
  have hn : (Finset.univ.filter (G.Adj v)).Nonempty := ⟨u, by simp [h]⟩
  rw [nextNb, dif_pos hn]
  exact (Finset.mem_filter.mp
    (Classical.choose_spec
      ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) hn)).1).2

theorem gap_nextNb_le [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} {v u w : α} (h : G.Adj v u)
    (hw : G.Adj v w) : gap pos v u (nextNb G pos v u) ≤ gap pos v u w := by
  classical
  have hn : (Finset.univ.filter (G.Adj v)).Nonempty :=
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, h⟩⟩
  rw [nextNb, dif_pos hn]
  exact (Classical.choose_spec
    ((Finset.univ.filter (G.Adj v)).exists_min_image (gap pos v u) hn)).2 w
    (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)

/-- Two different edges at a vertex leave it in different directions. -/
theorem ang_ne {G : SimpleGraph α} {pos : α → ℂ} (hd : IsPlaneDrawing G pos) {v u w : α}
    (hu : G.Adj v u) (hw : G.Adj v w) (hne : u ≠ w) : ang pos v u ≠ ang pos v w := by
  intro heq
  have close_eq : ∀ {a b : α}, G.Adj v a → G.Adj v b →
      ang pos v a = ang pos v b → ‖pos a - pos v‖ ≤ ‖pos b - pos v‖ → a = b := by
    intro a b ha hb hab hnorm
    have hza : pos a - pos v ≠ 0 := by
      intro hz
      exact ha.ne (hd.inj (sub_eq_zero.mp hz)).symm
    have hzb : pos b - pos v ≠ 0 := by
      intro hz
      exact hb.ne (hd.inj (sub_eq_zero.mp hz)).symm
    have hbpos : 0 < ‖pos b - pos v‖ := norm_pos_iff.mpr hzb
    have hscale := (Complex.arg_eq_arg_iff hzb hza).mp hab.symm
    have hseg : pos a ∈ segment ℝ (pos v) (pos b) := by
      rw [segment_eq_image']
      refine ⟨‖pos a - pos v‖ / ‖pos b - pos v‖,
        ⟨div_nonneg (norm_nonneg _) (norm_nonneg _), (div_le_one hbpos).mpr hnorm⟩, ?_⟩
      have hs : (‖pos a - pos v‖ / ‖pos b - pos v‖) • (pos b - pos v) =
          pos a - pos v := by
        simpa only [Complex.real_smul, Complex.ofReal_div] using hscale
      dsimp only
      rw [hs]
      abel
    rcases hd.vert hb hseg with hav | hab'
    · exact (ha.ne hav.symm).elim
    · exact hab'
  rcases le_total ‖pos u - pos v‖ ‖pos w - pos v‖ with hle | hle
  · exact hne (close_eq hu hw heq hle)
  · exact hne (close_eq hw hu heq.symm hle).symm

theorem nextNb_eq_self [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} (hd : IsPlaneDrawing G pos)
    {v u : α} (h : G.Adj v u) (he : nextNb G pos v u = u) : ∀ w, G.Adj v w → w = u := by
  intro w hw
  by_contra hwu
  have hne := ang_ne hd h hw (Ne.symm hwu)
  have hmin := gap_nextNb_le (pos := pos) h hw
  rw [he] at hmin
  have hself : gap pos v u u = 2 * Real.pi := by
    simp only [gap, sub_self, toIocMod_apply_left, zero_add]
  rw [hself] at hmin
  have hu₁ := Complex.neg_pi_lt_arg (pos u - pos v)
  have hu₂ := Complex.arg_le_pi (pos u - pos v)
  have hw₁ := Complex.neg_pi_lt_arg (pos w - pos v)
  have hw₂ := Complex.arg_le_pi (pos w - pos v)
  change -Real.pi < ang pos v u at hu₁
  change ang pos v u ≤ Real.pi at hu₂
  change -Real.pi < ang pos v w at hw₁
  change ang pos v w ≤ Real.pi at hw₂
  have hlt : gap pos v u w < 2 * Real.pi := by
    unfold gap
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · rw [← toIocMod_add_right Real.two_pi_pos 0 (ang pos v u - ang pos v w)]
      rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
      linarith
    · rw [(toIocMod_eq_self Real.two_pi_pos).2 ⟨by linarith, by linarith⟩]
      linarith
  exact (not_lt_of_ge hmin) hlt

/-- The next dart along the face on the left: `(u, v) ↦ (v, w)` with `w` the first neighbour of `v`
clockwise after `u`. -/
noncomputable def phi [Fintype α] (G : SimpleGraph α) (pos : α → ℂ) (d : G.Dart) : G.Dart :=
  ⟨(d.snd, nextNb G pos d.snd d.fst), nextNb_adj d.adj.symm⟩

/-- The open sector at `c` of radius `ρ` swept counterclockwise from direction `θ` through the angle `γ`. -/
def sector (c : ℂ) (ρ θ γ : ℝ) : Set ℂ :=
  {z | ∃ r ∈ Ioo (0 : ℝ) ρ, ∃ β ∈ Ioo (0 : ℝ) γ, z = c + r * exp ((θ + β : ℝ) * I)}

theorem isPreconnected_sector (c : ℂ) (ρ θ γ : ℝ) : IsPreconnected (sector c ρ θ γ) := by
  let f : ℝ × ℝ → ℂ := fun p => c + p.1 * exp ((θ + p.2 : ℝ) * I)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have hs : sector c ρ θ γ = f '' (Ioo (0 : ℝ) ρ ×ˢ Ioo (0 : ℝ) γ) := by
    ext z
    constructor
    · rintro ⟨r, hr, β, hβ, hz⟩
      exact ⟨(r, β), ⟨hr, hβ⟩, hz.symm⟩
    · rintro ⟨⟨r, β⟩, ⟨hr, hβ⟩, hz⟩
      exact ⟨r, hr, β, hβ, hz.symm⟩
  rw [hs]
  exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image f hf.continuousOn

namespace CodexW14260

theorem angle_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → ℂ}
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

theorem ray_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → ℂ}
    {v u x : α} (h : G.Adj v u) (hx : G.Adj v x)
    {r β t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hb : 0 < β) (hbg : β < gap pos v u (nextNb G pos v u)) :
    (r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) ≠
      (t : ℂ) * (pos x - pos v) := by
  intro he
  have ha := congrArg Complex.arg he
  rw [Complex.arg_real_mul _ hr, Complex.arg_real_mul _ ht] at ha
  apply CodexW14260.angle_exclusion h hx hb hbg
  have hh := Complex.norm_mul_exp_arg_mul_I
    (exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I))
  rw [Complex.norm_exp_ofReal_mul_I, ofReal_one, one_mul, ha] at hh
  exact hh.symm

theorem segment_exclusion [Fintype α] {G : SimpleGraph α} {pos : α → ℂ}
    {v u x : α} (h : G.Adj v u) (hx : G.Adj v x)
    {r β : ℝ} (hr : 0 < r)
    (hb : 0 < β) (hbg : β < gap pos v u (nextNb G pos v u)) :
    pos v + (r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) ∉
      segment ℝ (pos v) (pos x) := by
  rw [segment_eq_image']
  rintro ⟨t, ht, he⟩
  have he' : (r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) =
      (t : ℂ) * (pos x - pos v) := by
    simpa only [Complex.real_smul, add_right_inj] using he.symm
  have ht' : 0 < t := by
    rcases ht.1.eq_or_lt with hz | hz
    · subst t
      simp only [ofReal_zero, zero_mul] at he'
      exact False.elim ((mul_ne_zero (ofReal_ne_zero.mpr (ne_of_gt hr))
        (Complex.exp_ne_zero _)) he')
    · exact hz
  exact CodexW14260.ray_exclusion h hx hr ht' hb hbg he'

end CodexW14260

/-- The sector at `v` between the edge towards the next neighbour `w` and the edge towards `u` misses the
drawing near `v`. -/
theorem exists_sector [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} (hd : IsPlaneDrawing G pos)
    {v u : α} (h : G.Adj v u) :
    ∃ ρ > 0, sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) ⊆
      (drawSet G pos)ᶜ := by
  classical
  have hv : ∀ᶠ z in 𝓝 (pos v), ∀ x : α, z = pos x → x = v := by
    rw [Filter.eventually_all]
    intro x
    by_cases hx : x = v
    · exact Filter.Eventually.of_forall (fun _ _ => hx)
    · filter_upwards [eventually_ne_nhds (hd.inj.ne (Ne.symm hx))] with z hz he
      exact (hz he).elim
  have he : ∀ᶠ z in 𝓝 (pos v), ∀ a b : α, G.Adj a b → a ≠ v → b ≠ v →
      z ∉ segment ℝ (pos a) (pos b) := by
    simp only [Filter.eventually_all]
    intro a b hab hav hbv
    have hc : IsCompact (segment ℝ (pos a) (pos b)) := by
      rw [segment_eq_image]
      exact isCompact_Icc.image (by fun_prop)
    apply hc.isClosed.isOpen_compl.mem_nhds
    intro hm
    rcases hd.vert hab hm with ha | hb
    · exact hav ha.symm
    · exact hbv hb.symm
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hv.and he)
  refine ⟨ρ, hρ, ?_⟩
  rintro z ⟨r, hr, β, hb, rfl⟩
  have hn : ‖(r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hr.1]
  have hzball : pos v + (r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) ∈
      Metric.ball (pos v) ρ := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hn]
    exact hr.2
  have hzv : pos v + (r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) ≠ pos v := by
    intro hh
    have hz : (r : ℂ) * exp (((ang pos v (nextNb G pos v u) + β : ℝ) : ℂ) * I) = 0 :=
      add_left_cancel (show pos v + _ = pos v + 0 by simpa using hh)
    have := hn
    rw [hz, norm_zero] at this
    linarith [hr.1]
  change _ ∉ drawSet G pos
  intro hz
  rcases hz with ⟨x, hx⟩ | hz
  · have hxv := (hball hzball).1 x hx.symm
    subst x
    exact hzv hx.symm
  · simp only [mem_iUnion] at hz
    obtain ⟨a, b, hab, hz⟩ := hz
    by_cases ha : a = v
    · subst a
      exact CodexW14260.segment_exclusion h hab hr.1 hb.1 hb.2 hz
    by_cases hb' : b = v
    · subst b
      rw [segment_symm] at hz
      exact CodexW14260.segment_exclusion h hab.symm hr.1 hb.1 hb.2 hz
    exact (hball hzball).2 a b hab ha hb' hz

/-- The thin left triangle of `u → v` reaches into the sector at `v`. -/
theorem strip_end_mem_sector [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} (hd : IsPlaneDrawing G pos)
    {u v : α} (h : G.Adj u v) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      pos u + (s + t * I) * (pos v - pos u) ∈
        sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) := by
  let w := nextNb G pos v u
  let γ := gap pos v u w
  let θ := ang pos v w
  have hγ : 0 < γ := left_lt_toIocMod Real.two_pi_pos 0 _
  have hn : 0 < ‖pos u - pos v‖ := by
    apply norm_pos_iff.mpr
    exact sub_ne_zero.mpr (fun he => h.ne (hd.inj he))
  have hc : ∀ᶠ a : ℝ in 𝓝 0, 0 < Real.cos a :=
    continuousAt_const.eventually_lt Real.continuous_cos.continuousAt (by simp)
  have he : ∀ᶠ a : ℝ in 𝓝 0, Real.sin a < ε * Real.cos a :=
    Real.continuous_sin.continuousAt.eventually_lt
      (continuousAt_const.mul Real.continuous_cos.continuousAt) (by simpa using hε)
  have haex : ∀ᶠ a : ℝ in 𝓝[>] 0,
      a ∈ Ioo 0 γ ∧ a < Real.pi ∧ 0 < Real.cos a ∧ Real.sin a < ε * Real.cos a := by
    filter_upwards [Ioo_mem_nhdsGT hγ, Ioo_mem_nhdsGT Real.pi_pos,
      hc.filter_mono nhdsWithin_le_nhds, he.filter_mono nhdsWithin_le_nhds]
      with a ha hp hc' he'
    exact ⟨ha, hp.2, hc', he'⟩
  obtain ⟨a, ha, hap, hac, hae⟩ := haex.exists
  have has : 0 < Real.sin a := Real.sin_pos_of_pos_of_lt_pi ha.1 hap
  obtain ⟨δ, hδ, hδb⟩ := exists_between
    (lt_min (by norm_num : (0 : ℝ) < 1 / 2) (div_pos hρ hn))
  have hδh : δ < 1 / 2 := lt_of_lt_of_le hδb (min_le_left _ _)
  have hδr : δ * ‖pos u - pos v‖ < ρ :=
    (lt_div_iff₀ hn).mp (lt_of_lt_of_le hδb (min_le_right _ _))
  have hdc : 0 < δ * Real.cos a := mul_pos hδ hac
  have hdc' : δ * Real.cos a < 1 / 2 :=
    lt_of_le_of_lt (mul_le_of_le_one_right hδ.le (Real.cos_le_one a)) hδh
  refine ⟨1 - δ * Real.cos a, ⟨by linarith, by linarith⟩,
    δ * Real.sin a, ⟨mul_pos hδ has, ?_⟩, ?_⟩
  · rw [min_eq_right (by linarith :
        1 - (1 - δ * Real.cos a) ≤ 1 - δ * Real.cos a)]
    nlinarith [mul_lt_mul_of_pos_left hae hδ]
  · have hm : exp ((γ : ℂ) * I) = exp (((ang pos v u - θ : ℝ) : ℂ) * I) := by
      dsimp [γ, gap, θ]
      rw [toIocMod]
      push_cast
      rw [exp_mul_I_periodic.sub_zsmul_eq]
    have hdirection : exp (((θ + γ : ℝ) : ℂ) * I) =
        exp ((arg (pos u - pos v) : ℂ) * I) := by
      rw [ofReal_add, add_mul, exp_add, hm, ← exp_add]
      congr 1
      dsimp [ang]
      push_cast
      ring
    have hturn : exp (((θ + (γ - a) : ℝ) : ℂ) * I) =
        exp ((arg (pos u - pos v) : ℂ) * I) *
          ((Real.cos a : ℂ) - (Real.sin a : ℂ) * I) := by
      have heq : (((θ + (γ - a) : ℝ) : ℂ) * I) =
          (((θ + γ : ℝ) : ℂ) * I) + ((-a : ℝ) : ℂ) * I := by
        push_cast
        ring
      rw [heq, exp_add, hdirection]
      congr 1
      rw [exp_mul_I]
      simp only [ofReal_neg, cos_neg, sin_neg, ← ofReal_cos, ← ofReal_sin,
        neg_mul, sub_eq_add_neg]
    refine ⟨δ * ‖pos u - pos v‖, ⟨mul_pos hδ hn, hδr⟩, γ - a,
      ⟨by linarith [ha.2], by linarith [ha.1]⟩, ?_⟩
    change pos u + ((1 - δ * Real.cos a : ℝ) + (δ * Real.sin a : ℝ) * I) *
      (pos v - pos u) = pos v + (δ * ‖pos u - pos v‖ : ℝ) *
        exp (((θ + (γ - a) : ℝ) : ℂ) * I)
    rw [hturn]
    simp only [ofReal_sub, ofReal_one, ofReal_mul]
    calc
      _ = pos v + (δ : ℂ) * (pos u - pos v) *
          ((Real.cos a : ℂ) - (Real.sin a : ℂ) * I) := by ring
      _ = pos v + (δ : ℂ) *
          ((‖pos u - pos v‖ : ℂ) * exp ((arg (pos u - pos v) : ℂ) * I)) *
          ((Real.cos a : ℂ) - (Real.sin a : ℂ) * I) := by
        rw [norm_mul_exp_arg_mul_I]
      _ = _ := by ring

/-- The thin left triangle of `v → w` (`w` the next neighbour after `u`) starts inside the sector at `v`. -/
theorem strip_start_mem_sector [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} (hd : IsPlaneDrawing G pos)
    {u v : α} (h : G.Adj u v) {ε ρ : ℝ} (hε : 0 < ε) (hρ : 0 < ρ) :
    ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
      pos v + (s + t * I) * (pos (nextNb G pos v u) - pos v) ∈
        sector (pos v) ρ (ang pos v (nextNb G pos v u)) (gap pos v u (nextNb G pos v u)) := by
  let w := nextNb G pos v u
  let γ := gap pos v u w
  let d := pos w - pos v
  have hγ : 0 < γ := left_lt_toIocMod Real.two_pi_pos 0 _
  have hd0 : d ≠ 0 := sub_ne_zero.mpr (hd.inj.ne (nextNb_adj h.symm).ne.symm)
  have hn : 0 < ‖d‖ := norm_pos_iff.mpr hd0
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
  obtain ⟨a, ha0, ha⟩ := exists_between
    (lt_min (show (0 : ℝ) < 1 / 2 by norm_num) (div_pos hρ hn))
  have ha2 : a < 1 / 2 := (lt_min_iff.mp ha).1
  have har : a * ‖d‖ < ρ := (lt_div_iff₀ hn).mp (lt_min_iff.mp ha).2
  have hs0 : 0 < a * Real.cos b := mul_pos ha0 hbc
  have hs2 : a * Real.cos b < 1 / 2 :=
    lt_of_le_of_lt (by nlinarith [Real.cos_le_one b]) ha2
  have hst : a * Real.sin b < ε * (a * Real.cos b) := by
    nlinarith [mul_lt_mul_of_pos_left hbt ha0]
  refine ⟨a * Real.cos b, ⟨hs0, by linarith⟩,
    a * Real.sin b, ⟨mul_pos ha0 hbs, ?_⟩, ?_⟩
  · rw [min_eq_left (by linarith)]
    exact hst
  · change pos v + (((a * Real.cos b : ℝ) : ℂ) +
        ((a * Real.sin b : ℝ) : ℂ) * I) * d ∈ sector (pos v) ρ (arg d) γ
    refine ⟨a * ‖d‖, ⟨mul_pos ha0 hn, har⟩, b, ⟨hb0, hbg⟩, ?_⟩
    have he : exp (((arg d + b : ℝ) : ℂ) * I) =
        exp ((arg d : ℂ) * I) * exp ((b : ℂ) * I) := by
      rw [Complex.ofReal_add, add_mul, Complex.exp_add]
    rw [he]
    calc
      pos v + (((a * Real.cos b : ℝ) : ℂ) +
          ((a * Real.sin b : ℝ) : ℂ) * I) * d =
          pos v + (a : ℂ) * exp ((b : ℂ) * I) * d := by
            rw [Complex.exp_ofReal_mul_I]
            push_cast
            ring
      _ = pos v + ((a * ‖d‖ : ℝ) : ℂ) *
          (exp ((arg d : ℂ) * I) * exp ((b : ℂ) * I)) := by
            rw [Complex.ofReal_mul]
            conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I d]
            ring

namespace CodexW79723

def strip (a b : ℂ) (ε : ℝ) : Set ℂ :=
  {z | ∃ s ∈ Ioo (0 : ℝ) 1, ∃ t ∈ Ioo (0 : ℝ) (ε * min s (1 - s)),
    z = a + (s + t * I) * (b - a)}

theorem strip_preconnected (a b : ℂ) {ε : ℝ} (hε : 0 < ε) :
    IsPreconnected (strip a b ε) := by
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
  have heq : strip a b ε = (fun p : ℝ × ℝ => a + (p.1 + p.2 * I) * (b - a)) '' D := by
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
  exact hD.isPreconnected.image _ (by fun_prop)

theorem strip_subset_face [Finite α] {G : SimpleGraph α} {pos : α → ℂ}
    (hd : IsPlaneDrawing G pos) {u v : α} (huv : G.Adj u v) {ε : ℝ}
    (hε : 0 < ε) (hs : strip (pos u) (pos v) ε ⊆ (drawSet G pos)ᶜ) :
    strip (pos u) (pos v) ε ⊆ leftFace G pos u v := by
  obtain ⟨δ, hδ, hm⟩ := exists_leftPt_mem hd huv
  let t : ℝ := min δ (ε / 2) / 2
  have ht : 0 < t := by dsimp [t]; positivity
  have htδ : t < δ := by
    have := min_le_left δ (ε / 2)
    dsimp [t] at *
    linarith
  have htε : t < ε / 2 := by
    have := min_le_right δ (ε / 2)
    dsimp [t] at *
    linarith
  have hmstrip : leftPt pos u v t ∈ strip (pos u) (pos v) ε := by
    refine ⟨1 / 2, by norm_num, t, ⟨ht, ?_⟩, ?_⟩
    · norm_num
      linarith
    · unfold leftPt
      push_cast
      ring
  have hmf := hm t ⟨ht, htδ⟩
  have heq := connectedComponentIn_eq hmf
  change leftFace G pos u v = _ at heq
  rw [heq]
  exact (strip_preconnected (pos u) (pos v) hε).subset_connectedComponentIn hmstrip hs

end CodexW79723

/-- A dart and the next dart along the face see the same face on their left. -/
theorem leftFace_phi [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} (hd : IsPlaneDrawing G pos)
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
  have hT₁ : CodexW79723.strip (pos u) (pos v) ε₁ ⊆ leftFace G pos u v := by
    apply CodexW79723.strip_subset_face hd huv hε₁
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact hs₁ s hs t ht
  have hT₂ : CodexW79723.strip (pos v) (pos w) ε₂ ⊆ leftFace G pos v w := by
    apply CodexW79723.strip_subset_face hd hvw hε₂
    rintro z ⟨s, hs, t, ht, rfl⟩
    exact hs₂ s hs t ht
  obtain ⟨ρ, hρ, hS⟩ := exists_sector hd huv.symm
  obtain ⟨s₁, hs₁', t₁, ht₁, hx⟩ := strip_end_mem_sector hd huv hε₁ hρ
  obtain ⟨s₂, hs₂', t₂, ht₂, hy⟩ := strip_start_mem_sector hd huv hε₂ hρ
  have hxF : pos u + (s₁ + t₁ * I) * (pos v - pos u) ∈ leftFace G pos u v :=
    hT₁ ⟨s₁, hs₁', t₁, ht₁, rfl⟩
  have hyF : pos v + (s₂ + t₂ * I) * (pos w - pos v) ∈ leftFace G pos v w :=
    hT₂ ⟨s₂, hs₂', t₂, ht₂, rfl⟩
  have hxy := (isPreconnected_sector (pos v) ρ (ang pos v w) (gap pos v u w)).subset_connectedComponentIn hx hS hy
  change leftFace G pos v w = leftFace G pos u v
  exact (connectedComponentIn_eq hyF).trans
    ((connectedComponentIn_eq hxy).symm.trans (connectedComponentIn_eq hxF).symm)

theorem phi_phi_ne [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} (hd : IsPlaneDrawing G pos)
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

theorem phi_three_ne [Fintype α] {G : SimpleGraph α} {pos : α → ℂ} (ht : G.CliqueFree 3)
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

/-- Every face next to an edge is on the left of at least three darts. -/
theorem three_mul_nFaces_le [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → ℂ} (hd : IsPlaneDrawing G pos) (hc : G.Connected) (h3 : 3 ≤ Fintype.card α) :
    3 * nFaces G pos ≤ 2 * G.edgeFinset.card := by
  classical
  let f : G.Dart → Set ℂ := fun d => leftFace G pos d.fst d.snd
  have hne (d : G.Dart) : phi G pos d ≠ d := by
    intro he
    exact d.snd_ne_fst (congrArg (fun e : G.Dart => e.fst) he)
  have hr : (↑(Finset.univ.image f) : Set (Set ℂ)) = Set.range f := by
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

/-- Without triangles, every face next to an edge is on the left of at least four darts. -/
theorem four_mul_nFaces_le [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → ℂ} (hd : IsPlaneDrawing G pos) (hc : G.Connected) (h3 : 3 ≤ Fintype.card α)
    (ht : G.CliqueFree 3) : 4 * nFaces G pos ≤ 2 * G.edgeFinset.card := by
  classical
  let f : G.Dart → Set ℂ := fun d => leftFace G pos d.fst d.snd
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
    have hset : Set.range f = (↑(Finset.univ.image f) : Set (Set ℂ)) := by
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

/-- `E ≤ 3V − 6` for a connected straight-line plane drawing with at least three vertices. -/
theorem card_edgeFinset_le [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → ℂ} (hd : IsPlaneDrawing G pos) (hc : G.Connected) (h3 : 3 ≤ Fintype.card α) :
    G.edgeFinset.card + 6 ≤ 3 * Fintype.card α := by
  have he := euler_lower hd hc (by omega)
  have hf := three_mul_nFaces_le hd hc h3
  omega

/-- `E ≤ 2V − 4` for a connected triangle-free straight-line plane drawing with at least three vertices. -/
theorem card_edgeFinset_le_of_cliqueFree [Fintype α] [DecidableEq α] {G : SimpleGraph α}
    [DecidableRel G.Adj] {pos : α → ℂ} (hd : IsPlaneDrawing G pos) (hc : G.Connected)
    (h3 : 3 ≤ Fintype.card α) (ht : G.CliqueFree 3) :
    G.edgeFinset.card + 4 ≤ 2 * Fintype.card α := by
  have he := euler_lower hd hc (show 2 ≤ Fintype.card α by omega)
  have hf := four_mul_nFaces_le hd hc h3 ht
  omega

/-- A connected straight-line plane drawing with at least three vertices has a vertex of degree at most
five. -/
theorem exists_degree_le_five [Fintype α] [DecidableEq α] {G : SimpleGraph α} [DecidableRel G.Adj]
    {pos : α → ℂ} (hd : IsPlaneDrawing G pos) (hc : G.Connected) (h3 : 3 ≤ Fintype.card α) :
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

/-- `K₅` has no straight-line plane drawing. -/
theorem not_isPlaneDrawing_K5 (pos : Fin 5 → ℂ) : ¬ IsPlaneDrawing (⊤ : SimpleGraph (Fin 5)) pos := by
  intro hd
  have h := card_edgeFinset_le hd SimpleGraph.connected_top (by simp)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  simp only [Fintype.card_fin] at h
  norm_num [Nat.choose_two_right] at h

/-- `K₃,₃` has no straight-line plane drawing. -/
theorem not_isPlaneDrawing_K33 (pos : Fin 3 ⊕ Fin 3 → ℂ) :
    ¬ IsPlaneDrawing (completeBipartiteGraph (Fin 3) (Fin 3)) pos := by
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

/-- A triangle is drawn without crossings. -/
theorem isPlaneDrawing_triangle : IsPlaneDrawing (⊤ : SimpleGraph (Fin 3)) ![0, 1, I] := by
  constructor
  · intro u v h
    fin_cases u <;> fin_cases v <;> simp_all [Complex.ext_iff]
  · intro u v w huv hw
    rw [segment_eq_image] at hw
    rcases hw with ⟨t, ht, he⟩
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    fin_cases u <;> fin_cases v <;> fin_cases w <;>
      norm_num [SimpleGraph.top_adj] at * <;> aesop
  · intro u v u' v' huv huv' hne z hz hz'
    rw [segment_eq_image] at hz hz'
    rcases hz with ⟨t, ht, he⟩
    rcases hz' with ⟨s, hs, he'⟩
    have hr := congrArg Complex.re he
    have hi := congrArg Complex.im he
    have hr' := congrArg Complex.re he'
    have hi' := congrArg Complex.im he'
    fin_cases u <;> fin_cases v <;> fin_cases u' <;> fin_cases v' <;>
      norm_num [SimpleGraph.top_adj, Sym2.eq_iff] at *
    all_goals
      first
      | refine ⟨0, ?_, by decide, by decide⟩
      | refine ⟨1, ?_, by decide, by decide⟩
      | refine ⟨2, ?_, by decide, by decide⟩
    all_goals
      apply Complex.ext <;> norm_num [Matrix.cons_val_two] at * <;> linarith

example (pos : Fin 6 → ℂ) : ¬ IsPlaneDrawing (⊤ : SimpleGraph (Fin 6)) pos := by
  intro hd
  have h := card_edgeFinset_le hd SimpleGraph.connected_top (by simp)
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at h
  simp only [Fintype.card_fin] at h
  norm_num [Nat.choose_two_right] at h

end PlanarGraphs
