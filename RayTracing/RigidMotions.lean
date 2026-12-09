/-
Part of lean-ray-tracing (https://github.com/metavert-io/lean-ray-tracing).
MIT License © 2026 Metavert LLC.
If you use this library, please cite: Jon Radoff, lean-ray-tracing (2026), https://github.com/metavert-io/lean-ray-tracing.
-/
import Mathlib

/-!
# Rigid motions: mirrors, billiard unfolding, Rodrigues' formula, unit quaternions onto SO(3)

Built alongside the rays toolkit `Rays.lean` (for mo-171439). Only
`import Mathlib` is needed.

1. Mirrors in any real inner product space (`mirror n v = v - (2⟪v, n⟫/‖n‖²) n`, generalizing the planar
   reflection in a line): the law of reflection `inner_mirror_normal` (normal part flips) and
   `inner_mirror_tangent` (tangential part kept), `mirror_mirror`, `inner_mirror_mirror`, `norm_mirror`,
   `mirror_sub`, and `mirror_eq_reflection` (in `ℝ³` it is Mathlib's `(ℝ ∙ n)ᗮ.reflection`).
2. Billiard unfolding (`mirrorPt n c p`, the mirror image of a point in the plane `⟪n, ·⟫ = c`):
   `mirrorPt_mirrorPt`, `dist_mirrorPt`, `inner_mirrorPt` (other side, same distance), `mirrorPt_line` (the
   mirror image of the straight continuation through a mirror point is the reflected ray), `unfold_reflect`
   (an unfolded straight line is a reflected light path), Heron's shortest path `heron_le` / `heron_eq`, and
   `exists_mem_segment_mirror` (the unfolded segment crosses the mirror).
3. Rotations of `ℝ³` (`cross`, `rodrigues k θ v = cos θ v + sin θ (k × v) + (1 − cos θ)⟪k, v⟫ k`):
   `rodrigues_zero`, `rodrigues_axis`, `rodrigues_perp`, `inner_rodrigues` / `norm_rodrigues` (isometry),
   `rodrigues_add` (angles add), `hasDerivAt_rodrigues` (angular velocity `k`); the matrix form
   `rodriguesMat k θ = I + sin θ [k]ₓ + (1 − cos θ)[k]ₓ²` with `crossMat_mulVec`, `rodriguesMat_mulVec`,
   `rodriguesMat_mem_SO3`.
4. Unit quaternions onto `SO(3)` (`quatMat q`, the homogeneous rotation matrix of `q`; `pureQuat v`):
   `quat_conj_pure` (`q v q⋆ = quatMat q v`), `quatMat_mul` (a homomorphism), `quatMat_one`, `quatMat_neg`,
   `det_quatMat` (`= normSq q ^ 3`), `quatMat_mem_SO3`, `quatMat_axisAngle` (`cos(θ/2) + sin(θ/2) k` gives
   Rodrigues' rotation), and `quatMat_surjective`: every matrix of `Matrix.specialOrthogonalGroup (Fin 3) ℝ`
   is `quatMat q` for a unit quaternion `q`.
-/

namespace RigidMotions

open scoped RealInnerProductSpace

/-! ## Mirrors in a real inner product space -/

section Mirror

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The mirror image of a vector `v` in the hyperplane orthogonal to `n`:
`v - (2 ⟪v, n⟫ / ‖n‖²) • n` (the law of reflection off a mirror with normal `n`). -/
noncomputable def mirror (n v : E) : E := v - (2 * ⟪v, n⟫ / ‖n‖ ^ 2) • n

/-- The mirror image of a point `p` in the plane `{q | ⟪n, q⟫ = c}`. -/
noncomputable def mirrorPt (n : E) (c : ℝ) (p : E) : E := p - (2 * (⟪n, p⟫ - c) / ‖n‖ ^ 2) • n

/-- Reflection law, normal part: the normal component changes sign. -/
theorem inner_mirror_normal {n : E} (hn : n ≠ 0) (v : E) : ⟪mirror n v, n⟫ = -⟪v, n⟫ := by
  have h : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  unfold mirror
  rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Reflection law, tangential part: components along the mirror are kept. -/
theorem inner_mirror_tangent (n v : E) {w : E} (hw : ⟪w, n⟫ = 0) : ⟪mirror n v, w⟫ = ⟪v, w⟫ := by
  have h2 : ⟪n, w⟫ = 0 := by rw [real_inner_comm w n]; exact hw
  simp [mirror, inner_sub_left, real_inner_smul_left, h2]

theorem mirror_mirror {n : E} (hn : n ≠ 0) (v : E) : mirror n (mirror n v) = v := by
  have h1 := inner_mirror_normal hn v
  show mirror n v - (2 * ⟪mirror n v, n⟫ / ‖n‖ ^ 2) • n = v
  rw [h1]
  unfold mirror
  have h2 : (2 * ⟪v, n⟫ / ‖n‖ ^ 2) + (2 * -⟪v, n⟫ / ‖n‖ ^ 2) = 0 := by ring
  rw [sub_sub, ← add_smul, h2, zero_smul, sub_zero]

theorem inner_mirror_mirror {n : E} (hn : n ≠ 0) (u v : E) :
    ⟪mirror n u, mirror n v⟫ = ⟪u, v⟫ := by
  have h : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  unfold mirror
  simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  rw [real_inner_comm v n]
  field_simp
  ring

theorem norm_mirror {n : E} (hn : n ≠ 0) (v : E) : ‖mirror n v‖ = ‖v‖ := by
  have h := inner_mirror_mirror hn v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

theorem mirror_sub (n u v : E) : mirror n (u - v) = mirror n u - mirror n v := by
  unfold mirror
  rw [inner_sub_left, mul_sub, sub_div, sub_smul]
  abel

theorem mirrorPt_of_mem {n p : E} {c : ℝ} (hp : ⟪n, p⟫ = c) : mirrorPt n c p = p := by
  simp [mirrorPt, hp]

theorem mirrorPt_mirrorPt {n : E} (hn : n ≠ 0) (c : ℝ) (p : E) :
    mirrorPt n c (mirrorPt n c p) = p := by
  have h : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  have h1 : ⟪n, mirrorPt n c p⟫ - c = -(⟪n, p⟫ - c) := by
    unfold mirrorPt
    rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp
    ring
  show mirrorPt n c p - (2 * (⟪n, mirrorPt n c p⟫ - c) / ‖n‖ ^ 2) • n = p
  rw [h1]
  unfold mirrorPt
  have h2 : (2 * (⟪n, p⟫ - c) / ‖n‖ ^ 2) + (2 * -(⟪n, p⟫ - c) / ‖n‖ ^ 2) = 0 := by ring
  rw [sub_sub, ← add_smul, h2, zero_smul, sub_zero]

theorem mirrorPt_sub_mirrorPt (n : E) (c : ℝ) (p q : E) :
    mirrorPt n c p - mirrorPt n c q = mirror n (p - q) := by
  unfold mirrorPt mirror
  rw [inner_sub_left, real_inner_comm n p, real_inner_comm n q]
  have h2 : (2 * (⟪n, p⟫ - ⟪n, q⟫) / ‖n‖ ^ 2) =
      (2 * (⟪n, p⟫ - c) / ‖n‖ ^ 2) - (2 * (⟪n, q⟫ - c) / ‖n‖ ^ 2) := by ring
  rw [h2, sub_smul]
  abel

theorem dist_mirrorPt {n : E} (hn : n ≠ 0) (c : ℝ) (p q : E) :
    dist (mirrorPt n c p) (mirrorPt n c q) = dist p q := by
  rw [dist_eq_norm, dist_eq_norm, mirrorPt_sub_mirrorPt, norm_mirror hn]

/-- The mirror image lies on the other side of the plane, at the same distance. -/
theorem inner_mirrorPt {n : E} (hn : n ≠ 0) (c : ℝ) (p : E) :
    ⟪n, mirrorPt n c p⟫ - c = -(⟪n, p⟫ - c) := by
  have h : ‖n‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  unfold mirrorPt
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
  field_simp
  ring

/-- Unfolding a reflection: the mirror image of the straight continuation through a point `m` of
the mirror is the reflected ray. -/
theorem mirrorPt_line {n m : E} {c : ℝ} (hn : n ≠ 0) (hm : ⟪n, m⟫ = c) (s : ℝ) (v : E) :
    mirrorPt n c (m + s • v) = m + s • mirror n v := by
  unfold mirrorPt mirror
  rw [inner_add_right, real_inner_smul_right, hm, real_inner_comm n v, smul_sub, smul_smul]
  have h2 : 2 * (c + s * ⟪n, v⟫ - c) / ‖n‖ ^ 2 = s * (2 * ⟪n, v⟫ / ‖n‖ ^ 2) := by ring
  rw [h2]
  abel

theorem dist_mirrorPt_of_mem {n m : E} {c : ℝ} (hn : n ≠ 0) (hm : ⟪n, m⟫ = c) (p : E) :
    dist (mirrorPt n c p) m = dist p m := by
  have h := dist_mirrorPt hn c p m
  rwa [mirrorPt_of_mem hm] at h

/-- Heron's principle: a path from `A` to `B` via a point `m` of the mirror is at least as long as
the straight segment from `A` to the mirror image of `B`. -/
theorem heron_le {n m : E} {c : ℝ} (hn : n ≠ 0) (hm : ⟪n, m⟫ = c) (A B : E) :
    dist A (mirrorPt n c B) ≤ dist A m + dist m B := by
  calc dist A (mirrorPt n c B) ≤ dist A m + dist m (mirrorPt n c B) := dist_triangle _ _ _
    _ = dist A m + dist m B := by
      rw [dist_comm m (mirrorPt n c B), dist_mirrorPt_of_mem hn hm B, dist_comm B m]

/-- Equality in Heron's principle at the point where the unfolded segment crosses the mirror. -/
theorem heron_eq {n m : E} {c : ℝ} (hn : n ≠ 0) (hm : ⟪n, m⟫ = c) {A B : E}
    (hseg : m ∈ segment ℝ A (mirrorPt n c B)) : dist A m + dist m B = dist A (mirrorPt n c B) := by
  have h1 := dist_add_dist_of_mem_segment hseg
  have h2 : dist m B = dist m (mirrorPt n c B) := by
    rw [dist_comm m B, dist_comm m (mirrorPt n c B), dist_mirrorPt_of_mem hn hm B]
  rw [h2, h1]

/-- For `A`, `B` strictly on the same side of the mirror, the unfolded segment from `A` to the
mirror image of `B` crosses the mirror. -/
theorem exists_mem_segment_mirror {n A B : E} {c : ℝ} (hn : n ≠ 0) (hA : c < ⟪n, A⟫)
    (hB : c < ⟪n, B⟫) : ∃ m ∈ segment ℝ A (mirrorPt n c B), ⟪n, m⟫ = c := by
  have h1 : ⟪n, mirrorPt n c B⟫ - c = -(⟪n, B⟫ - c) := inner_mirrorPt hn c B
  let f : ℝ → ℝ := fun s => ⟪n, AffineMap.lineMap A (mirrorPt n c B) s⟫
  have hf : ContinuousOn f (Set.Icc 0 1) := by
    apply Continuous.continuousOn
    exact continuous_const.inner AffineMap.lineMap_continuous
  have hc : c ∈ Set.Icc (f 1) (f 0) := by
    simp only [f, AffineMap.lineMap_apply_zero, AffineMap.lineMap_apply_one, Set.mem_Icc]
    constructor <;> linarith
  obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hf hc
  refine ⟨AffineMap.lineMap A (mirrorPt n c B) s, ?_, hfs⟩
  rw [segment_eq_image_lineMap]
  exact ⟨s, hs, rfl⟩

/-- Unfolded straight line = reflected light path: if the mirror image of `B` lies on the
continuation of the ray from `A` through the mirror point `m`, then `B` lies on the reflected ray
from `m`. -/
theorem unfold_reflect {n m A B : E} {c : ℝ} (hn : n ≠ 0) (hm : ⟪n, m⟫ = c) {s : ℝ}
    (hline : mirrorPt n c B = m + s • (m - A)) : B = m + s • mirror n (m - A) := by
  have h := congrArg (mirrorPt n c) hline
  rw [mirrorPt_mirrorPt hn, mirrorPt_line hn hm] at h
  exact h

end Mirror

/-! ## Rotations of `ℝ³`: Rodrigues' formula -/

/-- Euclidean three-space. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The link to Mathlib's orthogonal reflections. -/
theorem mirror_eq_reflection {n : E3} (hn : n ≠ 0) (v : E3) :
    mirror n v = (ℝ ∙ n)ᗮ.reflection v := by
  rw [Submodule.reflection_apply, Submodule.starProjection_orthogonal_val,
    Submodule.starProjection_singleton, RCLike.ofReal_real_eq_id, id_eq, two_smul]
  unfold mirror
  rw [real_inner_comm n v]
  module

/-- The cross product on `E3`, in coordinates. -/
noncomputable def cross (a b : E3) : E3 :=
  !₂[a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Rodrigues' rotation of `v` about the unit axis `k` by the angle `θ`. -/
noncomputable def rodrigues (k : E3) (θ : ℝ) (v : E3) : E3 :=
  Real.cos θ • v + Real.sin θ • cross k v + ((1 - Real.cos θ) * ⟪k, v⟫) • k

theorem rodrigues_zero (k v : E3) : rodrigues k 0 v = v := by
  simp [rodrigues]

theorem rodrigues_axis {k : E3} (hk : ‖k‖ = 1) (θ : ℝ) : rodrigues k θ k = k := by
  have hkk : ⟪k, k⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hk]; norm_num
  have hcross : cross k k = 0 := by
    ext i
    fin_cases i <;> simp [cross, PiLp.toLp_apply] <;> ring
  simp only [rodrigues, hcross, hkk, smul_zero, add_zero, mul_one]
  rw [← add_smul]
  simp

/-- In the plane orthogonal to the axis, Rodrigues' formula is a planar rotation. -/
theorem rodrigues_perp {k v : E3} (hv : ⟪k, v⟫ = 0) (θ : ℝ) :
    rodrigues k θ v = Real.cos θ • v + Real.sin θ • cross k v := by
  simp [rodrigues, hv]

theorem inner_rodrigues {k : E3} (hk : ‖k‖ = 1) (θ : ℝ) (u v : E3) :
    ⟪rodrigues k θ u, rodrigues k θ v⟫ = ⟪u, v⟫ := by
  have hk2 : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 1 := by
    have h := real_inner_self_eq_norm_sq k
    rw [hk, PiLp.inner_apply] at h
    simpa [PiLp.inner_apply, Fin.sum_univ_three, pow_two] using h
  have hsc := Real.cos_sq_add_sin_sq θ
  simp [rodrigues, cross, PiLp.inner_apply, Fin.sum_univ_three] 
  linear_combination
    (Real.sin θ ^ 2 * (u 0 * v 0 + u 1 * v 1 + u 2 * v 2) +
      (1 - Real.cos θ) ^ 2 * (k 0 * u 0 + k 1 * u 1 + k 2 * u 2) *
        (k 0 * v 0 + k 1 * v 1 + k 2 * v 2)) * hk2 +
    ((u 0 * v 0 + u 1 * v 1 + u 2 * v 2) -
      (k 0 * u 0 + k 1 * u 1 + k 2 * u 2) *
        (k 0 * v 0 + k 1 * v 1 + k 2 * v 2)) * hsc

theorem norm_rodrigues {k : E3} (hk : ‖k‖ = 1) (θ : ℝ) (v : E3) :
    ‖rodrigues k θ v‖ = ‖v‖ := by
  have h := inner_rodrigues hk θ v v
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Rotations about one axis compose by adding angles. -/
theorem rodrigues_add {k : E3} (hk : ‖k‖ = 1) (α β : ℝ) (v : E3) :
    rodrigues k (α + β) v = rodrigues k α (rodrigues k β v) := by
  have hk2 : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq k
    rw [hk, Fin.sum_univ_three] at h
    linarith
  ext i
  fin_cases i
  · simp [rodrigues, cross, PiLp.inner_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add]
    linear_combination (-(Real.cos α) * (Real.cos β) * (k 0) ^ 2 * (v 0)
      - (Real.cos α) * (Real.cos β) * (k 0) * (k 1) * (v 1)
      - (Real.cos α) * (Real.cos β) * (k 0) * (k 2) * (v 2) + (Real.cos α) * (k 0) ^ 2 * (v 0)
      + (Real.cos α) * (k 0) * (k 1) * (v 1) + (Real.cos α) * (k 0) * (k 2) * (v 2)
      + (Real.cos β) * (k 0) ^ 2 * (v 0) + (Real.cos β) * (k 0) * (k 1) * (v 1)
      + (Real.cos β) * (k 0) * (k 2) * (v 2) - (k 0) ^ 2 * (v 0) - (k 0) * (k 1) * (v 1)
      - (k 0) * (k 2) * (v 2) + (Real.sin α) * (Real.sin β) * (v 0)) * hk2
  · simp [rodrigues, cross, PiLp.inner_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add]
    linear_combination (-(Real.cos α) * (Real.cos β) * (k 0) * (k 1) * (v 0)
      - (Real.cos α) * (Real.cos β) * (k 1) ^ 2 * (v 1)
      - (Real.cos α) * (Real.cos β) * (k 1) * (k 2) * (v 2) + (Real.cos α) * (k 0) * (k 1) * (v 0)
      + (Real.cos α) * (k 1) ^ 2 * (v 1) + (Real.cos α) * (k 1) * (k 2) * (v 2)
      + (Real.cos β) * (k 0) * (k 1) * (v 0) + (Real.cos β) * (k 1) ^ 2 * (v 1)
      + (Real.cos β) * (k 1) * (k 2) * (v 2) - (k 0) * (k 1) * (v 0) - (k 1) ^ 2 * (v 1)
      - (k 1) * (k 2) * (v 2) + (Real.sin α) * (Real.sin β) * (v 1)) * hk2
  · simp [rodrigues, cross, PiLp.inner_apply, Fin.sum_univ_three, Real.cos_add, Real.sin_add]
    linear_combination (-(Real.cos α) * (Real.cos β) * (k 0) * (k 2) * (v 0)
      - (Real.cos α) * (Real.cos β) * (k 1) * (k 2) * (v 1)
      - (Real.cos α) * (Real.cos β) * (k 2) ^ 2 * (v 2) + (Real.cos α) * (k 0) * (k 2) * (v 0)
      + (Real.cos α) * (k 1) * (k 2) * (v 1) + (Real.cos α) * (k 2) ^ 2 * (v 2)
      + (Real.cos β) * (k 0) * (k 2) * (v 0) + (Real.cos β) * (k 1) * (k 2) * (v 1)
      + (Real.cos β) * (k 2) ^ 2 * (v 2) - (k 0) * (k 2) * (v 0) - (k 1) * (k 2) * (v 1)
      - (k 2) ^ 2 * (v 2) + (Real.sin α) * (Real.sin β) * (v 2)) * hk2

/-- The angular velocity of the rotation is `k`: `d/dθ R(θ) v = k × R(θ) v`. -/
theorem hasDerivAt_rodrigues {k : E3} (hk : ‖k‖ = 1) (θ : ℝ) (v : E3) :
    HasDerivAt (fun φ => rodrigues k φ v) (cross k (rodrigues k θ v)) θ := by
  have hk2 : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq k
    rw [hk, Fin.sum_univ_three] at h
    linarith
  have h1 := (Real.hasDerivAt_cos θ).smul_const v
  have h2 := (Real.hasDerivAt_sin θ).smul_const (cross k v)
  have h3 := (((hasDerivAt_const θ (1:ℝ)).sub (Real.hasDerivAt_cos θ)).mul_const
    ⟪k, v⟫).smul_const k
  have key : cross k (rodrigues k θ v) =
      -Real.sin θ • v + Real.cos θ • cross k v + ((0 - -Real.sin θ) * ⟪k, v⟫) • k := by
    ext i
    fin_cases i
    · simp [rodrigues, cross, PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (-(Real.sin θ) * (v 0)) * hk2
    · simp [rodrigues, cross, PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (-(Real.sin θ) * (v 1)) * hk2
    · simp [rodrigues, cross, PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (-(Real.sin θ) * (v 2)) * hk2
  rw [key]
  exact (h1.add h2).add h3

/-- The cross-product matrix `[k]ₓ`, with `[k]ₓ v = k × v`. -/
noncomputable def crossMat (k : E3) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -k 2, k 1; k 2, 0, -k 0; -k 1, k 0, 0]

/-- The rotation matrix `I + sin θ [k]ₓ + (1 - cos θ) [k]ₓ²`. -/
noncomputable def rodriguesMat (k : E3) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + Real.sin θ • crossMat k + (1 - Real.cos θ) • (crossMat k * crossMat k)

theorem crossMat_mulVec (k v : E3) :
    (crossMat k).mulVec (WithLp.ofLp v) = WithLp.ofLp (cross k v) := by
  ext i
  fin_cases i <;> simp [crossMat, cross, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    PiLp.toLp_apply] <;> ring

theorem rodriguesMat_mulVec {k : E3} (hk : ‖k‖ = 1) (θ : ℝ) (v : E3) :
    (rodriguesMat k θ).mulVec (WithLp.ofLp v) = WithLp.ofLp (rodrigues k θ v) := by
  have hk2 : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq k
    rw [hk, Fin.sum_univ_three] at h
    linarith
  ext i
  fin_cases i
  · simp [rodriguesMat, crossMat, rodrigues, cross, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply, PiLp.inner_apply]
    linear_combination (Real.cos θ - 1) * v 0 * hk2
  · simp [rodriguesMat, crossMat, rodrigues, cross, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply, PiLp.inner_apply]
    linear_combination (Real.cos θ - 1) * v 1 * hk2
  · simp [rodriguesMat, crossMat, rodrigues, cross, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, Matrix.add_apply, Matrix.one_apply, PiLp.inner_apply]
    linear_combination (Real.cos θ - 1) * v 2 * hk2

theorem rodriguesMat_mem_SO3 {k : E3} (hk : ‖k‖ = 1) (θ : ℝ) :
    rodriguesMat k θ ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hk2 : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq k
    rw [hk, Fin.sum_univ_three] at h
    linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff]
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rodriguesMat, crossMat, Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply]
    · linear_combination ((Real.cos θ) ^ 2 * (k 1) ^ 2 + (Real.cos θ) ^ 2 * (k 2) ^ 2
        - 2 * (Real.cos θ) * (k 1) ^ 2 - 2 * (Real.cos θ) * (k 2) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2) * hk2
        + ((k 1) ^ 2 + (k 2) ^ 2) * hsc
    · linear_combination (-(Real.cos θ) ^ 2 * (k 0) * (k 1) + 2 * (Real.cos θ) * (k 0) * (k 1)
        - (k 0) * (k 1)) * hk2 + (-(k 0) * (k 1)) * hsc
    · linear_combination (-(Real.cos θ) ^ 2 * (k 0) * (k 2) + 2 * (Real.cos θ) * (k 0) * (k 2)
        - (k 0) * (k 2)) * hk2 + (-(k 0) * (k 2)) * hsc
    · linear_combination (-(Real.cos θ) ^ 2 * (k 0) * (k 1) + 2 * (Real.cos θ) * (k 0) * (k 1)
        - (k 0) * (k 1)) * hk2 + (-(k 0) * (k 1)) * hsc
    · linear_combination ((Real.cos θ) ^ 2 * (k 0) ^ 2 + (Real.cos θ) ^ 2 * (k 2) ^ 2
        + (Real.cos θ) ^ 2 - 2 * (Real.cos θ) * (k 0) ^ 2 - 2 * (Real.cos θ) * (k 2) ^ 2
        + (k 0) ^ 2 + (k 2) ^ 2 + (Real.sin θ) ^ 2 - 1) * hk2 + (1 - (k 1) ^ 2) * hsc
    · linear_combination (-(Real.cos θ) ^ 2 * (k 1) * (k 2) + 2 * (Real.cos θ) * (k 1) * (k 2)
        - (k 1) * (k 2)) * hk2 + (-(k 1) * (k 2)) * hsc
    · linear_combination (-(Real.cos θ) ^ 2 * (k 0) * (k 2) + 2 * (Real.cos θ) * (k 0) * (k 2)
        - (k 0) * (k 2)) * hk2 + (-(k 0) * (k 2)) * hsc
    · linear_combination (-(Real.cos θ) ^ 2 * (k 1) * (k 2) + 2 * (Real.cos θ) * (k 1) * (k 2)
        - (k 1) * (k 2)) * hk2 + (-(k 1) * (k 2)) * hsc
    · linear_combination ((Real.cos θ) ^ 2 * (k 0) ^ 2 + (Real.cos θ) ^ 2 * (k 1) ^ 2
        + (Real.cos θ) ^ 2 - 2 * (Real.cos θ) * (k 0) ^ 2 - 2 * (Real.cos θ) * (k 1) ^ 2
        + (k 0) ^ 2 + (k 1) ^ 2 + (Real.sin θ) ^ 2 - 1) * hk2 + (1 - (k 2) ^ 2) * hsc
  · rw [Matrix.det_fin_three]
    simp [rodriguesMat, crossMat]
    linear_combination ((Real.cos θ) ^ 2 * (k 0) ^ 2 + (Real.cos θ) ^ 2 * (k 1) ^ 2
      + (Real.cos θ) ^ 2 * (k 2) ^ 2 + (Real.cos θ) ^ 2 - 2 * (Real.cos θ) * (k 0) ^ 2
      - 2 * (Real.cos θ) * (k 1) ^ 2 - 2 * (Real.cos θ) * (k 2) ^ 2 + (k 0) ^ 2 + (k 1) ^ 2
      + (k 2) ^ 2 + (Real.sin θ) ^ 2 - 1) * hk2 + hsc

/-! ## Unit quaternions onto `SO(3)` -/

/-- The rotation matrix of the quaternion `q = w + x i + y j + z k`, in homogeneous form:
conjugation `v ↦ q v q⋆` on pure quaternions (a rotation when `normSq q = 1`). -/
def quatMat (q : Quaternion ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![q.re ^ 2 + q.imI ^ 2 - q.imJ ^ 2 - q.imK ^ 2, 2 * (q.imI * q.imJ - q.re * q.imK),
      2 * (q.imI * q.imK + q.re * q.imJ);
    2 * (q.imI * q.imJ + q.re * q.imK), q.re ^ 2 - q.imI ^ 2 + q.imJ ^ 2 - q.imK ^ 2,
      2 * (q.imJ * q.imK - q.re * q.imI);
    2 * (q.imI * q.imK - q.re * q.imJ), 2 * (q.imJ * q.imK + q.re * q.imI),
      q.re ^ 2 - q.imI ^ 2 - q.imJ ^ 2 + q.imK ^ 2]

/-- The pure quaternion `v 0 i + v 1 j + v 2 k`. -/
def pureQuat (v : Fin 3 → ℝ) : Quaternion ℝ := ⟨0, v 0, v 1, v 2⟩

/-- Conjugation by `q` acts on pure quaternions as the matrix `quatMat q`. -/
theorem quat_conj_pure (q : Quaternion ℝ) (v : Fin 3 → ℝ) :
    q * pureQuat v * star q = pureQuat ((quatMat q).mulVec v) := by
  ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star] <;>
    simp [pureQuat, quatMat, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem quatMat_mul (p q : Quaternion ℝ) : quatMat (p * q) = quatMat p * quatMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three, Quaternion.re_mul, Quaternion.imI_mul,
      Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

theorem quatMat_one : quatMat 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quatMat, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one, Quaternion.imK_one]

theorem quatMat_neg (q : Quaternion ℝ) : quatMat (-q) = quatMat q := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat]

theorem det_quatMat (q : Quaternion ℝ) : (quatMat q).det = Quaternion.normSq q ^ 3 := by
  rw [Matrix.det_fin_three, Quaternion.normSq_def']
  simp [quatMat]
  ring

theorem quatMat_mem_SO3 {q : Quaternion ℝ} (hq : Quaternion.normSq q = 1) :
    quatMat q ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have key : quatMat q * (quatMat q).transpose =
      (Quaternion.normSq q ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    rw [Quaternion.normSq_def']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three] <;>
      ring
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff, det_quatMat, key, hq]
  simp

/-- Axis–angle: the unit quaternion `cos(θ/2) + sin(θ/2) k` gives Rodrigues' rotation. -/
theorem quatMat_axisAngle {k : E3} (hk : ‖k‖ = 1) (θ : ℝ) :
    quatMat ⟨Real.cos (θ / 2), Real.sin (θ / 2) * k 0, Real.sin (θ / 2) * k 1,
      Real.sin (θ / 2) * k 2⟩ = rodriguesMat k θ := by
  have hk2 : k 0 ^ 2 + k 1 ^ 2 + k 2 ^ 2 = 1 := by
    have h := EuclideanSpace.real_norm_sq_eq k
    rw [hk, Fin.sum_univ_three] at h
    linarith
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]
    congr 1
    ring
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]
    congr 1
    ring
  have hsc2 := Real.sin_sq_add_cos_sq (θ / 2)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quatMat, rodriguesMat, crossMat]
  · linear_combination (-(k 1) ^ 2 - (k 2) ^ 2) * hc + ((k 0) ^ 2 - (k 1) ^ 2 - (k 2) ^ 2) * hsc2
      + (1 - (Real.cos (θ / 2)) ^ 2) * hk2
  · linear_combination ((k 0) * (k 1)) * hc + (k 2) * hs + (2 * (k 0) * (k 1)) * hsc2
  · linear_combination ((k 0) * (k 2)) * hc + (-(k 1)) * hs + (2 * (k 0) * (k 2)) * hsc2
  · linear_combination ((k 0) * (k 1)) * hc + (-(k 2)) * hs + (2 * (k 0) * (k 1)) * hsc2
  · linear_combination (-(k 0) ^ 2 - (k 2) ^ 2) * hc + (-(k 0) ^ 2 + (k 1) ^ 2 - (k 2) ^ 2) * hsc2
      + (1 - (Real.cos (θ / 2)) ^ 2) * hk2
  · linear_combination ((k 1) * (k 2)) * hc + (k 0) * hs + (2 * (k 1) * (k 2)) * hsc2
  · linear_combination ((k 0) * (k 2)) * hc + (k 1) * hs + (2 * (k 0) * (k 2)) * hsc2
  · linear_combination ((k 1) * (k 2)) * hc + (-(k 0)) * hs + (2 * (k 1) * (k 2)) * hsc2
  · linear_combination (-(k 0) ^ 2 - (k 1) ^ 2) * hc + (-(k 0) ^ 2 - (k 1) ^ 2 + (k 2) ^ 2) * hsc2
      + (1 - (Real.cos (θ / 2)) ^ 2) * hk2

namespace HelpH

theorem normSq_mk (a b c d : ℝ) :
    Quaternion.normSq (⟨a, b, c, d⟩ : Quaternion ℝ) = a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 :=
  Quaternion.normSq_def' _

/-- The main case of surjectivity: a rotation matrix with `1 + trace > 0`. -/
theorem main_case {B : Matrix (Fin 3) (Fin 3) ℝ} (hB : B ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (ht : 0 < 1 + B 0 0 + B 1 1 + B 2 2) :
    ∃ q : Quaternion ℝ, Quaternion.normSq q = 1 ∧ quatMat q = B := by
  obtain ⟨hO, hdet⟩ := (Matrix.mem_specialOrthogonalGroup_iff).1 hB
  have h1 : B * B.transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hO
  have h2 : B.transpose * B = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hO
  have h3 : B.adjugate = B.transpose := by
    calc B.adjugate = B.adjugate * (B * B.transpose) := by rw [h1, Matrix.mul_one]
      _ = B.adjugate * B * B.transpose := by rw [Matrix.mul_assoc]
      _ = B.transpose := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
  have o00 : B 0 0 * B 0 0 + B 0 1 * B 0 1 + B 0 2 * B 0 2 = 1 := by
    have h := congrFun (congrFun h1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have o11 : B 1 0 * B 1 0 + B 1 1 * B 1 1 + B 1 2 * B 1 2 = 1 := by
    have h := congrFun (congrFun h1 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have o22 : B 2 0 * B 2 0 + B 2 1 * B 2 1 + B 2 2 * B 2 2 = 1 := by
    have h := congrFun (congrFun h1 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have o01 : B 0 0 * B 1 0 + B 0 1 * B 1 1 + B 0 2 * B 1 2 = 0 := by
    have h := congrFun (congrFun h1 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have o02 : B 0 0 * B 2 0 + B 0 1 * B 2 1 + B 0 2 * B 2 2 = 0 := by
    have h := congrFun (congrFun h1 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have o12 : B 1 0 * B 2 0 + B 1 1 * B 2 1 + B 1 2 * B 2 2 = 0 := by
    have h := congrFun (congrFun h1 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have p00 : B 0 0 * B 0 0 + B 1 0 * B 1 0 + B 2 0 * B 2 0 = 1 := by
    have h := congrFun (congrFun h2 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have p11 : B 0 1 * B 0 1 + B 1 1 * B 1 1 + B 2 1 * B 2 1 = 1 := by
    have h := congrFun (congrFun h2 1) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have p22 : B 0 2 * B 0 2 + B 1 2 * B 1 2 + B 2 2 * B 2 2 = 1 := by
    have h := congrFun (congrFun h2 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have p01 : B 0 0 * B 0 1 + B 1 0 * B 1 1 + B 2 0 * B 2 1 = 0 := by
    have h := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have p02 : B 0 0 * B 0 2 + B 1 0 * B 1 2 + B 2 0 * B 2 2 = 0 := by
    have h := congrFun (congrFun h2 0) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have p12 : B 0 1 * B 0 2 + B 1 1 * B 1 2 + B 2 1 * B 2 2 = 0 := by
    have h := congrFun (congrFun h2 1) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at h
    linarith
  have c00 : B 1 1 * B 2 2 - B 1 2 * B 2 1 = B 0 0 := by
    have h := congrFun (congrFun h3 0) 0
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have c01 : -(B 0 1 * B 2 2) + B 0 2 * B 2 1 = B 1 0 := by
    have h := congrFun (congrFun h3 0) 1
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have c02 : B 0 1 * B 1 2 - B 0 2 * B 1 1 = B 2 0 := by
    have h := congrFun (congrFun h3 0) 2
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have c10 : -(B 1 0 * B 2 2) + B 1 2 * B 2 0 = B 0 1 := by
    have h := congrFun (congrFun h3 1) 0
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have c11 : B 0 0 * B 2 2 - B 0 2 * B 2 0 = B 1 1 := by
    have h := congrFun (congrFun h3 1) 1
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have c12 : -(B 0 0 * B 1 2) + B 0 2 * B 1 0 = B 2 1 := by
    have h := congrFun (congrFun h3 1) 2
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have c20 : B 1 0 * B 2 1 - B 1 1 * B 2 0 = B 0 2 := by
    have h := congrFun (congrFun h3 2) 0
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have c21 : -(B 0 0 * B 2 1) + B 0 1 * B 2 0 = B 1 2 := by
    have h := congrFun (congrFun h3 2) 1
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have c22 : B 0 0 * B 1 1 - B 0 1 * B 1 0 = B 2 2 := by
    have h := congrFun (congrFun h3 2) 2
    simp [Matrix.adjugate_fin_three] at h
    linarith
  have I0 : (1 + B 0 0 + B 1 1 + B 2 2) ^ 2 + (B 2 1 - B 1 2) ^ 2 + (B 0 2 - B 2 0) ^ 2
      + (B 1 0 - B 0 1) ^ 2 = 4 * (1 + B 0 0 + B 1 1 + B 2 2) := by
    linear_combination o00 + o11 + o22 + 2 * c00 + 2 * c11 + 2 * c22
  have I1 : (1 + B 0 0 + B 1 1 + B 2 2) ^ 2 + (B 2 1 - B 1 2) ^ 2 - (B 0 2 - B 2 0) ^ 2
      - (B 1 0 - B 0 1) ^ 2 = 4 * (1 + B 0 0 + B 1 1 + B 2 2) * B 0 0 := by
    linear_combination -o00 - 2 * p00 + o11 + o22 + 2 * c00 - 2 * c11 - 2 * c22
  have I2 : (1 + B 0 0 + B 1 1 + B 2 2) ^ 2 - (B 2 1 - B 1 2) ^ 2 + (B 0 2 - B 2 0) ^ 2
      - (B 1 0 - B 0 1) ^ 2 = 4 * (1 + B 0 0 + B 1 1 + B 2 2) * B 1 1 := by
    linear_combination o00 - o11 - 2 * p11 + o22 - 2 * c00 + 2 * c11 - 2 * c22
  have I3 : (1 + B 0 0 + B 1 1 + B 2 2) ^ 2 - (B 2 1 - B 1 2) ^ 2 - (B 0 2 - B 2 0) ^ 2
      + (B 1 0 - B 0 1) ^ 2 = 4 * (1 + B 0 0 + B 1 1 + B 2 2) * B 2 2 := by
    linear_combination o00 + o11 - o22 - 2 * p22 - 2 * c00 - 2 * c11 + 2 * c22
  have I4 : (B 2 1 - B 1 2) * (B 0 2 - B 2 0) = (1 + B 0 0 + B 1 1 + B 2 2) * (B 0 1 + B 1 0) := by
    linear_combination -o01 - p01 + c01 + c10
  have I5 : (B 2 1 - B 1 2) * (B 1 0 - B 0 1) = (1 + B 0 0 + B 1 1 + B 2 2) * (B 0 2 + B 2 0) := by
    linear_combination -o02 - p02 + c02 + c20
  have I6 : (B 0 2 - B 2 0) * (B 1 0 - B 0 1) = (1 + B 0 0 + B 1 1 + B 2 2) * (B 1 2 + B 2 1) := by
    linear_combination -o12 - p12 + c12 + c21
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, w ≠ 0 ∧ 4 * w ^ 2 = 1 + B 0 0 + B 1 1 + B 2 2 := by
    refine ⟨Real.sqrt (1 + B 0 0 + B 1 1 + B 2 2) / 2,
      div_ne_zero (Real.sqrt_pos.2 ht).ne' two_ne_zero, ?_⟩
    rw [div_pow, Real.sq_sqrt ht.le]
    ring
  have h4w : (4 * w : ℝ) ≠ 0 := mul_ne_zero four_ne_zero hw0
  have hW : (16 * w ^ 2 : ℝ) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hw0)
  obtain ⟨x, hx⟩ : ∃ x : ℝ, 4 * w * x = B 2 1 - B 1 2 :=
    ⟨(B 2 1 - B 1 2) / (4 * w), mul_div_cancel₀ _ h4w⟩
  obtain ⟨y, hy⟩ : ∃ y : ℝ, 4 * w * y = B 0 2 - B 2 0 :=
    ⟨(B 0 2 - B 2 0) / (4 * w), mul_div_cancel₀ _ h4w⟩
  obtain ⟨z, hz⟩ : ∃ z : ℝ, 4 * w * z = B 1 0 - B 0 1 :=
    ⟨(B 1 0 - B 0 1) / (4 * w), mul_div_cancel₀ _ h4w⟩
  have EN : w ^ 2 + x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    apply mul_left_cancel₀ hW
    linear_combination I0 + (4 * w ^ 2 + (1 + B 0 0 + B 1 1 + B 2 2) - 4) * hw
      + (4 * w * x + (B 2 1 - B 1 2)) * hx + (4 * w * y + (B 0 2 - B 2 0)) * hy
      + (4 * w * z + (B 1 0 - B 0 1)) * hz
  have E00 : w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2 = B 0 0 := by
    apply mul_left_cancel₀ hW
    linear_combination I1 + (4 * w ^ 2 + (1 + B 0 0 + B 1 1 + B 2 2) - 4 * B 0 0) * hw
      + (4 * w * x + (B 2 1 - B 1 2)) * hx - (4 * w * y + (B 0 2 - B 2 0)) * hy
      - (4 * w * z + (B 1 0 - B 0 1)) * hz
  have E11 : w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2 = B 1 1 := by
    apply mul_left_cancel₀ hW
    linear_combination I2 + (4 * w ^ 2 + (1 + B 0 0 + B 1 1 + B 2 2) - 4 * B 1 1) * hw
      - (4 * w * x + (B 2 1 - B 1 2)) * hx + (4 * w * y + (B 0 2 - B 2 0)) * hy
      - (4 * w * z + (B 1 0 - B 0 1)) * hz
  have E22 : w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2 = B 2 2 := by
    apply mul_left_cancel₀ hW
    linear_combination I3 + (4 * w ^ 2 + (1 + B 0 0 + B 1 1 + B 2 2) - 4 * B 2 2) * hw
      - (4 * w * x + (B 2 1 - B 1 2)) * hx - (4 * w * y + (B 0 2 - B 2 0)) * hy
      + (4 * w * z + (B 1 0 - B 0 1)) * hz
  have E01 : 2 * (x * y - w * z) = B 0 1 := by
    apply mul_left_cancel₀ hW
    linear_combination 2 * I4 + 8 * w * y * hx + 2 * (B 2 1 - B 1 2) * hy
      - (8 * w * z + 4 * B 0 1) * hw - 2 * (1 + B 0 0 + B 1 1 + B 2 2) * hz
  have E10 : 2 * (x * y + w * z) = B 1 0 := by
    apply mul_left_cancel₀ hW
    linear_combination 2 * I4 + 8 * w * y * hx + 2 * (B 2 1 - B 1 2) * hy
      + (8 * w * z - 4 * B 1 0) * hw + 2 * (1 + B 0 0 + B 1 1 + B 2 2) * hz
  have E02 : 2 * (x * z + w * y) = B 0 2 := by
    apply mul_left_cancel₀ hW
    linear_combination 2 * I5 + 8 * w * z * hx + 2 * (B 2 1 - B 1 2) * hz
      + (8 * w * y - 4 * B 0 2) * hw + 2 * (1 + B 0 0 + B 1 1 + B 2 2) * hy
  have E20 : 2 * (x * z - w * y) = B 2 0 := by
    apply mul_left_cancel₀ hW
    linear_combination 2 * I5 + 8 * w * z * hx + 2 * (B 2 1 - B 1 2) * hz
      - (8 * w * y + 4 * B 2 0) * hw - 2 * (1 + B 0 0 + B 1 1 + B 2 2) * hy
  have E12 : 2 * (y * z - w * x) = B 1 2 := by
    apply mul_left_cancel₀ hW
    linear_combination 2 * I6 + 8 * w * z * hy + 2 * (B 0 2 - B 2 0) * hz
      - (8 * w * x + 4 * B 1 2) * hw - 2 * (1 + B 0 0 + B 1 1 + B 2 2) * hx
  have E21 : 2 * (y * z + w * x) = B 2 1 := by
    apply mul_left_cancel₀ hW
    linear_combination 2 * I6 + 8 * w * z * hy + 2 * (B 0 2 - B 2 0) * hz
      + (8 * w * x - 4 * B 2 1) * hw + 2 * (1 + B 0 0 + B 1 1 + B 2 2) * hx
  refine ⟨⟨w, x, y, z⟩, ?_, ?_⟩
  · exact (normSq_mk w x y z).trans EN
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [quatMat] <;>
      linarith only [E00, E01, E02, E10, E11, E12, E20, E21, E22]

end HelpH

/-- Onto `SO(3)`: every rotation matrix comes from a unit quaternion. -/
theorem quatMat_surjective {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    ∃ q : Quaternion ℝ, Quaternion.normSq q = 1 ∧ quatMat q = A := by
  have red : ∀ m : Quaternion ℝ, Quaternion.normSq m = 1 → quatMat m * quatMat m = 1 →
      0 < 1 + (quatMat m * A) 0 0 + (quatMat m * A) 1 1 + (quatMat m * A) 2 2 →
      ∃ q : Quaternion ℝ, Quaternion.normSq q = 1 ∧ quatMat q = A := by
    intro m hm hmm hpos
    obtain ⟨q', hq'1, hq'2⟩ := HelpH.main_case (mul_mem (quatMat_mem_SO3 hm) hA) hpos
    refine ⟨m * q', ?_, ?_⟩
    · rw [map_mul, hm, hq'1, one_mul]
    · rw [quatMat_mul, hq'2, ← Matrix.mul_assoc, hmm, Matrix.one_mul]
  by_cases h1 : 0 < 1 + A 0 0 + A 1 1 + A 2 2
  · refine red ⟨1, 0, 0, 0⟩ ((HelpH.normSq_mk 1 0 0 0).trans (by norm_num)) ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three]
      linarith
  by_cases h2 : 0 < 1 + A 0 0 - A 1 1 - A 2 2
  · refine red ⟨0, 1, 0, 0⟩ ((HelpH.normSq_mk 0 1 0 0).trans (by norm_num)) ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three]
      linarith
  by_cases h3 : 0 < 1 - A 0 0 + A 1 1 - A 2 2
  · refine red ⟨0, 0, 1, 0⟩ ((HelpH.normSq_mk 0 0 1 0).trans (by norm_num)) ?_ ?_
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three]
    · simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three]
      linarith
  refine red ⟨0, 0, 0, 1⟩ ((HelpH.normSq_mk 0 0 0 1).trans (by norm_num)) ?_ ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three]
  · simp [quatMat, Matrix.mul_apply, Fin.sum_univ_three]
    linarith

end RigidMotions

/-! ## Examples -/

section Examples

open RigidMotions
open scoped RealInnerProductSpace

/-- The quaternion `i` is the half-turn about the first axis. -/
example : quatMat ⟨0, 1, 0, 0⟩ = !![1, 0, 0; 0, -1, 0; 0, 0, -1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [quatMat]

/-- A quarter-turn about the third axis sends `e₀` to `e₁`. -/
example : rodrigues !₂[0, 0, 1] (Real.pi / 2) !₂[1, 0, 0] = !₂[0, 1, 0] := by
  ext i; fin_cases i <;> simp [rodrigues, cross, PiLp.inner_apply, Fin.sum_univ_three]

/-- Heron in the floor `z = 0`: a path from `A` to `B` touching the floor at `m` is at least as long
as the straight segment from `A` to the mirror image of `B`. -/
example (A B m : E3) (hm : ⟪(!₂[0, 0, 1] : E3), m⟫ = 0) :
    dist A (mirrorPt !₂[0, 0, 1] 0 B) ≤ dist A m + dist m B :=
  heron_le (by intro h; simpa using congrFun (congrArg WithLp.ofLp h) 2) hm A B

end Examples
