module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Swapping the second endpoints changes the sum of squared distances
from any center by the same amount. -/
private theorem chord_swap (x y u v z : E) :
    dist (x - v) z ^ 2 + dist (u - y) z ^ 2 =
      dist (x - y) z ^ 2 + dist (u - v) z ^ 2 + 2 * ⟪x - u, y - v⟫_ℝ := by
  simp only [dist_eq_norm, norm_sub_sq_real, inner_sub_left, inner_sub_right]
  ring

/-- The two endpoint displacements of diameter chords have nonpositive
inner product. Only the two cross distances are needed. -/
theorem chord_inner_nonpos {x y u v : E} {D : ℝ}
    (hxy : dist x y = D) (huv : dist u v = D)
    (hxv : dist x v ≤ D) (huy : dist u y ≤ D) :
    ⟪x - u, y - v⟫_ℝ ≤ 0 := by
  have h := chord_swap x y u v (0 : E)
  simp only [dist_zero_right, ← dist_eq_norm, hxy, huv] at h
  linarith only [h, pow_le_pow_left₀ dist_nonneg hxv 2, pow_le_pow_left₀ dist_nonneg huy 2]

/-- The two contraction inequalities for oriented diameter chords.
The result holds for any common diameter and any real inner product space. -/
theorem chord_contraction {x y u v : E} {D : ℝ}
    (hxy : dist x y = D) (huv : dist u v = D)
    (hxv : dist x v ≤ D) (huy : dist u y ≤ D) :
    dist x u ^ 2 + dist y v ^ 2 ≤ dist (x - y) (u - v) ^ 2 ∧
    dist (x + y) (u + v) ≤ dist (x - y) (u - v) := by
  have h := chord_inner_nonpos hxy huv hxv huy
  constructor
  · simp only [dist_eq_norm]
    rw [sub_sub_sub_comm x y u v, norm_sub_sq_real (x - u) (y - v)]
    linarith only [h]
  · apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    simp only [dist_eq_norm]
    rw [add_sub_add_comm, sub_sub_sub_comm x y u v,
      norm_add_sq_real, norm_sub_sq_real (x - u) (y - v)]
    linarith only [h]

/-- An oriented chord vector uniquely determines both endpoints. -/
theorem chord_unique {x y u v : E} {D : ℝ}
    (hxy : dist x y = D) (huv : dist u v = D)
    (hxv : dist x v ≤ D) (huy : dist u y ≤ D) (he : x - y = u - v) :
    x = u ∧ y = v := by
  have h := (chord_contraction hxy huv hxv huy).1
  rw [he, dist_self] at h
  constructor
  · apply dist_le_zero.mp
    apply (sq_le_sq₀ dist_nonneg le_rfl).mp
    linarith only [h, sq_nonneg (dist y v)]
  · apply dist_le_zero.mp
    apply (sq_le_sq₀ dist_nonneg le_rfl).mp
    linarith only [h, sq_nonneg (dist x u)]

/-- Both endpoints, and also their sum, depend 1-Lipschitz continuously
on the oriented chord vector. -/
theorem chord_endpoints_lipschitz {T : Set E} {x y : T → E} {D : ℝ}
    (hdiam : ∀ i j, dist (x i) (y j) ≤ D)
    (hchord : ∀ i, dist (x i) (y i) = D)
    (hvec : ∀ i, x i - y i = (i : E)) :
    LipschitzWith 1 x ∧ LipschitzWith 1 y ∧ LipschitzWith 1 (fun i => x i + y i) := by
  have bounds (i j : T) :
      dist (x i) (x j) ^ 2 + dist (y i) (y j) ^ 2 ≤ dist i j ^ 2 ∧
      dist (x i + y i) (x j + y j) ≤ dist i j := by
    have h := chord_contraction (hchord i) (hchord j) (hdiam i j) (hdiam j i)
    rw [hvec i, hvec j] at h
    exact h
  refine ⟨LipschitzWith.of_dist_le_mul fun i j => ?_,
    LipschitzWith.of_dist_le_mul fun i j => ?_,
    LipschitzWith.of_dist_le_mul fun i j => ?_⟩
  · simpa using (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans (bounds i j).1)
  · simpa using (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      ((le_add_of_nonneg_left (sq_nonneg _)).trans (bounds i j).1)
  · simpa using (bounds i j).2

/-- A ball of chord vectors bounds all cross differences of the
endpoint patches, even when the endpoints come from different chords. -/
theorem chord_cross_bound {x y u v z : E} {D r : ℝ}
    (hxy : dist x y = D) (huv : dist u v = D)
    (hxv : dist x v ≤ D) (huy : dist u y ≤ D)
    (h : dist (x - y) z ≤ r) (h' : dist (u - v) z ≤ r) :
    dist (x - v) z ≤ √2 * r := by
  have hr := dist_nonneg.trans h
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hr)).mp
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith only [chord_swap x y u v z, chord_inner_nonpos hxy huv hxv huy,
    pow_le_pow_left₀ dist_nonneg h 2, pow_le_pow_left₀ dist_nonneg h' 2,
    sq_nonneg (dist (u - y) z)]

/-- The width of an indexed family of points in direction w. -/
noncomputable def directionalWidth {ι : Type*} (x : ι → E) (w : E) : ℝ :=
  ⨆ i, ⨆ j, ⟪w, x i - x j⟫_ℝ

/-- The joint directional width of the two endpoint patches, for every
nonempty family of oriented diameter chords in a common ball of vectors. -/
theorem chord_joint_width {ι : Type*} [Nonempty ι] {x y : ι → E} {z : E} {D r : ℝ}
    (hdiam : ∀ i j, dist (x i) (y j) ≤ D)
    (hchord : ∀ i, dist (x i) (y i) = D)
    (hpatch : ∀ i, dist (x i - y i) z ≤ r) (w : E) :
    directionalWidth x w + directionalWidth y w ≤ 2 * √2 * r * ‖w‖ := by
  have bound (i j : ι) : ‖x i - y j - z‖ ≤ √2 * r := by
    rw [← dist_eq_norm]
    exact chord_cross_bound (hchord i) (hchord j) (hdiam i j) (hdiam j i)
      (hpatch i) (hpatch j)
  unfold directionalWidth
  rw [← le_sub_iff_add_le]
  refine ciSup_le fun i => ciSup_le fun j => ?_
  rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
  refine ciSup_le fun k => ciSup_le fun l => ?_
  rw [le_sub_iff_add_le]
  have high := (real_inner_le_norm w (x i - y l - z)).trans
    (mul_le_mul_of_nonneg_left (bound i l) (norm_nonneg w))
  have low := (neg_le_of_abs_le (abs_real_inner_le_norm w (x j - y k - z))).trans'
    (neg_le_neg (mul_le_mul_of_nonneg_left (bound j k) (norm_nonneg w)))
  simp only [inner_sub_right] at high low ⊢
  linarith only [high, low]

/-- Apply the joint width bound to a cap of unit chord directions.
Here c and r play the roles of the cosine and sine of the angular radius. -/
theorem chord_cap_width {ι : Type*} [Nonempty ι] {x y : ι → E} {e w : E} {c r : ℝ}
    (hdiam : ∀ i j, dist (x i) (y j) ≤ 1)
    (hchord : ∀ i, dist (x i) (y i) = 1)
    (he : ‖e‖ = 1) (hc : 0 ≤ c) (hr : 0 ≤ r) (hangle : c ^ 2 + r ^ 2 = 1)
    (hcap : ∀ i, c ≤ ⟪x i - y i, e⟫_ℝ) (hw : ‖w‖ = 1) :
    directionalWidth x w + directionalWidth y w ≤ 2 * √2 * r := by
  have hpatch (i : ι) : dist (x i - y i) (c • e) ≤ r := by
    apply (sq_le_sq₀ dist_nonneg hr).mp
    rw [dist_eq_norm, norm_sub_sq_real, real_inner_smul_right,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, he, ← dist_eq_norm, hchord i]
    linarith only [hangle, mul_le_mul_of_nonneg_left (hcap i) hc]
  simpa only [hw, mul_one] using chord_joint_width hdiam hchord hpatch w

end BorsukParity
