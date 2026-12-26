module

public import BorsukParity.Chords
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-! Weighted pairwise squared distances and the supporting hyperplane
argument of §9. We keep the weights on the same index set throughout. -/

open Finset Metric
open scoped InnerProductSpace

namespace BorsukParity

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype ι] {w : ι → ℝ} {x y : ι → E} {r s : ℝ} {d : ℕ}

/-- Twice the variance under a probability vector w. -/
noncomputable def pairEnergy (w : ι → ℝ) (x : ι → E) : ℝ :=
  ∑ i, w i * ∑ j, w j * dist (x i) (x j)^2

theorem pairEnergy_eq (hw : ∑ i, w i = 1) (x : ι → E) :
    pairEnergy w x = 2 * ((∑ i, w i * ‖x i‖^2) - ‖∑ i, w i • x i‖^2) := by
  have h (u : E) : ∑ j, w j * dist u (x j)^2 =
      ‖u‖^2 - 2 * ⟪u, ∑ j, w j • x j⟫_ℝ + ∑ j, w j * ‖x j‖^2 := by
    simp only [dist_eq_norm, norm_sub_sq_real, mul_add, mul_sub, sum_add_distrib,
      sum_sub_distrib, ← sum_mul, hw, one_mul, inner_sum, real_inner_smul_right]
    simp_rw [mul_left_comm (w _) (2:ℝ)]
    rw [mul_sum]
  unfold pairEnergy
  simp_rw [h, mul_add, mul_sub]
  rw [sum_add_distrib, sum_sub_distrib, ← sum_mul, hw, one_mul]
  simp_rw [mul_left_comm (w _) (2:ℝ), ← mul_sum, ← real_inner_smul_left, ← sum_inner,
    real_inner_self_eq_norm_sq]
  ring

/-- A Lipschitz image inherits the variance bound from a containing ball. -/
theorem pairEnergy_ball (hw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i)
    (hxy : ∀ i j, dist (x i) (x j) ≤ dist (y i) (y j))
    {z : E} (hz : ∀ i, dist (y i) z ≤ r) : pairEnergy w x ≤ 2*r^2 := by
  apply le_trans (b := pairEnergy w (fun i => y i - z))
  · exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
        (by rw [dist_sub_right]; exact pow_le_pow_left₀ dist_nonneg (hxy i j) 2) (hp j)) (hp i)
  rw [pairEnergy_eq hw]
  have h : ∑ i, w i * ‖y i - z‖^2 ≤ ∑ i, w i * r^2 :=
    sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) ((dist_eq_norm _ _).symm.trans_le (hz i)) 2) (hp i)
  rw [← sum_mul, hw, one_mul] at h
  exact mul_le_mul_of_nonneg_left ((sub_le_self _ (sq_nonneg _)).trans h) (by norm_num)

omit [InnerProductSpace ℝ E] in
/-- The diagonal has mass at least 1/d for at most d atoms. -/
theorem pairEnergy_diam (hw : ∑ i, w i = 1) (hp : ∀ i, 0 ≤ w i)
    (hd : 0 < d) (hn : Fintype.card ι ≤ d) (hy : ∀ i j, dist (y i) (y j) ≤ 1) :
    pairEnergy w y ≤ ((d : ℝ)-1)/d := by
  classical
  have h (i) : ∑ j, w j * dist (y i) (y j)^2 ≤ 1-w i := by
    have h' : ∑ j, w j * dist (y i) (y j)^2 ≤ ∑ j, (w j - if i = j then w i else 0) := by
      apply sum_le_sum
      intro j _
      by_cases hj : i = j
      · simp [hj]
      · simp only [hj, ↓reduceIte, sub_zero]
        exact mul_le_of_le_one_right (hp j) (pow_le_one₀ dist_nonneg (hy i j))
    simpa [sum_sub_distrib, hw] using h'
  have hh : (∑ i, w i)^2 ≤ (Fintype.card ι : ℝ) * ∑ i, w i^2 := by
    simpa using sum_mul_sq_le_sq_mul_sq univ (fun _ => (1 : ℝ)) w
  rw [hw, one_pow] at hh
  have h₁ := hh.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn)
    (sum_nonneg (fun i _ => sq_nonneg (w i))))
  apply (sum_le_sum fun i (_ : i ∈ univ) => mul_le_mul_of_nonneg_left (h i) (hp i)).trans
  simp only [mul_sub, mul_one, sum_sub_distrib, hw, ← sq]
  rw [le_div_iff₀ (by positivity)]
  linarith

theorem pairEnergy_sub (hp : ∀ i, 0 ≤ w i) (hr : 0 < r) (hs : 0 < s)
    (hx : pairEnergy w x ≤ 2*r^2) (hy : pairEnergy w y ≤ 2*s^2) :
    pairEnergy w (fun i => x i - y i) ≤ 2*(r+s)^2 := by
  have h (i j) : r*s*dist (x i - y i) (x j - y j)^2 ≤
      (r+s)*(s*dist (x i) (x j)^2 + r*dist (y i) (y j)^2) := by
    have hn := sq_nonneg ‖s • (x i - x j) + r • (y i - y j)‖
    rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, norm_smul,
      norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hr] at hn
    rw [dist_eq_norm, sub_sub_sub_comm, norm_sub_sq_real, dist_eq_norm, dist_eq_norm]
    linarith only [hn]
  have he : r*s*pairEnergy w (fun i => x i - y i) ≤
      (r+s)*(s*pairEnergy w x + r*pairEnergy w y) := by
    unfold pairEnergy
    simp only [mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (h i j) (mul_nonneg (hp i) (hp j))]
  apply (mul_le_mul_iff_right₀ (mul_pos hr hs)).mp
  apply he.trans
  have h' := mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hx hs.le) (mul_le_mul_of_nonneg_left hy hr.le))
    (add_pos hr hs).le
  exact h'.trans_eq (by ring)

end BorsukParity
