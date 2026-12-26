module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem chord_identity (x y z : E) :
    dist x y ^ 2 - dist z y ^ 2 =
      2 * ⟪x - y, x - z⟫_ℝ - ‖x - z‖ ^ 2 := by
  have h : x - y - (x - z) = z - y := by
    rw [sub_sub_sub_cancel_left]
  rw [dist_eq_norm, dist_eq_norm, ← h, norm_sub_sq_real (x - y) (x - z)]
  ring

/-- For three diameter neighbors, suppose the middle chord is a positive
combination of the other two with coefficient sum larger than one.
The two ball constraints imply both a support gap and a squared distance gap.
The first estimate is written without dividing by the coefficient sum. -/
theorem middle_gap {x y u v z : E} {D a b : ℝ}
    (hy : dist x y = D) (hu : dist x u = D) (hv : dist x v = D)
    (hzu : dist z u ≤ D) (hzv : dist z v ≤ D)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x - y = a • (x - u) + b • (x - v)) :
    2 * (a + b - 1) * ⟪x - y, x - z⟫_ℝ ≤
        (a + b) * (D ^ 2 - dist z y ^ 2) ∧
    (a + b - 1) * dist x z ^ 2 ≤ D ^ 2 - dist z y ^ 2 := by
  have ball (w : E) (hw : dist x w = D) (hzw : dist z w ≤ D) :
      ‖x - z‖ ^ 2 ≤ 2 * ⟪x - w, x - z⟫_ℝ := by
    have he := chord_identity x w z
    rw [hw] at he
    linarith only [he, pow_le_pow_left₀ dist_nonneg hzw 2]
  have hsum : (a + b) * ‖x - z‖ ^ 2 ≤ 2 * ⟪x - y, x - z⟫_ℝ := by
    rw [h, inner_add_left, real_inner_smul_left, real_inner_smul_left]
    linarith only [mul_le_mul_of_nonneg_left (ball u hu hzu) ha,
      mul_le_mul_of_nonneg_left (ball v hv hzv) hb]
  have he := chord_identity x y z
  rw [hy] at he
  rw [he, dist_eq_norm]
  constructor <;> linarith only [hsum]

/-- The middle neighbor has no second diameter neighbor in the set. -/
theorem middle_unique {X : Set E} {x y u v : E} {D a b : ℝ}
    (hdiam : ∀ p ∈ X, ∀ q ∈ X, dist p q ≤ D) (huX : u ∈ X) (hvX : v ∈ X)
    (hy : dist x y = D) (hu : dist x u = D) (hv : dist x v = D)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (ht : 1 < a + b)
    (h : x - y = a • (x - u) + b • (x - v)) :
    ∀ z ∈ X, dist z y = D → z = x := by
  intro z hz he
  have hgap := (middle_gap hy hu hv (hdiam z hz u huX) (hdiam z hz v hvX)
    ha hb h).2
  rw [he, sub_self] at hgap
  by_contra hne
  exact (not_lt_of_ge hgap) (mul_pos (sub_pos.mpr ht)
    (pow_pos (dist_pos.mpr (Ne.symm hne)) 2))

end BorsukParity
