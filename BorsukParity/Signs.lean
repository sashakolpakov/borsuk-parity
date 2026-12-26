module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Correcting one coordinate sign

For vectors with the same sign label, only the minimum coordinates can have
the wrong sign. The nonnegative residual products bound the loss from those
coordinates. No choice of a distinguished coordinate is needed when a vector
already has the prescribed signs.
-/

open scoped BigOperators

namespace BorsukParity

/-- The label agrees with all signs except possibly at one coordinate of
minimum absolute value. Both signs are permitted on zero coordinates. -/
def Fits {n : ℕ} (s : Fin n → Bool) (x : Fin n → ℝ) : Prop :=
  (∀ i, if s i then 0 ≤ x i else x i ≤ 0) ∨
  ∃ i, (∀ j, |x i| ≤ |x j|) ∧ (∀ j, j ≠ i → if s j then 0 ≤ x j else x j ≤ 0)

private def aligned (b : Bool) (a : ℝ) : ℝ := if b then a else -a

private theorem aligned_abs {b : Bool} {a : ℝ} (h : if b then 0 ≤ a else a ≤ 0) :
    aligned b a = |a| := by
  cases b
  · exact (abs_of_nonpos (show a ≤ 0 from h)).symm
  · exact (abs_of_nonneg (show 0 ≤ a from h)).symm

private theorem aligned_le (b : Bool) (a : ℝ) : aligned b a ≤ |a| := by
  cases b
  · exact neg_le_abs a
  · exact le_abs_self a

private theorem aligned_mul (b : Bool) (a c : ℝ) :
    aligned b a * aligned b c = a * c := by
  cases b <;> simp [aligned]

/-- The weighted loss from correcting a sign is either zero or concentrated
at one minimum coordinate. The parameter m is zero in the first case. -/
private theorem fits_loss {n : ℕ} {s : Fin n → Bool} {x : Fin n → ℝ}
    (hx : Fits s x) :
    ∃ m : ℝ, 0 ≤ m ∧ (∀ j, m ≤ |x j|) ∧
      ∀ (y : Fin n → ℝ) (A : ℝ), (∀ j, 2 * |y j| ≤ A) →
        (∑ j, (|x j| - aligned (s j) (x j)) * |y j|) ≤ m * A := by
  rcases hx with h | ⟨i, hi, h⟩
  · refine ⟨0, le_rfl, fun j => abs_nonneg (x j), ?_⟩
    intro y A _
    simp [fun j => aligned_abs (h j)]
  · refine ⟨|x i|, abs_nonneg _, hi, ?_⟩
    intro y A hA
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · have hle : |x i| - aligned (s i) (x i) ≤ 2 * |x i| := by
        cases s i
        · change |x i| - -x i ≤ 2 * |x i|
          linarith only [le_abs_self (x i)]
        · change |x i| - x i ≤ 2 * |x i|
          linarith only [neg_le_abs (x i)]
      refine (mul_le_mul_of_nonneg_right hle (abs_nonneg (y i))).trans ?_
      rw [mul_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (hA i) (abs_nonneg _)
    · intro j _ hj
      rw [aligned_abs (h j hj), sub_self, zero_mul]

/-- A common corrected sign label gives a nonnegative inner product when
both absolute-coordinate vectors satisfy the stated balance bound. -/
theorem fits_dot {n : ℕ} {s : Fin n → Bool} {x y : Fin n → ℝ}
    (hx : Fits s x) (hy : Fits s y)
    (bx : ∀ m : ℝ, 0 ≤ m → (∀ i, m ≤ |x i|) → ∀ i,
      2 * |x i| ≤ (∑ j, |x j|) - (n : ℝ) / 2 * m)
    (by' : ∀ m : ℝ, 0 ≤ m → (∀ i, m ≤ |y i|) → ∀ i,
      2 * |y i| ≤ (∑ j, |y j|) - (n : ℝ) / 2 * m) :
    0 ≤ ∑ j, x j * y j := by
  obtain ⟨m, hm, hm', lossX⟩ := fits_loss hx
  obtain ⟨t, ht, ht', lossY⟩ := fits_loss hy
  have hpoint (j : Fin n) :
      t * |x j| + m * |y j| - m * t -
        (|x j| - aligned (s j) (x j)) * |y j| -
        (|y j| - aligned (s j) (y j)) * |x j| ≤ x j * y j := by
    have hres := mul_nonneg (sub_nonneg.mpr (hm' j)) (sub_nonneg.mpr (ht' j))
    have hcorr := mul_nonneg (sub_nonneg.mpr (aligned_le (s j) (x j)))
      (sub_nonneg.mpr (aligned_le (s j) (y j)))
    rw [← aligned_mul (s j) (x j) (y j)]
    linarith only [hres, hcorr]
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hpoint j)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith only [hsum, lossX y _ (by' t ht ht'), lossY x _ (bx m hm hm')]

end BorsukParity
