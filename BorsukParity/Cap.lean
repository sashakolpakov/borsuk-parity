module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

open scoped BigOperators

namespace BorsukParity

/-- The cone over a cap of angular radius π/4 about a signed coordinate axis.
The Boolean chooses the positive axis when true. -/
def Cap {n : ℕ} (i : Fin n) (b : Bool) (x : Fin n → ℝ) : Prop :=
  (∑ j ∈ Finset.univ.erase i, x j ^ 2) ≤ x i ^ 2 ∧
  (if b then 0 ≤ x i else x i ≤ 0)

theorem cap_dot {n : ℕ} {i : Fin n} {b : Bool} {x y : Fin n → ℝ}
    (hx : Cap i b x) (hy : Cap i b y) : 0 ≤ ∑ j, x j * y j := by
  obtain ⟨hx, sx⟩ := hx
  obtain ⟨hy, sy⟩ := hy
  have hs : 0 ≤ x i * y i := by
    cases b <;> simp at sx sy
    · exact mul_nonneg_of_nonpos_of_nonpos sx sy
    · exact mul_nonneg sx sy
  have hsq : (∑ j ∈ Finset.univ.erase i, x j * y j) ^ 2 ≤ (x i * y i) ^ 2 := by
    rw [mul_pow]
    exact (Finset.sum_mul_sq_le_sq_mul_sq _ x y).trans
      (mul_le_mul hx hy (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _))
  rw [sq_le_sq, abs_of_nonneg hs] at hsq
  rw [← Finset.sum_erase_add Finset.univ (fun j => x j * y j) (Finset.mem_univ i)]
  linarith only [hsq, neg_le_abs (∑ j ∈ Finset.univ.erase i, x j * y j)]

/-- Outside the caps, the sum of the absolute coordinates pays for twice
the largest coordinate and a reserve of n/2 times the minimum. -/
theorem outside {n : ℕ} (hn : 7 ≤ n) (x : Fin n → ℝ)
    (h : ∀ i b, ¬ Cap i b x) (m : ℝ) (hm : 0 ≤ m)
    (hmin : ∀ i, m ≤ |x i|) (i : Fin n) :
    2 * |x i| ≤ (∑ j, |x j|) - (n : ℝ) / 2 * m := by
  let s := Finset.univ.erase i
  let r := fun j => |x j| - m
  let R := ∑ j ∈ s, r j
  have hr (j : Fin n) : 0 ≤ r j := sub_nonneg.mpr (hmin j)
  have hR : 0 ≤ R := Finset.sum_nonneg fun j _ => hr j
  have hn' : (7 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : (s.card : ℝ) = (n : ℝ) - 1 := by
    have hpos : 1 ≤ n := le_trans (by decide : 1 ≤ 7) hn
    simp only [s, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, Nat.cast_sub hpos, Nat.cast_one]
  have hout : x i ^ 2 ≤ ∑ j ∈ s, x j ^ 2 := by
    by_contra! hlt
    rcases le_total 0 (x i) with hi | hi
    · exact h i true ⟨hlt.le, by simpa using hi⟩
    · exact h i false ⟨hlt.le, by simpa using hi⟩
  -- For j ≠ i the residual r j is bounded by the total residual R.
  have htail : (∑ j ∈ s, x j ^ 2) ≤ ((n : ℝ) - 1) * m ^ 2 + (2*m + R) * R := by
    calc
      _ ≤ ∑ j ∈ s, (m ^ 2 + (2*m + R) * r j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hjR : r j ≤ R := Finset.single_le_sum (f := r) (fun a _ => hr a) hj
        have hjx : x j ^ 2 = (m + r j) ^ 2 := by
          rw [add_comm m, show r j + m = |x j| from sub_add_cancel _ _, sq_abs]
        rw [hjx]
        nlinarith only [mul_le_mul_of_nonneg_right hjR (hr j)]
      _ = _ := by
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hc, ← Finset.mul_sum]
  have hcoeff : (n : ℝ) - 1 ≤ ((n : ℝ) / 2 - 1) ^ 2 := by
    nlinarith only [hn', sq_nonneg ((n : ℝ) - 7)]
  have hlin : 1 ≤ (n : ℝ) / 2 - 1 := by linarith only [hn']
  have hsq : |x i| ^ 2 ≤ (((n : ℝ) / 2 - 1) * m + R) ^ 2 := by
    rw [sq_abs]
    refine (hout.trans htail).trans ?_
    nlinarith only [mul_le_mul_of_nonneg_right hcoeff (sq_nonneg m),
      mul_le_mul_of_nonneg_right hlin (mul_nonneg hm hR)]
  have hbound : |x i| ≤ ((n : ℝ) / 2 - 1) * m + R := by
    have hzero : 0 ≤ ((n : ℝ) / 2 - 1) * m + R :=
      add_nonneg (mul_nonneg (le_trans zero_le_one hlin) hm) hR
    exact (sq_le_sq₀ (abs_nonneg _) hzero).mp hsq
  have hsum : (∑ j, |x j|) = R + ((n : ℝ) - 1) * m + |x i| := by
    rw [← Finset.sum_erase_add Finset.univ (fun j => |x j|) (Finset.mem_univ i)]
    change (∑ j ∈ s, |x j|) + |x i| = (∑ j ∈ s, (|x j| - m)) + _ + _
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hc]
    ring
  rw [hsum]
  linarith only [hbound]

end BorsukParity
