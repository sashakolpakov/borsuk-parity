module

public import BorsukParity.SupportMoments

@[expose] public section

/-! For k ≥ 7 the majorants for k and k+2 are compared using one
integer moment step. The intermediate degree uses the arithmetic mean
of two consecutive moments. -/

namespace BorsukParity.Support

noncomputable section

variable {m t k : ℝ}

def weight (m k : ℝ) := 1+k*(k+m-2)

private theorem weight_pos (hm : 13 ≤ m) (hk : 1 ≤ k) : 0 ≤ weight m k := by
  exact add_nonneg zero_le_one (mul_nonneg (by linarith) (by linarith))

theorem weighted_bound (hm : 13 ≤ m) (hk : 1 ≤ k) {X Y B : ℝ}
    (hX : X ≤ B) (hY : Y ≤ B) (hB : weight m k * B ≤ m) :
    k*(k+m-1)^2*X + (k-1)^2*(k+m-2)*Y ≤ m*(2*k+m-2) := by
  have hk₀ : 0 ≤ k := by linarith
  have hp : 0 ≤ k+m-2 := by linarith
  calc
    _ ≤ k*(k+m-1)^2*B + (k-1)^2*(k+m-2)*B := add_le_add
      (mul_le_mul_of_nonneg_left hX (by positivity))
      (mul_le_mul_of_nonneg_left hY (by positivity))
    _ = weight m k * B * (2*k+m-2) := by unfold weight; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hB (by linarith)

/-- The two comparisons after clearing denominators. In the variables
k−7 and m−13, both differences have positive coefficients. -/
private theorem comparisons (hm : 13 ≤ m) (hk : 7 ≤ k) :
    (5*(k+m-2)-3*(m-2))*weight m (k+2) ≤ 5*(k+m-2)*weight m k ∧
    (10*(k+m-2)-3*(m-2))*weight m (k+1) ≤ 10*(k+m-2)*weight m k := by
  let x := k-7
  let y := m-13
  have hx : 0 ≤ x := sub_nonneg.mpr hk
  have hy : 0 ≤ y := sub_nonneg.mpr hm
  unfold weight
  constructor
  · have h : 0 ≤ 6*x^2*y + 26*x^2 + 6*x*y^2 + 180*x*y + 654*x +
        34*y^2 + 780*y + 2226 := by positivity
    unfold x y at h
    linarith only [h]
  · have h : 0 ≤ 3*x^2*y + 13*x^2 + 3*x*y^2 + 84*x*y + 271*x +
        14*y^2 + 283*y + 369 := by positivity
    unfold x y at h
    linarith only [h]

private theorem majorant_step (hm : 13 ≤ m) {n : ℕ} (hn : 3 ≤ n) :
    let k := 2*(n:ℝ)+1
    let A := moment (m-1) n
    let B := moment (m-1) (n+1)
    weight m (k+2)*B ≤ weight m k*A ∧ weight m (k+1)*((A+B)/2) ≤ weight m k*A := by
  intro k A B
  have hk : 7 ≤ k := by unfold k; linarith [show 3 ≤ (n:ℝ) by exact_mod_cast hn]
  have hs : 5*(k+m-2)*B ≤ (5*(k+m-2)-3*(m-2))*A := by
    unfold k A B
    linarith only [moment_step (show 2 ≤ m-1 by linarith) n]
  have ha : 0 ≤ A := moment_nonneg _ _
  have hp : 0 < 5*(k+m-2) := by linarith
  obtain ⟨h₂,h₁⟩ := comparisons hm hk
  constructor <;> apply le_of_mul_le_mul_left _ hp
  · linarith only [mul_le_mul_of_nonneg_right h₂ ha,
      mul_le_mul_of_nonneg_left hs (weight_pos hm (show 1 ≤ k+2 by linarith))]
  · linarith only [mul_le_mul_of_nonneg_right h₁ ha,
      mul_le_mul_of_nonneg_left hs (weight_pos hm (show 1 ≤ k+1 by linarith))]

private theorem majorant (hm : 13 ≤ m) {n : ℕ} (hn : 3 ≤ n) :
    weight m (2*(n:ℝ)+1) * moment (m-1) n ≤ m := by
  induction n, hn using Nat.le_induction with
  | base =>
    have hp := weight_pos hm (show 1 ≤ 2*((3:ℕ):ℝ)+1 by norm_num)
    apply (mul_le_mul_of_nonneg_left (moment_three (show 12 ≤ m-1 by linarith)) hp).trans
    unfold weight
    push_cast
    linarith only [hm]
  | succ n hn ih =>
    rw [Nat.cast_add,Nat.cast_one,show 2*((n:ℝ)+1)+1=2*n+1+2 by ring]
    exact (majorant_step hm hn).1.trans ih

theorem coeff_high (hm : 13 ≤ m) (hu : t^2 ≤ 2/5) (k : ℕ) (hk : 7 ≤ k) :
    (k:ℝ)*(k+m-1:ℝ)^2*latitudeEigen m t (k-1) +
      ((k:ℝ)-1)^2*(k+m-2:ℝ)*latitudeEigen m t (k+1) ≤ m*(2*k+m-2:ℝ) := by
  obtain ⟨n,hn,he⟩ : ∃ n : ℕ, 3 ≤ n ∧ (k = 2*n+1 ∨ k = 2*n+2) :=
    ⟨(k-1)/2,by omega,by omega⟩
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  rcases he with h | h
  · apply weighted_bound hm hk'
      (eigen_even_bound hm hu (show 2*n ≤ k-1 by omega))
      (eigen_even_bound hm hu (show 2*n ≤ k+1 by omega))
    rw [h]
    push_cast
    exact majorant hm hn
  · apply weighted_bound hm hk'
      (eigen_odd_bound hm hu (show 2*n+1 ≤ k-1 by omega))
      (eigen_odd_bound hm hu (show 2*n+1 ≤ k+1 by omega))
    rw [h]
    push_cast
    rw [show 2*(n:ℝ)+2=2*n+1+1 by ring]
    exact (majorant_step hm hn).2.trans (majorant hm hn)

end

end BorsukParity.Support
