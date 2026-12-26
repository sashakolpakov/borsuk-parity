module

public import BorsukParity.SupportLimit

@[expose] public section

/-! The component of a support point in degree j receives contributions
from degrees j+1 and j−1 of the scalar support function. The coefficients
come from subtracting the corresponding two eigenvalue slopes. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.Spherical
open SphereLaw

private theorem slope_up {m : ℝ} (hm : 13 ≤ m) (j : ℕ) :
    (m-1)/2 * (1 - latRate m j + latRate m (j+1)) + 1 = m + j := by
  have : 0 < m-1 := by linarith
  unfold latRate
  push_cast
  field_simp
  ring

private theorem slope_down {m : ℝ} (hm : 13 ≤ m) {j : ℕ} (hj : j ≠ 0) :
    (m-1)/2 * (1 - latRate m j + latRate m (j-1)) + 1 = 2 - (j:ℝ) := by
  have : 0 < m-1 := by linarith
  unfold latRate
  rw [Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one]
  field_simp
  ring

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

private theorem adjacent_inner (m : ℝ) {j : ℕ} {y : Space E E} (hy : y ∈ Degree.layer power j)
    (h : Space E ℝ) :
    let U := ⟪y,lift E (band (j+1) h)⟫_ℝ
    let D := if j = 0 then (0:ℝ) else ⟪y,lift E (band (j-1) h)⟫_ℝ
    ⟪y,lift E h⟫_ℝ = U + D ∧
    ⟪(lift E).adjoint y,cut (j+1+1) (latRate m) h⟫_ℝ =
      latRate m (j+1) * U + latRate m (j-1) * D := by
  let g := (lift E).adjoint y
  have hb (k : ℕ) : ⟪y,lift E (band k h)⟫_ℝ = ⟪band k g,h⟫_ℝ := by
    rw [← ContinuousLinearMap.adjoint_inner_left,band_symm]
  dsimp only
  rw [hb,hb,← ContinuousLinearMap.adjoint_inner_left (lift E) h y]
  have he (z : Space E ℝ) : ⟪(lift E).adjoint y,z⟫_ℝ =
      ⟪band (j+1) g,z⟫_ℝ + if j = 0 then 0 else ⟪band (j-1) g,z⟫_ℝ := by
    conv_lhs => rw [drop_split hy,inner_add_left]
    split <;> simp [g]
  rw [he,he (cut _ _ _),inner_cut (by omega) _ (band_mem (j+1) g),
    inner_cut (by omega : j-1 < j+1+1) _ (band_mem (j-1) g)]
  split <;> simp

theorem support_components {m : ℕ} (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m)
    {A : Directions E → E} {a : Space E E} {h : Space E ℝ}
    (ma : Measurable A) (fa : (range A).Finite)
    (ha : ∀ u v : Directions E, ⟪(u:E),A v⟫_ℝ ≤ ⟪(u:E),A u⟫_ℝ)
    (ea : a =ᵐ[uniform] A) (eh : h =ᵐ[uniform] (fun u : Directions E => ⟪(u:E),A u⟫_ℝ))
    (j : ℕ) :
    band j a = ((m:ℝ)+(j:ℝ)) • band j (lift E (band (j+1) h)) +
      if j = 0 then 0 else (2-(j:ℝ)) • band j (lift E (band (j-1) h)) := by
  apply ext_inner_left ℝ
  intro x
  let y := band j x
  have hy := band_mem j x
  have hw := support_weak hd hm ma fa ha ea eh hy.1
  obtain ⟨hu,hl⟩ := adjacent_inner m hy h
  rw [inner_cut (Nat.lt_succ_self _) _ hy,inner_sub_right,hu,hl] at hw
  rw [inner_add_right,real_inner_smul_right,← band_symm j x,← band_symm j x]
  have hm' : 13 ≤ (m:ℝ) := by exact_mod_cast hm
  by_cases hj : j = 0
  · rw [ite_eq_left hj,inner_zero_right,add_zero,← slope_up hm' j]
    rw [ite_eq_left hj] at hw
    linarith only [hw]
  · rw [ite_eq_right hj,real_inner_smul_right,← band_symm j x,← slope_up hm' j,← slope_down hm' hj]
    rw [ite_eq_right hj] at hw
    linarith only [hw]

end BorsukParity.Spherical
