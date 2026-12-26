module

public import BorsukParity.SphereWeights

@[expose] public section

/-! The support field in degree j receives contributions from scalar
degrees j+1 and j−1. Their full lifts are orthogonal. The higher part
of the first lift is orthogonal to the entire second lift, so the
two projections in degree j are orthogonal as well. -/

open scoped InnerProductSpace

namespace BorsukParity.Spherical

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

private theorem neighbors_orthogonal {j : ℕ} {x y : Space E ℝ}
    (hx : x ∈ Degree.layer power (j+1)) (hy : y ∈ Degree.layer power (j-1)) :
    ⟪band j (lift E x),band j (lift E y)⟫_ℝ = 0 := by
  have h : ⟪lift E x,lift E y⟫_ℝ = 0 :=
    (radialIsometry.inner_map_map x y).trans
      (Degree.ortho power (by omega : j+1 ≠ j-1) ⟨x,hx⟩ ⟨y,hy⟩)
  have ho : ⟪band (j+1+1) (lift E x),lift E y⟫_ℝ = 0 :=
    ((Degree.below power (j+1+1)).mem_orthogonal' _).mp
      (band_mem _ (lift E x)).2 _
      (Degree.mono power (by omega : j-1+1+1 ≤ j+1+1) (lift_below hy.1))
  rw [inner_band (band_mem j _)]
  rw [lift_split hx,ite_eq_right (by omega : j+1 ≠ 0),Nat.add_sub_cancel,
    inner_add_left,ho,zero_add] at h
  exact h

theorem support_norm {m : ℕ}
    (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m)
    {a : Space E E} {h : Space E ℝ}
    (ha : ∀ j : ℕ, band j a = ((m:ℝ)+(j:ℝ)) • band j (lift E (band (j+1) h)) +
      if j = 0 then 0 else (2-(j:ℝ)) • band j (lift E (band (j-1) h))) (j : ℕ) :
    ‖band j a‖^2 = (((m:ℝ)+j)^2*((j:ℝ)+1)/(2*(j:ℝ)+m))*‖band (j+1) h‖^2 +
      if j = 0 then 0 else
        ((2-(j:ℝ))^2*((j:ℝ)+m-3)/(2*(j:ℝ)+m-4))*‖band (j-1) h‖^2 := by
  have hu := (lift_weights hd hm (band_mem (j+1) h)).2 (by omega)
  rw [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,
    show 2*((j:ℝ)+1)+m-2 = 2*j+m by ring] at hu
  rw [ha]
  by_cases hj : j = 0
  · rw [ite_eq_left hj,ite_eq_left hj,add_zero,add_zero,norm_smul,mul_pow,
      Real.norm_eq_abs,sq_abs,hu]
    ring
  rw [ite_eq_right hj,ite_eq_right hj]
  have hv := (lift_weights hd hm (band_mem (j-1) h)).1
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j),Nat.cast_sub (by omega : 1 ≤ j),Nat.cast_one,
    show (j:ℝ)-1+m-2 = j+m-3 by ring,
    show 2*((j:ℝ)-1)+m-2 = 2*j+m-4 by ring] at hv
  have ho := neighbors_orthogonal (j := j) (band_mem (j+1) h) (band_mem (j-1) h)
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,ho]
  simp only [norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hu,hv]
  ring

end BorsukParity.Spherical
