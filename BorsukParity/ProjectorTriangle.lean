module

public import BorsukParity.ProjectionExamples

@[expose] public section

/-! To find three orthogonal projectors in a subspace W it suffices
to find, in each complex plane, two orthogonal projectors with the same
component outside W. Start with a ray minimizing that component in norm.
The two new components must both equal minus half the minimum vector. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : V → E} {W : Submodule ℝ E}

omit [FiniteDimensional ℂ V] in
private theorem triple_sum (h : ProjectorModel p) {x y z : V}
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (hxy : ⟪x,y⟫_ℂ = 0) (hzx : ⟪z,x⟫_ℂ = 0) (hzy : ⟪z,y⟫_ℂ = 0) :
    p z + (p x + p y) = 0 := by
  apply norm_eq_zero.mp
  apply sq_eq_zero_iff.mp
  rw [norm_add_sq_real,norm_add_sq_real,inner_add_right,h.norm_sq hx,h.norm_sq hy,
    h.norm_sq hz,h.gram z hz x hx,h.gram z hz y hy,h.gram x hx y hy,hzx,hzy,hxy,norm_zero]
  ring

variable [FiniteDimensional ℝ E]

/-- The three centered projectors themselves lie in W. -/
theorem triple_of_pairs (h : ProjectorModel p)
    (hp : ∀ z : V, ‖z‖ = 1 → ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ⟪x,y⟫_ℂ = 0 ∧ ⟪z,x⟫_ℂ = 0 ∧ ⟪z,y⟫_ℂ = 0 ∧ p x - p y ∈ W) :
    ∃ z x y : V, ‖z‖ = 1 ∧ ‖x‖ = 1 ∧ ‖y‖ = 1 ∧
      ⟪x,y⟫_ℂ = 0 ∧ ⟪z,x⟫_ℂ = 0 ∧ ⟪z,y⟫_ℂ = 0 ∧ p z ∈ W ∧ p x ∈ W ∧ p y ∈ W := by
  let R := ContinuousLinearMap.id ℝ E - W.starProjection
  have hr (a : E) : R a = 0 ↔ a ∈ W := by
    change a - W.starProjection a = 0 ↔ _
    rw [sub_eq_zero,eq_comm,W.starProjection_eq_self_iff]
  have hn : (p '' sphere (0 : V) 1).Nonempty := by
    by_contra! hem
    have hd := h.diam_sq
    norm_num [hem] at hd
  obtain ⟨_,⟨z,hz,rfl⟩,hmin⟩ := h.compact.exists_isMinOn hn R.continuous.norm.continuousOn
  have hz' : ‖z‖ = 1 := by simpa using hz
  obtain ⟨x,y,hx,hy,hxy,hzx,hzy,hw⟩ := hp z hz'
  have he := (hr _).mpr hw
  rw [map_sub,sub_eq_zero] at he
  have hs := congrArg R (h.triple_sum hx hy hz' hxy hzx hzy)
  rw [map_add,map_add,map_zero,← he,← two_smul ℝ] at hs
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left hs)
  rw [norm_neg,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hnorm
  have hle : ‖R (p z)‖ ≤ ‖R (p x)‖ := hmin (mem_image_of_mem p (by simpa using hx))
  have h0 : R (p x) = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (R (p x))])
  have h1 : R (p z) = 0 := norm_eq_zero.mp (by linarith [norm_nonneg (R (p z))])
  exact ⟨z,x,y,hz',hx,hy,hxy,hzx,hzy,(hr _).mp h1,(hr _).mp h0,(hr _).mp (he.symm.trans h0)⟩

end BorsukParity.ProjectorModel
