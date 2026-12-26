module

public import BorsukParity.Centers
public import Mathlib.Analysis.InnerProductSpace.Basic

@[expose] public section

/-! Reflection in the plane ⟪u,x⟫ = c. For the isodiametric inequality
we use planes with c ≥ 0 and unit normal u. Reflection brings a point on
the far side closer to every point on the near side. -/

open Metric Set
open scoped InnerProductSpace

namespace BorsukParity.Isodiametric

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E} {c b B : ℝ}

def mirror (u : E) (c : ℝ) (x : E) := x + (2*(c-⟪u,x⟫_ℝ)) • u

theorem mirror_continuous (u : E) (c : ℝ) : Continuous (mirror u c) := by
  unfold mirror
  fun_prop

private theorem mirror_inner (hu : ‖u‖ = 1) (c : ℝ) (x : E) :
    ⟪u,mirror u c x⟫_ℝ = 2*c-⟪u,x⟫_ℝ := by
  rw [mirror,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,hu]
  ring

theorem mirror_twice (hu : ‖u‖ = 1) (c : ℝ) : Function.Involutive (mirror u c) := by
  intro x
  rw [mirror,mirror_inner hu,mirror,add_assoc,← add_smul]
  rw [show 2*(c-⟪u,x⟫_ℝ)+2*(c-(2*c-⟪u,x⟫_ℝ)) = 0 by ring,zero_smul,add_zero]

private theorem distance_change (hu : ‖u‖ = 1) (c : ℝ) (x y : E) :
    dist (mirror u c x) y ^ 2 = dist x y ^ 2 + 4*(c-⟪u,x⟫_ℝ)*(c-⟪u,y⟫_ℝ) := by
  rw [dist_eq_norm,dist_eq_norm,mirror,add_sub_right_comm,norm_add_sq_real,
    real_inner_smul_right,real_inner_comm u (x-y),inner_sub_right,norm_smul,hu,
    Real.norm_eq_abs,mul_one,sq_abs]
  ring

theorem mirror_dist (hu : ‖u‖ = 1) (c : ℝ) (x y : E) :
    dist (mirror u c x) (mirror u c y) = dist x y := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [distance_change hu,mirror_inner hu,dist_comm x,distance_change hu,dist_comm y]
  ring

theorem mirror_dist_le (hu : ‖u‖ = 1) {x y : E}
    (hx : c < ⟪u,x⟫_ℝ) (hy : ⟪u,y⟫_ℝ ≤ c) :
    dist (mirror u c x) y ≤ dist x y := by
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  rw [distance_change hu]
  linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx.le) (sub_nonneg.mpr hy)]

theorem mirror_norm (hu : ‖u‖ = 1) (hc : 0 ≤ c) {x : E} (hx : c < ⟪u,x⟫_ℝ) :
    ‖mirror u c x‖ ≤ ‖x‖ := by
  simpa only [dist_zero_right] using mirror_dist_le hu hx
    (show ⟪u,(0:E)⟫_ℝ ≤ c by simpa using hc)

/-- Every point of this patch must move under polarization of a set
of diameter at most 2b. Its image lies in the target ball. -/
def patch (b B : ℝ) (u : E) (c : ℝ) :=
  {x : E | c < ⟪u,x⟫_ℝ ∧ 2*b < dist x (mirror u c x) ∧ ‖mirror u c x‖ < B}

theorem patch_open (b B : ℝ) (u : E) (c : ℝ) : IsOpen (patch b B u c) := by
  have h₁ : IsOpen {x : E | c < ⟪u,x⟫_ℝ} := isOpen_lt continuous_const (by fun_prop)
  have h₂ : IsOpen {x : E | 2*b < dist x (mirror u c x)} :=
    isOpen_lt continuous_const (continuous_id.dist (mirror_continuous u c))
  have h₃ : IsOpen {x : E | ‖mirror u c x‖ < B} :=
    isOpen_lt (mirror_continuous u c).norm continuous_const
  exact h₁.inter (h₂.inter h₃)

theorem patch_exists (hb : 0 < b) (hB : b < B) {x : E} (hx : B ≤ ‖x‖) :
    ∃ u : E, ∃ c : ℝ, ‖u‖ = 1 ∧ 0 ≤ c ∧ x ∈ patch b B u c := by
  have h : 0 < ‖x‖ := by linarith
  let u := ‖x‖⁻¹ • x
  let c := (‖x‖-b)/2
  have hu : ‖u‖ = 1 := by
    rw [show u = ‖x‖⁻¹ • x by rfl,norm_smul,Real.norm_eq_abs,
      abs_of_pos (by positivity),inv_mul_cancel₀ h.ne']
  have hi : ⟪u,x⟫_ℝ = ‖x‖ := by
    unfold u
    rw [real_inner_smul_left,real_inner_self_eq_norm_sq]
    field_simp
  have he : x = ‖x‖ • u := (smul_inv_smul₀ h.ne' x).symm
  have hf : mirror u c x = (-b) • u := by
    rw [mirror,hi]
    calc
      _ = ‖x‖ • u + (2*(c-‖x‖)) • u := congrArg (· + _) he
      _ = _ := by rw [← add_smul,show ‖x‖ + 2*(c-‖x‖) = -b by unfold c; ring]
  refine ⟨u,c,hu,by unfold c; linarith,?_,?_,?_⟩
  · rw [hi]
    unfold c
    linarith
  · rw [hf,dist_eq_norm,show x - (-b) • u = (‖x‖ - -b) • u by rw [sub_smul,← he],
      norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_pos (by linarith)]
    linarith
  · rw [hf,norm_smul,hu,mul_one,norm_neg,Real.norm_eq_abs,abs_of_pos hb]
    exact hB

end

end BorsukParity.Isodiametric
