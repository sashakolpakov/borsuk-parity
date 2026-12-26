module

public import BorsukParity.BlochCoordinates
public import BorsukParity.TwoConstraints

@[expose] public section

/-! An orthogonal mixture is a point on a diameter of the Bloch ball.
Choose an antipodal direction invisible to the two linear constraints.
Moving in the appropriate sense along this direction reaches a pure
state without decreasing the inner product with the original mixture. -/

open Metric Set
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

private abbrev BallSpace := EuclideanSpace ℝ (Fin 3)

private theorem ray_to_sphere (b u : BallSpace) (hb : ‖b‖ ≤ 1) (hu : ‖u‖ = 1) :
    ∃ r : ℝ, 0 ≤ r ∧ ‖b + r • u‖ = 1 := by
  let g (r : ℝ) := ‖b + r • u‖
  have h₀ : g 0 ≤ 1 := by simpa [g] using hb
  have h₂ : 1 ≤ g 2 := by
    have h := norm_sub_le (b + (2:ℝ) • u) b
    rw [add_sub_cancel_left, norm_smul, hu, mul_one, Real.norm_of_nonneg (by norm_num)] at h
    unfold g
    linarith only [h,hb]
  have hc : Continuous g := by unfold g; fun_prop
  obtain ⟨r,hr,he⟩ := intermediate_value_Icc (by norm_num : (0:ℝ) ≤ 2)
    hc.continuousOn (show 1 ∈ Icc (g 0) (g 2) from ⟨h₀,h₂⟩)
  exact ⟨r,hr.1,he⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Gram formula transfers the affine relation to the projector space.
The residual is orthogonal to the image and is a linear combination of
four image points. -/
private theorem bloch_affine (f : BallSpace → E)
    (hf : ∀ u, ‖u‖ = 1 → ∀ v, ‖v‖ = 1 → ⟪f u,f v⟫_ℝ = 1/6 + ⟪u,v⟫_ℝ/2)
    (n u : BallSpace) (hn : ‖n‖ = 1) (hu : ‖u‖ = 1)
    (a r : ℝ) (hv : ‖(2*a-1) • n + r • u‖ = 1) :
    f ((2*a-1) • n + r • u) - (a • f n + (1-a) • f (-n)) =
      (r/2) • (f u - f (-u)) := by
  let v := (2*a-1) • n + r • u
  let D := f v - (a • f n + (1-a) • f (-n)) - (r/2) • (f u - f (-u))
  have hn' := (norm_neg n).trans hn
  have hu' := (norm_neg u).trans hu
  have hD (w) (hw : ‖w‖ = 1) : ⟪D,f w⟫_ℝ = 0 := by
    unfold D
    rw [inner_sub_left, inner_sub_left, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_left, inner_sub_left, hf v hv w hw, hf n hn w hw,
      hf (-n) hn' w hw, hf u hu w hw, hf (-u) hu' w hw]
    unfold v
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_neg_left, inner_neg_left]
    ring
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  change ⟪D,f v - (a • f n + (1-a) • f (-n)) - (r/2) • (f u - f (-u))⟫_ℝ = 0
  simp only [inner_sub_right,inner_add_right,real_inner_smul_right,hD v hv,hD n hn,
    hD (-n) hn',hD u hu,hD (-u) hu',mul_zero,sub_zero,add_zero]

variable [FiniteDimensional ℝ E]

private theorem sphere_mixture {W : Submodule ℝ E} (hw : Module.finrank ℝ Wᗮ ≤ 2)
    (f : BallSpace → E) (hc : ContinuousOn f (sphere 0 1))
    (hf : ∀ u, ‖u‖ = 1 → ∀ v, ‖v‖ = 1 → ⟪f u,f v⟫_ℝ = 1/6 + ⟪u,v⟫_ℝ/2)
    (n : BallSpace) (hn : ‖n‖ = 1) {a : ℝ} (ha : a ∈ Icc (0:ℝ) 1) :
    let M := a • f n + (1-a) • f (-n)
    ∃ v : BallSpace, ‖v‖ = 1 ∧ f v - M ∈ W ∧ ‖M‖^2 ≤ ⟪M,f v⟫_ℝ := by
  intro M
  obtain ⟨u,hu,hm,hpos⟩ : ∃ u, ‖u‖ = 1 ∧ f u - f (-u) ∈ W ∧
      0 ≤ ⟪M,f u - f (-u)⟫_ℝ := by
    obtain ⟨u,hu,hm⟩ := two_constraints W hw f hc
    have hu' : ‖u‖ = 1 := by simpa using hu
    rcases le_total 0 ⟪M,f u - f (-u)⟫_ℝ with hp | hp
    · exact ⟨u,hu',hm,hp⟩
    · refine ⟨-u,(norm_neg u).trans hu',?_⟩
      rw [neg_neg,← neg_sub,inner_neg_right]
      exact ⟨W.neg_mem hm,neg_nonneg.mpr hp⟩
  have hb : ‖(2*a-1) • n‖ ≤ 1 := by
    rw [norm_smul,hn,mul_one,Real.norm_eq_abs,abs_le]
    constructor <;> linarith [ha.1,ha.2]
  obtain ⟨r,hr,hv⟩ := ray_to_sphere _ u hb hu
  let v := (2*a-1) • n + r • u
  have he : f v - M = (r/2) • (f u - f (-u)) := bloch_affine f hf n u hn hu a r hv
  refine ⟨v,hv,he.symm ▸ W.smul_mem _ hm,?_⟩
  have hi : 0 ≤ ⟪M,f v - M⟫_ℝ := by
    rw [he,real_inner_smul_right]
    exact mul_nonneg (by positivity) hpos
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at hi
  exact sub_nonneg.mp hi

/-- A mixture of two orthogonal rays can be replaced by one pure ray
in the same plane, preserving the two constraints without decreasing
the inner product with the mixture. -/
theorem bloch_mixture {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {p : V → E} (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : Module.finrank ℝ Wᗮ ≤ 2) {z x y : V} (_hz : ‖z‖ = 1)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hzx : ⟪z,x⟫_ℂ = 0) (hzy : ⟪z,y⟫_ℂ = 0)
    (hxy : ⟪x,y⟫_ℂ = 0) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    let M := a • p x + (1-a) • p y
    ∃ q : V, ‖q‖ = 1 ∧ ⟪z,q⟫_ℂ = 0 ∧ p q - M ∈ W ∧ ‖M‖^2 ≤ ⟪M,p q⟫_ℝ := by
  obtain ⟨X,hX,ho,hi,hc,hp⟩ := h.bloch_frame hx hy hzx hzy hxy
  let f (u : BallSpace) := p (X u)
  have hf (u) (hu : ‖u‖ = 1) (v) (hv : ‖v‖ = 1) :
      ⟪f u,f v⟫_ℝ = 1/6 + ⟪u,v⟫_ℝ/2 := by
    unfold f
    rw [h.gram _ (hX u hu) _ (hX v hv)]
    linarith only [hi u hu v hv]
  let n := EuclideanSpace.basisFun (Fin 3) ℝ 0
  have hn : ‖n‖ = 1 := (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.1 _
  have hn' := (norm_neg n).trans hn
  have hn₀ : n 0 = 1 := by simp [n,EuclideanSpace.single]
  have h₁ : p x = f n := by
    have hh := (hp n hn).1
    rw [hn₀] at hh
    apply dist_eq_zero.mp
    unfold f
    nlinarith only [h.dist_sq hx (hX n hn),hh]
  have h₂ : p y = f (-n) := by
    have hh := (hp (-n) hn').2
    rw [PiLp.neg_apply,hn₀] at hh
    apply dist_eq_zero.mp
    unfold f
    nlinarith only [h.dist_sq hy (hX (-n) hn'),hh]
  obtain ⟨v,hv,hw',hle⟩ := sphere_mixture hw f hc hf n hn ha
  rw [h₁,h₂]
  exact ⟨X v,hX v hv,ho v,hw',hle⟩

end BorsukParity.ProjectorModel
