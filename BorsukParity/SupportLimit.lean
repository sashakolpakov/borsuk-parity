module

public import BorsukParity.SpectralTest
public import BorsukParity.ContactTest

@[expose] public section

/-! A support point is a weak spherical derivative of the support
function plus its radial component. For polynomial tests the error
after division by 1−c is bounded by a constant times √(1−c²).
We first pass to the limit on generators, then extend the resulting
identity by continuity in each finite range of degrees. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace BorsukParity.Spherical
open SphereLaw

private theorem squeeze_slope {m e z K H p q : ℝ} (hm : 13 ≤ m)
    {P Q : ℝ → ℝ} (hp : Tendsto P (𝓝[<] 1) (𝓝 p)) (hq : Tendsto Q (𝓝[<] 1) (𝓝 q))
    (he : ∀ c ∈ Ioo (0:ℝ) 1,
      |(e - (1-c)*P c) - c*(e-(1-c)*Q c) - (1-c^2)/(m-1)*z| ≤
        K * Real.sqrt (1-c^2) * (1-c) * H) :
    (m-1)/2 * (e-p+q) = z := by
  have hc : Tendsto (fun c : ℝ => c) (𝓝[<] 1) (𝓝 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hl : |e-p+1*q - (1+1)/(m-1)*z| ≤ K * Real.sqrt (1-1^2) * H := by
    refine le_of_tendsto_of_tendsto
      ((((tendsto_const_nhds.sub hp).add (hc.mul hq)).sub
        (((tendsto_const_nhds.add hc).div_const _).mul tendsto_const_nhds)).abs)
      ((tendsto_const_nhds.mul (tendsto_const_nhds.sub (hc.pow 2)).sqrt).mul
        tendsto_const_nhds) ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c h
    have hpos := sub_pos.mpr h.2
    apply le_of_mul_le_mul_left _ hpos
    rw [← abs_of_pos hpos,← abs_mul]
    refine le_trans (le_of_eq ?_) ((he c h).trans_eq ?_)
    · congr 1
      ring
    · rw [abs_of_pos hpos]
      ring
  norm_num at hl
  have h := hl
  have : 0 < m-1 := by linarith
  field_simp at h
  linarith

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m : ℕ} {A : Directions E → E} {a : Space E E} {h : Space E ℝ}

private theorem test_limit (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m)
    (ma : Measurable A) (fa : (range A).Finite)
    (ha : ∀ u v : Directions E, ⟪(u:E),A v⟫_ℝ ≤ ⟪(u:E),A u⟫_ℝ)
    (ea : a =ᵐ[uniform] A) (eh : h =ᵐ[uniform] (fun u : Directions E => ⟪(u:E),A u⟫_ℝ))
    {n : ℕ} (j : ℕ) (hj : j < n) (i : E × E) :
    ((m:ℝ)-1)/2 * (⟪power j i,lift E h⟫_ℝ -
      ⟪power j i,cut n (latRate m) (lift E h)⟫_ℝ +
      ⟪(lift E).adjoint (power j i),cut (n+1) (latRate m) h⟫_ℝ) =
      ⟪power j i,a-lift E h⟫_ℝ := by
  have hm' : 13 ≤ (m:ℝ) := by exact_mod_cast hm
  let X (u : Directions E) := ⟪(u:E),i.1⟫_ℝ ^ j • i.2
  have hx : ∀ u, ‖X u‖ ≤ ‖i.1‖^j * ‖i.2‖ := by
    intro u
    unfold X
    rw [norm_smul,norm_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_inner_le_norm (𝕜 := ℝ) (u:E) i.1).trans_eq (by rw [u.property,one_mul])) _)
      (norm_nonneg _)
  have mx : Measurable X := by unfold X; fun_prop
  have ex : power j i =ᵐ[uniform] X := power_ae j i
  refine squeeze_slope (K := ‖i.1‖^j * ‖i.2‖)
    (H := ∫ u : Directions E, ⟪(u:E),A u⟫_ℝ ∂uniform) hm'
    (tendsto_const_nhds.inner (𝕜 := ℝ) (cut_tendsto hm' n (lift E h)))
    (tendsto_const_nhds.inner (𝕜 := ℝ) (cut_tendsto hm' (n+1) h)) ?_
  intro c hc
  obtain ⟨π,_,hf,hs,hπ,_,hdiff⟩ := support_difference hd hm (Ioo_subset_Icc_self hc)
  have hin := hdiff A ma fa ha X _ mx hx
  dsimp only at hin
  have hg := Degree.gen power hj i
  rw [contact_test hf hs c ex eh,contact_radial ex ea eh,
    test_average hf hs hm' hc hπ hg,
    test_average hf hs hm' hc hπ (drop_below hg),
    ContinuousLinearMap.adjoint_inner_left] at hin
  exact hin

theorem support_weak (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m)
    (ma : Measurable A) (fa : (range A).Finite)
    (ha : ∀ u v : Directions E, ⟪(u:E),A v⟫_ℝ ≤ ⟪(u:E),A u⟫_ℝ)
    (ea : a =ᵐ[uniform] A) (eh : h =ᵐ[uniform] (fun u : Directions E => ⟪(u:E),A u⟫_ℝ))
    {n : ℕ} {x : Space E E} (hx : x ∈ Degree.below power n) :
    ((m:ℝ)-1)/2 * (⟪x,lift E h⟫_ℝ -
      ⟪x,cut n (latRate m) (lift E h)⟫_ℝ +
      ⟪(lift E).adjoint x,cut (n+1) (latRate m) h⟫_ℝ) =
      ⟪x,a-lift E h⟫_ℝ := by
  let z := (((m:ℝ)-1)/2) •
    (lift E h - cut n (latRate m) (lift E h) + lift E (cut (n+1) (latRate m) h)) - (a-lift E h)
  have hz : Degree.below power n ≤ (ℝ ∙ z)ᗮ := by
    refine Degree.below_le power (Submodule.isClosed_orthogonal _) ?_
    intro j hj i
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    unfold z
    rw [inner_sub_right,real_inner_smul_right,inner_add_right,inner_sub_right,
      ← ContinuousLinearMap.adjoint_inner_left (lift E) (cut (n+1) (latRate m) h), sub_eq_zero]
    exact test_limit hd hm ma fa ha ea eh j hj i
  have he := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hz hx)
  unfold z at he
  rw [inner_sub_right,real_inner_smul_right,inner_add_right,inner_sub_right,
    ← ContinuousLinearMap.adjoint_inner_left (lift E) (cut (n+1) (latRate m) h), sub_eq_zero] at he
  exact he

end BorsukParity.Spherical
