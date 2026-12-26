module

public import BorsukParity.SupportDifference
public import BorsukParity.SphereLift

@[expose] public section

/-! Writing the support difference estimate in the Hilbert space of
fields. Only the test field needs a bounded representative. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.Spherical
open SphereLaw

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    {π : Measure (Directions E × Directions E)}

private theorem pair_inner_integrable (hf : MeasurePreserving Prod.fst π uniform)
    (hs : MeasurePreserving Prod.swap π π) (x y : Space E G) :
    Integrable (fun uv => ⟪x uv.1,y uv.2⟫_ℝ) π := by
  have h₂ : MeasurePreserving Prod.snd π uniform := hf.comp hs
  apply (L2.integrable_inner (𝕜 := ℝ) (Lp.compMeasurePreserving _ hf x)
    (Lp.compMeasurePreserving _ h₂ y)).congr
  filter_upwards [Lp.coeFn_compMeasurePreserving x hf,Lp.coeFn_compMeasurePreserving y h₂]
    with uv hx hy
  exact congrArg₂ (inner ℝ) hx hy

theorem contact_test (hf : MeasurePreserving Prod.fst π uniform)
    (hs : MeasurePreserving Prod.swap π π) (c : ℝ)
    {x : Space E E} {h : Space E ℝ} {X : Directions E → E} {H : Directions E → ℝ}
    (hx : x =ᵐ[uniform] X) (hh : h =ᵐ[uniform] H) :
    (∫ uv, ⟪X uv.1,(uv.2:E) - c • (uv.1:E)⟫_ℝ * H uv.2 ∂π) =
      ⟪x,average E hf hs (lift E h)⟫_ℝ -
        c * ⟪(lift E).adjoint x,average ℝ hf hs h⟫_ℝ := by
  rw [average_inner,average_inner,← integral_const_mul,
    ← integral_sub (pair_inner_integrable hf hs x (lift E h))
      ((pair_inner_integrable hf hs ((lift E).adjoint x) h).const_mul _)]
  have h₂ : MeasurePreserving Prod.snd π uniform := hf.comp hs
  apply integral_congr_ae
  filter_upwards [hf.quasiMeasurePreserving.ae hx, h₂.quasiMeasurePreserving.ae hh,
    hf.quasiMeasurePreserving.ae (drop_ae x), h₂.quasiMeasurePreserving.ae (lift_ae h)]
    with uv hx' hh' hd hl
  rw [hd,hl,hx',hh',inner_sub_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (uv.1:E) (X uv.1)]
  simp only [RCLike.inner_apply,conj_trivial]
  ring

theorem contact_radial {x a : Space E E} {h : Space E ℝ} {X A : Directions E → E}
    {H : Directions E → ℝ} (hx : x =ᵐ[uniform] X) (ha : a =ᵐ[uniform] A)
    (hh : h =ᵐ[uniform] H) :
    (∫ u, ⟪X u,A u - H u • (u:E)⟫_ℝ ∂uniform) = ⟪x,a - lift E h⟫_ℝ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hx,ha,hh,lift_ae h,Lp.coeFn_sub a (lift E h)] with u hx' ha' hh' hl hs
  rw [hs,Pi.sub_apply,hl,hx',ha',hh']

end BorsukParity.Spherical
