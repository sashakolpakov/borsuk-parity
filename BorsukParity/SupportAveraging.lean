module

public import BorsukParity.PolarField

@[expose] public section

/-! The two estimates from §10 used for the finite probability bounds.
They concern the same pair of directions. For the displacement estimate
it suffices to test a field in a ball. For the support estimate we only
need a field with finite range maximizing its own support function. -/

open Set MeasureTheory Filter
open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] {p : Directions E}
    {ν : Measure (TangentDirections p)} {m t : ℝ}

/-- The two spectral estimates, stated independently of the contact
geometry, the choice of patch and the mesh. -/
def HasSupportAveraging (ν : Measure (TangentDirections p)) (m t : ℝ) : Prop :=
  ∃ π : Measure (TangentDirections p × TangentDirections p),
    IsProbabilityMeasure π ∧ MeasurePreserving Prod.fst π ν ∧
    MeasurePreserving Prod.snd π ν ∧
    (∀ (x : TangentDirections p → E) (v : E) (r : ℝ), Measurable x →
      (∀ u, dist (x u) v ≤ r) →
      (∫ uv, dist (x uv.1) (x uv.2) ^ 2 ∂π) ≤ 2*(1+t)*r^2) ∧
    (∀ a : TangentDirections p → E, Measurable a → (range a).Finite →
      (∀ u, ⟪(p:E),a u⟫_ℝ = 0) →
      (∀ u v : TangentDirections p, ⟪(u:E),a v⟫_ℝ ≤ ⟪(u:E),a u⟫_ℝ) →
      let h (u : TangentDirections p) := ⟪(u:E),a u⟫_ℝ
      (∫ uv, ⟪a uv.1, a uv.2⟫_ℝ ∂π) ≤
        -t * (∫ u, h u ∂ν)^2 + m * ((∫ u, h u^2 ∂ν) - (∫ u, h u ∂ν)^2))

namespace PolarField

variable {A : Set E} {q M c cStar : ℝ} (F : PolarField A q M)

noncomputable def projected (u : TangentDirections F.p) : E :=
  F.factor u • F.g u - q • (F.p:E)

private theorem factor_meas [BorelSpace E] [SecondCountableTopology E] : Measurable F.factor :=
  measurable_const.div (measurable_const.inner F.measurable)

private theorem factor_eq (u : TangentDirections F.p) :
    F.factor u * ⟪(F.p:E), F.g u⟫_ℝ = q :=
  div_mul_cancel₀ _ (F.pos.trans_le (F.height _ (F.mem u))).ne'

private theorem factor_ge (u : TangentDirections F.p) : q ≤ F.factor u := by
  have hh := real_inner_le_norm (F.p:E) (F.g u)
  rw [F.p.property,F.unit _ (F.mem u),one_mul] at hh
  exact (F.factor_eq u).symm.trans_le (mul_le_of_le_one_right (F.bounds u).1.le hh)

private theorem projected_perp (u : TangentDirections F.p) :
    ⟪(F.p:E), F.projected u⟫_ℝ = 0 := by
  rw [projected, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
    F.factor_eq, real_inner_self_eq_norm_sq, F.p.property]
  ring

private theorem projected_value (u v : TangentDirections F.p) :
    ⟪(u:E),F.projected v⟫_ℝ =
      q * (⟪(u:E),F.g v⟫_ℝ / ⟪(F.p:E),F.g v⟫_ℝ) := by
  have hp : ⟪(u:E),(F.p:E)⟫_ℝ = 0 := (real_inner_comm _ _).trans u.property.2
  rw [projected,inner_sub_right,real_inner_smul_right,real_inner_smul_right,hp,factor]
  ring

private theorem projected_support (u v : TangentDirections F.p) :
    ⟪(u:E),F.projected v⟫_ℝ ≤ ⟪(u:E),F.projected u⟫_ℝ := by
  rw [F.projected_value,F.projected_value,← F.max]
  exact mul_le_mul_of_nonneg_left
    (le_csSup ((F.fin.image _).bddAbove) (mem_image_of_mem _ (F.mem v))) F.pos.le

private theorem projected_inner (u v : TangentDirections F.p) :
    ⟪F.projected u,F.projected v⟫_ℝ =
      (1-F.ω u)*(1-F.ω v)*⟪F.g u,F.g v⟫_ℝ - q^2 := by
  simp only [ω,sub_sub_cancel]
  apply polar_scaled_inner F.p.property
  · rw [real_inner_comm]
    exact F.factor_eq u
  · rw [real_inner_comm]
    exact F.factor_eq v

private theorem projected_finite : (range F.projected).Finite := by
  let f (a : E) := (q / ⟪(F.p:E),a⟫_ℝ) • a - q • (F.p:E)
  exact (F.fin.image f).subset (range_subset_iff.mpr fun u => ⟨F.g u,F.mem u,rfl⟩)

private theorem pull {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {η : Measure V} {f : U → V} (hf : MeasurePreserving f μ η)
    {g : V → ℝ} (hg : Measurable g) :
    (∫ u, g (f u) ∂μ) = ∫ v, g v ∂η := by
  rw [← integral_map hf.measurable.aemeasurable hg.aestronglyMeasurable,hf.map_eq]

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d)

/-- A lower bound for the unscaled contact correlation suffices, because
the projected support points have transverse coordinates equal to h. -/
theorem variation_of_contact (hc : 0 ≤ c)
    (hh : ∀ u v, c ≤ ⟪F.g u,F.g v⟫_ℝ)
    (ha : HasSupportAveraging (F.law hd hd') m t)
    (he : ∀ π : Measure (TangentDirections F.p × TangentDirections F.p),
      IsProbabilityMeasure π →
      (∀ (x : TangentDirections F.p → E) (v : E) (r : ℝ), Measurable x →
        (∀ u, dist (x u) v ≤ r) →
        (∫ uv, dist (x uv.1) (x uv.2) ^ 2 ∂π) ≤ 2*(1+t)*r^2) →
      cStar ≤ ∫ uv, ⟪F.g uv.1,F.g uv.2⟫_ℝ ∂π) :
    F.Variation hd hd' m c t (c-q^2+q^2*(cStar-c)) := by
  obtain ⟨π,hπ,hf,hs,hx,hv⟩ := ha
  have mp : Measurable F.projected := (F.factor_meas.smul F.measurable).sub measurable_const
  have H := hv F.projected mp F.projected_finite F.projected_perp F.projected_support
  have hval (u : TangentDirections F.p) : ⟪(u:E),F.projected u⟫_ℝ = F.h u := by
    rw [F.projected_value,h,raw,factor]
    ring
  dsimp only at H
  simp_rw [hval,F.projected_inner] at H
  have mw : Measurable F.ω := measurable_const.sub F.factor_meas
  have mh : Measurable F.h := (measurable_subtype_coe.inner F.measurable).mul F.factor_meas
  have hw (u) : 0 ≤ F.ω u ∧ q ≤ 1-F.ω u :=
    ⟨sub_nonneg.mpr (F.bounds u).2,by rw [ω,sub_sub_cancel]; exact F.factor_ge u⟩
  have iw : Integrable F.ω (F.law hd hd') :=
    Integrable.of_bound mw.aestronglyMeasurable 1 (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hw u).1]
      exact sub_le_self _ (F.bounds u).1.le)
  let D := fun z : TangentDirections F.p × TangentDirections F.p => ⟪F.g z.1,F.g z.2⟫_ℝ
  have mD : Measurable D :=
    (F.measurable.comp measurable_fst).inner (F.measurable.comp measurable_snd)
  have bD (z) : ‖D z‖ ≤ 1 :=
    (norm_inner_le_norm (𝕜 := ℝ) (F.g z.1) (F.g z.2)).trans_eq
      (by rw [F.unit _ (F.mem _), F.unit _ (F.mem _), one_mul])
  have iD : Integrable D π := Integrable.of_bound mD.aestronglyMeasurable 1
    (Eventually.of_forall bD)
  have iV : Integrable (fun z => (1-F.ω z.1)*(1-F.ω z.2)*D z - q^2) π := by
    apply Integrable.sub' _ (integrable_const _)
    simp only [ω,sub_sub_cancel]
    refine Integrable.of_bound
      (((F.factor_meas.comp measurable_fst).mul (F.factor_meas.comp measurable_snd)).mul
        mD).aestronglyMeasurable 1 (Eventually.of_forall fun z => ?_)
    rw [norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (F.bounds _).1,abs_of_pos (F.bounds _).1]
    have ha := mul_le_of_le_one_right (F.bounds z.1).1.le (F.bounds z.2).2
    exact (mul_le_of_le_one_left (norm_nonneg _) (ha.trans (F.bounds z.1).2)).trans (bD z)
  have h1 := pull hf mh
  have h2 := pull hf (mh.pow_const 2)
  have hw1 := pull hf mw
  have hw2 := pull hs mw
  have hvar := polar_variance_bound (h := fun z => F.h z.1) (μ := π)
    (ω := fun z => F.ω z.1) (ω' := fun z => F.ω z.2) (D := D)
    (m := m) (t := t) hc F.pos.le (fun z => hw _) (fun z => hw _) (fun z => hh _ _)
    (hf.integrable_comp_of_integrable iw) (hs.integrable_comp_of_integrable iw) iD iV
    (hw2.trans hw1.symm) (he π hπ hx) (by rw [h1,h2]; exact H)
  rw [h1,h2,hw1] at hvar
  exact hvar

end PolarField
end BorsukParity
