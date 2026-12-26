module

public import BorsukParity.LatitudeOperator
public import BorsukParity.PowerDensity

@[expose] public section

/-! The generating fields have a fixed vector coefficient. Testing all
such coefficients reduces density to the scalar case. The orthogonal
expansion therefore applies to arbitrary measurable bounded fields. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.Spherical
open SphereLaw
noncomputable section

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

omit [MeasurableSpace G] [BorelSpace G] in
theorem vector_density (x : Space E G) (hx : ∀ j i, ⟪x,power j i⟫_ℝ = 0) : x = 0 := by
  have hh (v : G) : ∀ᵐ u ∂uniform, ⟪x u,v⟫_ℝ = 0 := by
    let f := ((Lp.memLp x).inner_const (𝕜 := ℝ) v).toLp _
    have he : f =ᵐ[uniform] (fun u => ⟪x u,v⟫_ℝ) := MemLp.coeFn_toLp _
    have hz : f = 0 := by
      apply power_density
      intro w j
      rw [← hx j (w,v),power_inner]
      exact integral_congr_ae (he.mono fun u hu => congrArg (· * ⟪(u:E),w⟫_ℝ^j) hu)
    rw [hz] at he
    exact he.symm.trans (Lp.coeFn_zero ℝ 2 uniform)
  let b := stdOrthonormalBasis ℝ G
  apply Lp.ext
  filter_upwards [ae_all_iff.mpr (fun i => hh (b i)),
    (Lp.coeFn_zero (E := G) (p := 2) (μ := uniform (E := E)))] with u hu hz
  rw [hz,Pi.zero_apply]
  have h (i) : ⟪b i,x u⟫_ℝ = 0 := (real_inner_comm _ _).trans (hu i)
  simpa only [h,zero_smul,Finset.sum_const_zero] using (b.sum_repr' (x u)).symm

theorem vector_expansion {π : Measure (Directions E × Directions E)}
    (hf : MeasurePreserving Prod.fst π uniform)
    (hs : MeasurePreserving Prod.swap π π)
    {m t : ℝ} (hm : 13 ≤ m) (ht : t ∈ Icc (-1:ℝ) 1)
    (hπ : MixedMoments π m t)
    (a : Directions E → G) (ma : Measurable a) {C : ℝ} (ha : ∀ u, ‖a u‖ ≤ C) :
    ∃ (x : Space E G) (v : ℕ → Space E G), x =ᵐ[uniform] a ∧
      (∀ j, v j ∈ Degree.layer power j) ∧
      (∀ j y, y ∈ Degree.layer power j → ⟪y,v j⟫_ℝ = ⟪y,x⟫_ℝ) ∧
      HasSum (fun j => ‖v j‖^2) (∫ u, ‖a u‖^2 ∂uniform) ∧
      HasSum (fun j => latitudeEigen m t j * ‖v j‖^2)
        (∫ uv, ⟪a uv.1,a uv.2⟫_ℝ ∂π) := by
  have ha' : MemLp a 2 uniform := MemLp.of_bound ma.aestronglyMeasurable C
    (Eventually.of_forall ha)
  let x := ha'.toLp a
  have he : x =ᵐ[uniform] a := ha'.coeFn_toLp
  obtain ⟨v,hv,hi,hN,hR⟩ := Degree.expansion power vector_density
    (average_symm (G := G) hf hs) (triangular hf hs hm ht hπ) x
  have hn : ‖x‖^2 = ∫ u, ‖a u‖^2 ∂uniform := by
    rw [← real_inner_self_eq_norm_sq,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with u hu
    rw [hu,real_inner_self_eq_norm_sq]
  have hr : ⟪x,average G hf hs x⟫_ℝ = ∫ uv, ⟪a uv.1,a uv.2⟫_ℝ ∂π := by
    rw [average_inner]
    have h₂ : MeasurePreserving Prod.snd π uniform := hf.comp hs
    apply integral_congr_ae
    filter_upwards [hf.quasiMeasurePreserving.ae he,h₂.quasiMeasurePreserving.ae he]
      with uv h₁ h₂'
    rw [h₁,h₂']
  rw [hn] at hN
  rw [hr] at hR
  exact ⟨x,v,he,hv,hi,hN,hR⟩

end
end BorsukParity.Spherical
