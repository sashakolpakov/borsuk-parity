module

public import BorsukParity.SpherePairFrame

@[expose] public section

/-! Every rotation-invariant pair of unit vectors is exchangeable.
Test the two coordinates against two fixed vectors. Randomizing those
test vectors by a simultaneous rotation preserves the projection law.
With the unit vectors held fixed, a reflection exchanges them and leaves
the randomized test law unchanged. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BorsukParity.SphereLaw
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

abbrev DirPair (E : Type*) [NormedAddCommGroup E] := Directions E × Directions E

private def score (w : E × E) (z : DirPair E) :=
  ⟪(z.1:E),w.1⟫_ℝ + ⟪(z.2:E),w.2⟫_ℝ

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {π : Measure (DirPair E)} [IsProbabilityMeasure π]
  {m : ℕ}

private theorem score_swap (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, π.map (Prod.map (rotate R) (rotate R)) = π)
    (x y : E) : π.map (score (x,y) ∘ Prod.swap) = π.map (score (x,y)) := by
  obtain ⟨Ω,hΩ,μ,T,hμ,hT,hmove,hrot⟩ := test_frame hd hm x y
  let f (z : Ω × DirPair E) := score (T z.1) z.2
  let g (z : Ω × DirPair E) := score (T z.1) z.2.swap
  have hf : Measurable f := by unfold f score; fun_prop
  have hg : Measurable g := by unfold g score; fun_prop
  have hf' : (μ.prod π).map f = π.map (score (x,y)) := by
    apply map_prod_fixed hf
    intro i
    obtain ⟨R,hR⟩ := hmove i
    have hr := (rotate_meas R).prodMap (rotate_meas R)
    have hfix : Measurable (fun v : DirPair E => f (i,v)) :=
      hf.comp (measurable_const.prodMk measurable_id)
    conv_lhs => rw [← hπ R, Measure.map_map hfix hr]
    congr 1
    funext z
    simp only [Function.comp_apply, f, hR, score, Prod.map_fst, Prod.map_snd, rotate,
      R.inner_map_map]
  have hg' : (μ.prod π).map g = π.map (score (x,y) ∘ Prod.swap) := by
    apply map_prod_fixed hg
    intro i
    obtain ⟨R,hR⟩ := hmove i
    have hr := (rotate_meas R).prodMap (rotate_meas R)
    have hfix : Measurable (fun v : DirPair E => g (i,v)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    conv_lhs => rw [← hπ R, Measure.map_map hfix hr]
    congr 1
    funext z
    simp only [Function.comp_apply, g, hR, score, Prod.map_fst, Prod.map_snd, Prod.fst_swap,
      Prod.snd_swap, rotate, R.inner_map_map]
  rw [← hf', ← hg', ← Measure.prod_swap, Measure.map_map hg measurable_swap,
    Measure.map_map hf measurable_swap]
  apply map_prod_exchange (hg.comp measurable_swap) (hf.comp measurable_swap)
  intro z
  let R := turn (z.1:E) (z.2:E)
  have h₁ : R z.1 = z.2 := turn_apply (z.1.property.trans z.2.property.symm)
  have h₂ : R z.2 = z.1 := turn_second _ _
  let G (w : E × E) := score w z.swap
  have hG : Measurable G := by unfold G score; fun_prop
  change μ.map (G ∘ T) = μ.map (fun i => score (T i) z)
  rw [← Measure.map_map hG hT, ← hrot R, Measure.map_map hG
    ((R.continuous.measurable.prodMap R.continuous.measurable).comp hT)]
  congr 1
  funext i
  change ⟪(z.2:E),R (T i).1⟫_ℝ + ⟪(z.1:E),R (T i).2⟫_ℝ = _
  have hleft (v : E) : ⟪(z.2:E),R v⟫_ℝ = ⟪(z.1:E),v⟫_ℝ := by rw [← h₁,R.inner_map_map]
  have hright (v : E) : ⟪(z.1:E),R v⟫_ℝ = ⟪(z.2:E),v⟫_ℝ := by rw [← h₂,R.inner_map_map]
  rw [hleft,hright]
  rfl

theorem invariant_pair_swap (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (hπ : ∀ R : E ≃ₗᵢ[ℝ] E, π.map (Prod.map (rotate R) (rotate R)) = π) :
    MeasurePreserving Prod.swap π π := by
  let C (u : Directions E) := (u:E)
  let J := WithLp.toLp 2 ∘ Prod.map C C
  have hC : MeasurableEmbedding C :=
    MeasurableEmbedding.subtype_coe (isClosed_eq continuous_norm continuous_const).measurableSet
  have hJ : MeasurableEmbedding J :=
    (MeasurableEquiv.toLp 2 (E × E)).measurableEmbedding.comp (hC.prodMap hC)
  refine ⟨measurable_swap, hJ.map_injective ?_⟩
  apply Measure.ext_of_charFun
  funext w
  have h (ν : Measure (DirPair E)) [IsFiniteMeasure ν] :
      charFun (ν.map J) w = charFun (ν.map (score (w.fst,w.snd))) (1:ℝ) := by
    have he := charFun_map_eq_charFun_map_inner_one (μ := ν) (t := w) hJ.measurable.aemeasurable
    exact he
  rw [h, h, Measure.map_map (by unfold score; fun_prop) measurable_swap, score_swap hd hm hπ]

end
end BorsukParity.SphereLaw
