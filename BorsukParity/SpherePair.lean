module

public import BorsukParity.SpherePairSwap
public import BorsukParity.SpherePairMoments

@[expose] public section

/-! Sampling at fixed correlation. The reference direction determines
only the coordinates on the equator. The resulting ordered pair is
invariant under simultaneous rotations and hence under exchange. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.SphereLaw
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (a : Directions E) {q : ℝ} (hq : q^2 ≤ 1)

def pairSample (z : FrameInput a) : DirPair E :=
  (z.1, ⟨lat a q z, mix_unit hq z.1.property (equator_unit _ _ _) (equator_perp _ _ _)⟩)

theorem pairSample_meas : Measurable (pairSample a hq) :=
  measurable_fst.prodMk ((lat_meas a q).subtype_mk)

variable [Nontrivial E] [Nontrivial (plane a)] {m : ℕ}

private theorem pair_rotate (R : E ≃ₗᵢ[ℝ] E) :
    ((frameSource a).map (pairSample a hq)).map (Prod.map (rotate R) (rotate R)) =
      (frameSource a).map (pairSample a hq) := by
  let C (u : Directions E) := (u:E)
  have hC : MeasurableEmbedding C :=
    MeasurableEmbedding.subtype_coe (isClosed_eq continuous_norm continuous_const).measurableSet
  let L (z : E × E) := (z.1, latitudeMix q z.1 z.2)
  have hL : Measurable L := by unfold L latitudeMix; fun_prop
  have h := congrArg (Measure.map L) (frame_rotate a R)
  rw [Measure.map_map hL ((R.continuous.measurable.prodMap
    R.continuous.measurable).comp (frame_meas a)), Measure.map_map hL (frame_meas a)] at h
  have he : Prod.map C C ∘ (Prod.map (rotate R) (rotate R) ∘ pairSample a hq) =
      L ∘ (Prod.map R R ∘ frame a) := by
    funext z
    exact Prod.ext rfl (map_mix R q _ _)
  apply (hC.prodMap hC).map_injective
  have hR := (rotate_meas R).prodMap (rotate_meas R)
  have hm := (hC.prodMap hC).measurable
  rw [Measure.map_map hR (pairSample_meas a hq),
    Measure.map_map hm (hR.comp (pairSample_meas a hq)),
    Measure.map_map hm (pairSample_meas a hq), he]
  exact h

private theorem pair_first :
    MeasurePreserving Prod.fst ((frameSource a).map (pairSample a hq)) uniform := by
  refine ⟨measurable_fst, ?_⟩
  rw [Measure.map_map measurable_fst (pairSample_meas a hq)]
  change (uniform.prod (uniform (E := plane a))).map Prod.fst = _
  rw [Measure.map_fst_prod, measure_univ, one_smul]

private theorem pair_powers (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (w : E) (j : ℕ) (f : Directions E → ℝ) (hf : Integrable f uniform) :
    (∫ uv, f uv.1 * ⟪(uv.2:E),w⟫_ℝ^j ∂(frameSource a).map (pairSample a hq)) =
      ∫ u : Directions E, f u * (∫ y, (q*⟪(u:E),w⟫_ℝ +
        Real.sqrt (1-q^2)*Real.sqrt (‖w‖^2-⟪(u:E),w⟫_ℝ^2)*y)^j
          ∂coordLaw ((m:ℝ)-1)) ∂uniform := by
  let π := (frameSource a).map (pairSample a hq)
  let F (uv : DirPair E) := f uv.1 * ⟪(uv.2:E),w⟫_ℝ^j
  have hi : Integrable F π := by
    apply ((pair_first a hq).integrable_comp_of_integrable hf).mul_bdd
      (g := fun uv : DirPair E => ⟪(uv.2:E),w⟫_ℝ^j) (c := ‖w‖^j) (by fun_prop)
    filter_upwards with uv
    rw [norm_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_inner_le_norm (𝕜 := ℝ) (uv.2:E) w).trans_eq
      (by rw [uv.2.property,one_mul])
  have hmp : MeasurePreserving (pairSample a hq) (frameSource a) π :=
    ⟨pairSample_meas a hq,rfl⟩
  have hc := hmp.integrable_comp_of_integrable hi
  rw [integral_map hmp.measurable.aemeasurable hi.aestronglyMeasurable]
  refine (integral_prod (F ∘ pairSample a hq) hc).trans ?_
  apply integral_congr_ae
  filter_upwards with u
  change (∫ v, f u * ⟪lat a q (u,v),w⟫_ℝ^j ∂uniform) = _
  rw [integral_const_mul,lat_powers a hd hm]

private theorem pair_transverse (hd : Module.finrank ℝ E = m) (hm : 3 ≤ m)
    (g : Directions E → E) (hg : Measurable g) (hb : ∀ u, ‖g u‖ ≤ 3) :
    (∫ uv, ⟪(uv.2:E) - q • (uv.1:E),g uv.1⟫_ℝ^2 ∂(frameSource a).map (pairSample a hq)) ≤
      9*(1-q^2)/((m:ℝ)-1) := by
  let π := (frameSource a).map (pairSample a hq)
  have : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (pairSample_meas a hq).aemeasurable).mpr inferInstance
  let F (uv : DirPair E) := ⟪(uv.2:E) - q • (uv.1:E),g uv.1⟫_ℝ^2
  have hi : Integrable F π := by
    refine Integrable.of_bound (by unfold F; fun_prop) ((1+‖q‖)^2 * 3^2)
      (Eventually.of_forall fun uv => ?_)
    have hs : ‖(uv.2:E) - q • (uv.1:E)‖ ≤ 1+‖q‖ := by
      apply (norm_sub_le _ _).trans_eq
      rw [norm_smul,uv.2.property,uv.1.property,mul_one]
    unfold F
    rw [norm_pow, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul hs (hb _) (norm_nonneg _) (by positivity))) _
  have hmp : MeasurePreserving (pairSample a hq) (frameSource a) π :=
    ⟨pairSample_meas a hq,rfl⟩
  have hc := hmp.integrable_comp_of_integrable hi
  rw [integral_map hmp.measurable.aemeasurable hi.aestronglyMeasurable]
  refine (integral_prod (F ∘ pairSample a hq) hc).trans_le ?_
  have h := integral_mono hc.integral_prod_left (integrable_const (9*(1-q^2)/((m:ℝ)-1)))
    (fun u => lat_second a hd hm hq u (g u) (hb u))
  simpa only [integral_const, probReal_univ,one_smul] using h

/-- Existence of the exchangeable latitude pair with its conditional
power integrals and the bound for transverse tests. -/
theorem sphere_pair (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m) {t : ℝ}
    (ht : t ∈ Icc (-1:ℝ) 1) :
    ∃ π : Measure (Directions E × Directions E), IsProbabilityMeasure π ∧
      MeasurePreserving Prod.fst π uniform ∧ MeasurePreserving Prod.swap π π ∧
      (∀ (w : E) (j : ℕ) (f : Directions E → ℝ), Integrable f uniform →
        (∫ uv, f uv.1 * ⟪(uv.2:E),w⟫_ℝ^j ∂π) =
          ∫ u : Directions E, f u * (∫ y, (-t*⟪(u:E),w⟫_ℝ +
            Real.sqrt (1-t^2)*Real.sqrt (‖w‖^2-⟪(u:E),w⟫_ℝ^2)*y)^j
              ∂coordLaw ((m:ℝ)-1)) ∂uniform) ∧
      (∀ g : Directions E → E, Measurable g → (∀ u, ‖g u‖ ≤ 3) →
        (∫ uv, ⟪(uv.2:E) - (-t) • (uv.1:E),g uv.1⟫_ℝ^2 ∂π) ≤ 9*(1-(-t)^2)/((m:ℝ)-1)) := by
  let b := direction (0:E)
  have he := plane_rank b hd (by omega)
  have : Nontrivial (plane b) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  have h : (-t)^2 ≤ 1 := by nlinarith [ht.1,ht.2]
  let π := (frameSource b).map (pairSample b h)
  have prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (pairSample_meas b h).aemeasurable).mpr inferInstance
  refine ⟨π,prob,pair_first b h,invariant_pair_swap hd (by omega) (pair_rotate b h),?_,
    pair_transverse b h hd (by omega)⟩
  intro w j f hf
  simpa only [neg_sq] using pair_powers b h hd (by omega) w j f hf

end
end BorsukParity.SphereLaw
