module

public import BorsukParity.SupportCovariance

@[expose] public section

/-! A finite-difference estimate for the support function. Freezing
the maximizing point at the first direction leaves a nonnegative
error in the second support value. Its mean follows from the first
latitude moment, and its contribution to any bounded test is therefore
smaller than the leading term as the two directions approach. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.Spherical
open SphereLaw
noncomputable section

private theorem weighted_gap {Ω : Type} [MeasurableSpace Ω] {π : Measure Ω}
    {H G L : Ω → ℝ} {D : ℝ} (hH : Integrable H π) (hG : Integrable G π)
    (hL : Measurable L) (hb : ∀ᵐ z ∂π, ‖L z‖ ≤ D) (hmax : ∀ z, G z ≤ H z) :
    |(∫ z, L z * H z ∂π) - (∫ z, L z * G z ∂π)| ≤
      D * ((∫ z, H z ∂π) - (∫ z, G z ∂π)) := by
  rw [← Real.norm_eq_abs, ← integral_sub (hH.bdd_mul hL.aestronglyMeasurable hb)
    (hG.bdd_mul hL.aestronglyMeasurable hb), ← integral_sub hH hG, ← integral_const_mul]
  apply norm_integral_le_of_norm_le ((hH.sub hG).const_mul D)
  filter_upwards [hb] with z hz
  rw [← mul_sub,norm_mul,Real.norm_eq_abs (H z - G z),abs_of_nonneg (sub_nonneg.mpr (hmax z))]
  exact mul_le_mul_of_nonneg_right hz (sub_nonneg.mpr (hmax z))

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {m : ℕ} {c : ℝ}

private theorem pair_integral (b : Directions E) [Nontrivial (plane b)] (hc : c^2 ≤ 1)
    {F : DirPair E → ℝ} (hf : Integrable F ((frameSource b).map (pairSample b hc))) :
    (∫ uv, F uv ∂(frameSource b).map (pairSample b hc)) =
      ∫ u, (∫ v, F (pairSample b hc (u,v)) ∂uniform) ∂uniform := by
  have hmp : MeasurePreserving (pairSample b hc) (frameSource b)
      ((frameSource b).map (pairSample b hc)) := ⟨pairSample_meas b hc,rfl⟩
  rw [integral_map hmp.measurable.aemeasurable hf.aestronglyMeasurable]
  exact integral_prod (F ∘ pairSample b hc) (hmp.integrable_comp_of_integrable hf)

private theorem pair_angle (b : Directions E) [Nontrivial (plane b)] (hc : c^2 ≤ 1) :
    ∀ᵐ uv ∂(frameSource b).map (pairSample b hc), ⟪(uv.1:E),(uv.2:E)⟫_ℝ = c := by
  apply (ae_map_iff (pairSample_meas b hc).aemeasurable
    (measurableSet_eq_fun (by fun_prop) measurable_const :
      MeasurableSet {uv : DirPair E | ⟪(uv.1:E),(uv.2:E)⟫_ℝ = c})).mpr
  filter_upwards with z
  change ⟪(z.1:E),lat b c z⟫_ℝ = c
  rw [lat,latitudeMix,inner_add_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_self_eq_norm_sq,z.1.property,equator_perp]
  ring

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem tangent_bound {π : Measure (DirPair E)} {K : ℝ}
    (hangle : ∀ᵐ uv ∂π, ⟪(uv.1:E),(uv.2:E)⟫_ℝ = c)
    {X : Directions E → E} (hX : ∀ u, ‖X u‖ ≤ K) :
    ∀ᵐ uv ∂π, ‖⟪X uv.1,(uv.2:E) - c • (uv.1:E)⟫_ℝ‖ ≤ K * Real.sqrt (1-c^2) := by
  filter_upwards [hangle] with uv he
  have hn : ‖(uv.2:E) - c • (uv.1:E)‖ = Real.sqrt (1-c^2) := by
    rw [← Real.sqrt_sq (norm_nonneg (_ - _)), norm_sub_sq_real, uv.2.property, norm_smul,
      uv.1.property, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right,
      real_inner_comm, he]
    ring_nf
  refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
  rw [hn]
  exact mul_le_mul_of_nonneg_right (hX _) (Real.sqrt_nonneg _)

/-- The error in testing the latitude difference against a bounded
field is at most K times the transverse length times the mean slack. -/
theorem support_difference (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m)
    (hc : c ∈ Icc (0:ℝ) 1) :
    ∃ π : Measure (Directions E × Directions E), IsProbabilityMeasure π ∧
      MeasurePreserving Prod.fst π uniform ∧ MeasurePreserving Prod.swap π π ∧
      MixedMoments π (m:ℝ) (-c) ∧ (∀ᵐ uv ∂π, ⟪(uv.1:E),(uv.2:E)⟫_ℝ = c) ∧
      ∀ a : Directions E → E, Measurable a → (range a).Finite →
        (∀ u v : Directions E, ⟪(u:E),a v⟫_ℝ ≤ ⟪(u:E),a u⟫_ℝ) →
        ∀ (X : Directions E → E) (K : ℝ), Measurable X → (∀ u, ‖X u‖ ≤ K) →
        let h (u : Directions E) := ⟪(u:E),a u⟫_ℝ
        |(∫ uv, ⟪X uv.1,(uv.2:E) - c • (uv.1:E)⟫_ℝ * h uv.2 ∂π) -
          (1-c^2) / ((m:ℝ)-1) * (∫ u, ⟪X u,a u - h u • (u:E)⟫_ℝ ∂uniform)| ≤
            K * Real.sqrt (1-c^2) * (1-c) * (∫ u, h u ∂uniform) := by
  let b := direction (0:E)
  have he := plane_rank b hd (by omega)
  have : Nontrivial (plane b) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  have hc' : c^2 ≤ 1 := by nlinarith [hc.1,hc.2]
  let π := (frameSource b).map (pairSample b hc')
  have prob : IsProbabilityMeasure π :=
    (Measure.isProbabilityMeasure_map_iff (pairSample_meas b hc').aemeasurable).mpr inferInstance
  have hfst := pair_first b hc'
  have hswap := invariant_pair_swap hd (by omega) (pair_rotate b hc')
  have hsnd : MeasurePreserving Prod.snd π uniform := hfst.comp hswap
  have hangle := pair_angle b hc'
  refine ⟨π,prob,hfst,hswap,?_,hangle,?_⟩
  · intro w j f hf
    simpa only [neg_neg,neg_sq] using pair_powers b hc' hd (by omega) w j f hf
  intro a ma fa hmax X K mX hX h
  let G (uv : DirPair E) := ⟪(uv.2:E),a uv.1⟫_ℝ
  let L (uv : DirPair E) := ⟪X uv.1,(uv.2:E) - c • (uv.1:E)⟫_ℝ
  obtain ⟨A,hA⟩ := fa.isBounded.exists_norm_le
  have hb (u v : Directions E) : ‖⟪(u:E),a v⟫_ℝ‖ ≤ A := by
    refine (norm_inner_le_norm (𝕜 := ℝ) _ _).trans ?_
    rw [u.property,one_mul]
    exact hA _ (mem_range_self _)
  have hi : Integrable h uniform :=
    Integrable.of_bound (by unfold h; fun_prop) A (Eventually.of_forall fun u => hb u u)
  have hG : Integrable G π :=
    Integrable.of_bound (by unfold G; fun_prop) A (Eventually.of_forall fun uv => hb _ _)
  have hL : Measurable L := by unfold L; fun_prop
  have hL' : ∀ᵐ uv ∂π, ‖L uv‖ ≤ K * Real.sqrt (1-c^2) := tangent_bound hangle hX
  have hH : (∫ uv, h uv.2 ∂π) = ∫ u, h u ∂uniform := by
    rw [← hsnd.map_eq,integral_map hsnd.measurable.aemeasurable
      (show Measurable h by unfold h; fun_prop).aestronglyMeasurable]
  have hmean : (∫ uv, G uv ∂π) = c * ∫ u, h u ∂uniform := by
    rw [pair_integral b hc' hG,← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u => latitude_first b hd (by omega) c u (a u))
  have hcross : (∫ uv, L uv * G uv ∂π) =
      (1-c^2) / ((m:ℝ)-1) * (∫ u, ⟪X u,a u - h u • (u:E)⟫_ℝ ∂uniform) := by
    rw [pair_integral b hc' (hG.bdd_mul hL.aestronglyMeasurable hL'),← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun u =>
      latitude_cross b hd (by omega) hc' u (X u) (a u))
  have hgap := weighted_gap (hsnd.integrable_comp_of_integrable hi) hG hL hL'
    (fun uv => hmax uv.2 uv.1)
  rw [hcross,show (∫ uv, (h ∘ Prod.snd) uv ∂π) = ∫ u, h u ∂uniform from hH,hmean] at hgap
  exact hgap.trans_eq (by ring)

end
end BorsukParity.Spherical
