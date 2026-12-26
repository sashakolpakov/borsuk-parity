module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Average
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section

open MeasureTheory

namespace BorsukParity

/-- The sampling step of §8. A single trial fails at each center with
probability at most 1 - P. Some list of n trials leaves a set of centers
of measure at most (1 - P)^n where every trial fails. -/
theorem exists_sample_bound {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
    {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (bad : U → V → Prop) (hbad : MeasurableSet {p : U × V | bad p.1 p.2})
    {P : ℝ} (hp : 0 ≤ P) (hp' : P ≤ 1)
    (hgood : ∀ v, μ.real {u | bad u v} ≤ 1 - P) (n : ℕ) :
    ∃ w : Fin n → U, ν.real {v | ∀ i, bad (w i) v} ≤ (1 - P) ^ n := by
  have hq : 1 - P ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp', sub_le_self _ hp⟩
  let ρ : Measure (Fin n → U) := Measure.pi fun _ => μ
  let E : Set ((Fin n → U) × V) := {p | ∀ i, bad (p.1 i) p.2}
  have hE : MeasurableSet E := by
    unfold E
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hproj : Measurable (fun p : (Fin n → U) × V => (p.1 i, p.2)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
    exact hbad.preimage hproj
  -- For a fixed center the section is a product of n identical events.
  have hsection (v : V) :
      ρ ((fun w => (w, v)) ⁻¹' E) ≤ ENNReal.ofReal ((1 - P) ^ n) := by
    have he : (fun w => (w, v)) ⁻¹' E =
        Set.pi Set.univ (fun _ : Fin n => {u | bad u v}) := by
      ext w
      simp [E]
    have hv : μ {u | bad u v} ≤ ENNReal.ofReal (1 - P) := by
      simpa only [ofReal_measureReal (measure_ne_top μ _)] using
        ENNReal.ofReal_le_ofReal (hgood v)
    unfold ρ
    rw [he, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.ofReal_pow hq.1]
    exact pow_le_pow_left₀ zero_le hv n
  -- Average over samples, then exchange the order to use the section bound.
  obtain ⟨w, hw⟩ := exists_le_lintegral (μ := ρ)
    (measurable_measure_prodMk_left (ν := ν) hE).aemeasurable
  rw [← Measure.prod_apply hE, Measure.prod_apply_symm hE] at hw
  have h := hw.trans (lintegral_mono hsection)
  rw [lintegral_const, measure_univ, mul_one] at h
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rw [ENNReal.toReal_ofReal (pow_nonneg hq.1 n)] at ht
  exact ⟨w, ht⟩

end BorsukParity
