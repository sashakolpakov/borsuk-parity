module

public import BorsukParity.MultiBounds
public import BorsukParity.DoubleTrials
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

/-! Choose a single sample for all levels in §13. The charge is the
minimum of two affine bounds, so its integral is at most either bound
applied to the integral of the packing estimate. -/

open MeasureTheory Set
open scoped Classical

namespace BorsukParity.Multi
noncomputable section

variable {U V : Type*} [MeasurableSpace U] [MeasurableSpace V]
  {μ : Measure U} {ν : Measure V} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {n s : ℕ} {p C : ℝ}

private theorem charge_avg {g : U → ℝ} {b : ℝ} (hg : Integrable g μ)
    (hb : (∫ u, g u ∂μ) ≤ b) (hC : 0 < C) (D : ℕ) :
    Integrable (fun u => charge D (g u / C)) μ ∧
    (∫ u, charge D (g u / C) ∂μ) ≤ charge D (b / C) := by
  have h₁ := hg.div_const C
  have hc := integrable_const (μ := μ) (D:ℝ)
  have h₂ := (h₁.add hc).div_const 2
  have hi : Integrable (fun u => charge D (g u / C)) μ := h₁.inf h₂
  refine ⟨hi, le_min ((integral_mono hi h₁ (fun _ => min_le_left _ _)).trans ?_)
    ((integral_mono hi h₂ (fun _ => min_le_right _ _)).trans ?_)⟩
  · rw [integral_div]
    exact div_le_div_of_nonneg_right hb hC.le
  · simp only [Pi.add_apply, integral_div, integral_add h₁ hc, integral_const,
      probReal_univ, one_smul]
    exact div_le_div_of_nonneg_right
      (add_le_add_left (div_le_div_of_nonneg_right hb hC.le) _) (by norm_num)

private theorem avg_section {E : Set (U × V)} {b : ℝ} (he : MeasurableSet E)
    (h : ∀ v, μ.real ((fun u => (u,v)) ⁻¹' E) ≤ b) :
    (∫ u, ν.real (Prod.mk u ⁻¹' E) ∂μ) ≤ b := by
  have hi := Measure.integrable_measure_prodMk_left (μ := ν) (ν := μ)
    (he.preimage measurable_swap) (measure_ne_top _ _)
  simp only [measureReal_def]
  rw [integral_toReal (measurable_measure_prodMk_left he).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _),
    ← Measure.prod_apply he, Measure.prod_apply_symm he,
    ← integral_toReal (measurable_measure_prodMk_right he).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
  exact (integral_mono hi (integrable_const b) h).trans_eq (by simp)

def badCenters (A B : V → Set U) (s j : ℕ) (w : Fin n → U) : Set V :=
  {v | short s j (hits (A v) w) (hits (B v) w)}

private theorem joint_hits {A : V → Set U} (ha : MeasurableSet {p : U × V | p.1 ∈ A p.2})
    (n : ℕ) : Measurable (fun p : (Fin n → U) × V => hits (A p.2) p.1) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have hproj : Measurable (fun p : (Fin n → U) × V => (p.1 i, p.2)) :=
    ((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd
  exact Measurable.ite (ha.preimage hproj) measurable_const measurable_const

theorem sample_budget {A B : V → Set U} (ha : MeasurableSet {p : U × V | p.1 ∈ A p.2})
    (hb : MeasurableSet {p : U × V | p.1 ∈ B p.2}) (hdis : ∀ v, Disjoint (A v) (B v))
    (hp : p ∈ Icc (0:ℝ) 1) (hg : ∀ v, μ.real (A v ∪ B v)ᶜ ≤ 1-p)
    (hC : 0 < C) (hs : 0 < s) (n D : ℕ) :
    ∃ w : Fin n → U, (∑ j ∈ Finset.range (2*s-1), charge D (ν.real (badCenters A B s j w) / C)) ≤
      budget n s D p C (2*s-1) := by
  let ρ : Measure (Fin n → U) := Measure.pi fun _ => μ
  let f (j : ℕ) (w : Fin n → U) := charge D (ν.real (badCenters A B s j w) / C)
  have havg (j : ℕ) (hj : j ∈ Finset.range (2*s-1)) :
      Integrable (f j) ρ ∧ (∫ w, f j w ∂ρ) ≤ charge D (tailBound n s p (j+1) / C) := by
    let E := {q : (Fin n → U) × V | q.2 ∈ badCenters A B s j q.1}
    have he : MeasurableSet E :=
      (Set.to_countable {a : ℕ × ℕ | short s j a.1 a.2}).measurableSet.preimage
        ((joint_hits ha n).prodMk (joint_hits hb n))
    refine charge_avg (Measure.integrable_measure_prodMk_left (μ := ρ) (ν := ν)
      he (measure_ne_top _ _)) (avg_section he ?_) hC D
    intro v
    have hm : Measurable (fun u : U => (u,v)) := measurable_id.prodMk measurable_const
    exact event_bound (A := A v) (B := B v) (ha.preimage hm) (hb.preimage hm)
      (hdis v) hp (hg v) hs (by have := Finset.mem_range.mp hj; omega) n
  obtain ⟨w, hw⟩ := exists_le_integral (integrable_finsetSum _ fun j hj => (havg j hj).1)
  rw [integral_finsetSum _ fun j hj => (havg j hj).1] at hw
  exact ⟨w, hw.trans (Finset.sum_le_sum fun j hj => (havg j hj).2)⟩

end
end BorsukParity.Multi
