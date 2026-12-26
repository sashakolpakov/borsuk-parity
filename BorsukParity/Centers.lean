module

public import BorsukParity.Nets
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! The center distribution for §13. We use the isodiametric inequality
only on the closed r-neighborhood of the compact set. -/

open Metric MeasureTheory ProbabilityTheory Set

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {m : Measure E} [m.IsAddHaarMeasure] {r : ℝ} {X : Set E}

def Isodiametric (m : Measure E) : Prop :=
  ∀ Y : Set E, IsCompact Y → ∀ b : ℝ, 0 < b → diam Y ≤ 2*b →
    m.real Y ≤ m.real (closedBall 0 b)

/-- Normalize volume on the thickened body. Every r-ball centered in X
then has mass at least the reciprocal of the volume factor in §13. -/
theorem center_law (hvol : Isodiametric m) (hr : 0 < r) (hX : IsCompact X)
    (hd : diam X = 1) :
    ∃ ν : Measure E, IsProbabilityMeasure ν ∧ ∀ x ∈ X,
      1 / (1 + 1/(2*r))^Module.finrank ℝ E ≤ ν.real (closedBall x r) := by
  let Y := cthickening r X
  have hY : IsCompact Y := hX.cthickening
  have hbound : diam Y ≤ 2*(r+1/2) :=
    (diam_cthickening_le X hr.le).trans (by linarith)
  have hmass := hvol Y hY (r+1/2) (by positivity) hbound
  have hne : X.Nonempty := by
    by_contra! he
    simp [he] at hd
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos : 0 < m Y := (measure_closedBall_pos m x₀ hr).trans_le
    (measure_mono (closedBall_subset_cthickening hx₀ r))
  have hreal : 0 < m.real Y := ENNReal.toReal_pos hpos.ne' hY.measure_lt_top.ne
  refine ⟨cond m Y, cond_isProbabilityMeasure_of_finite hpos.ne' hY.measure_lt_top.ne, ?_⟩
  intro x hx
  have he : (cond m Y).real (closedBall x r) = m.real (closedBall x r) / m.real Y := by
    rw [measureReal_def, cond_apply hY.measurableSet,
      inter_eq_self_of_subset_right (closedBall_subset_cthickening hx r),
      ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_inv_mul]
    rfl
  rw [he, div_le_div_iff₀ (by positivity) hreal, one_mul]
  apply hmass.trans
  rw [Measure.addHaar_real_closedBall' m _ (by positivity : 0 ≤ r+1/2),
    Measure.addHaar_real_closedBall' m x hr.le, mul_right_comm, ← mul_pow,
    show r*(1+1/(2*r)) = r+1/2 by field_simp]

end BorsukParity
