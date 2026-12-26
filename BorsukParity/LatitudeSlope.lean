module

public import BorsukParity.LatitudeRecurrence

@[expose] public section

/-! Slope at correlation one. The recurrence differentiates term by
term after division by 1−c. No differentiation under an integral is
needed at this singular endpoint. -/

open MeasureTheory Set Filter
open scoped Topology

namespace BorsukParity
open SphereLaw

variable {m t : ℝ}

noncomputable def latSlope (m : ℝ) (j : ℕ) (c : ℝ) :=
  (1 - latitudeEigen m (-c) j) / (1-c)

noncomputable def latRate (m : ℝ) (j : ℕ) := (j:ℝ)*(j+m-2:ℝ)/(m-1)

theorem eigen_zero (hm : 13 ≤ m) (t : ℝ) : latitudeEigen m t 0 = 1 := by
  have := coord_probability (by linarith : 2 ≤ m-1)
  simp [latitudeEigen]

theorem eigen_one (hm : 13 ≤ m) (t : ℝ) : latitudeEigen m t 1 = -t := by
  have := coord_probability (by linarith : 2 ≤ m-1)
  simp [latitudeEigen,balancedEigenBase]

private theorem slope_step (hm : 13 ≤ m) (j : ℕ) {c : ℝ} (hc : c ∈ Ioo (0:ℝ) 1) :
    latSlope m (j+2) c =
      ((2*(j:ℝ)+m)*(1+c*latSlope m (j+1) c) - ((j:ℝ)+1)*latSlope m j c) /
        ((j:ℝ)+m-1) := by
  have h := latitude_recurrence hm (show (-c)^2 ≤ 1 from by nlinarith [hc.1,hc.2]) j
  rw [neg_neg] at h
  have hd : 0 < (j:ℝ)+m-1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hp : 0 < 1-c := sub_pos.mpr hc.2
  unfold latSlope
  field_simp
  linarith only [h]

theorem latSlope_tendsto (hm : 13 ≤ m) (j : ℕ) :
    Tendsto (latSlope m j) (𝓝[<] 1) (𝓝 (latRate m j)) := by
  induction j using Nat.twoStepInduction with
  | zero =>
    have h0 : latSlope m 0 = fun _ => 0 := by funext c; simp [latSlope,eigen_zero hm]
    rw [h0,show latRate m 0 = 0 by simp [latRate]]
    exact tendsto_const_nhds
  | one =>
    have h1 : latRate m 1 = 1 := by
      unfold latRate
      norm_num
      have : 0 < m-1 := by linarith
      field_simp
      ring
    rw [h1]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with c hc
    rw [latSlope,eigen_one hm,neg_neg,div_self (sub_pos.mpr hc).ne']
  | more j h₀ h₁ =>
    have hc : Tendsto (fun c : ℝ => c) (𝓝[<] 1) (𝓝 1) := tendsto_nhdsWithin_of_tendsto_nhds
      tendsto_id
    have hd : 0 < (j:ℝ)+m-1 := by linarith [Nat.cast_nonneg (α := ℝ) j]
    have he : latRate m (j+2) =
        ((2*(j:ℝ)+m)*(1+1*latRate m (j+1)) - ((j:ℝ)+1)*latRate m j) / ((j:ℝ)+m-1) := by
      unfold latRate
      push_cast
      have : 0 < m-1 := by linarith
      field_simp
      ring
    rw [he]
    refine Tendsto.congr' ?_ (((tendsto_const_nhds.mul (tendsto_const_nhds.add
      (hc.mul h₁))).sub (tendsto_const_nhds.mul h₀)).div_const _)
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with c h
    exact (slope_step hm j h).symm

end BorsukParity
