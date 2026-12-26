module

public import BorsukParity.SphereBands
public import BorsukParity.LatitudeSlope

@[expose] public section

/-! The infinitesimal change of latitude averaging against polynomial
test fields. A test of bounded degree makes the calculation a finite
sum even when the other field is only square integrable. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

namespace BorsukParity.Spherical
open SphereLaw

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

noncomputable def cut (n : ℕ) (d : ℕ → ℝ) (x : Space E G) :=
  ∑ i ∈ Finset.range n, d i • band i x

theorem inner_cut {j n : ℕ} (hjn : j < n) (d : ℕ → ℝ) {x : Space E G}
    (hx : x ∈ Degree.layer power j) (y : Space E G) :
    ⟪x,cut n d y⟫_ℝ = d j * ⟪x,y⟫_ℝ := by
  rw [cut,inner_sum,Finset.sum_eq_single_of_mem j (Finset.mem_range.mpr hjn),
    real_inner_smul_right, inner_band hx]
  intro i _ hi
  have hz : ⟪x,band i y⟫_ℝ = 0 :=
    Degree.ortho power (Ne.symm hi) ⟨x,hx⟩ ⟨_,band_mem i y⟩
  rw [real_inner_smul_right,hz,mul_zero]

theorem below_ext {n : ℕ} {z : Space E G}
    (h : ∀ j < n, ∀ x ∈ Degree.layer power j, ⟪x,z⟫_ℝ = 0)
    {x : Space E G} (hx : x ∈ Degree.below power n) : ⟪x,z⟫_ℝ = 0 := by
  induction n generalizing x with
  | zero =>
    rw [Degree.below_zero,Submodule.mem_bot] at hx
    rw [hx,inner_zero_left]
  | succ n ih =>
    let P := (Degree.below power n).starProjection x
    have hp : P ∈ Degree.below power n := Submodule.starProjection_apply_mem _ _
    have hx' : x-P ∈ Degree.layer power n :=
      ⟨Submodule.sub_mem _ hx (Degree.mono power (Nat.le_succ n) hp),
        Submodule.sub_starProjection_mem_orthogonal _⟩
    have he := h n (by omega) _ hx'
    rwa [inner_sub_left,ih (fun i hi => h i (by omega)) hp,sub_zero] at he

variable {m c : ℝ}

theorem cut_tendsto (hm : 13 ≤ m) (n : ℕ) (x : Space E G) :
    Tendsto (fun c => cut n (fun i => latSlope m i c) x) (𝓝[<] 1)
      (𝓝 (cut n (latRate m) x)) := by
  unfold cut
  exact tendsto_finsetSum _ fun i _ => (latSlope_tendsto hm i).smul tendsto_const_nhds

theorem test_average {π : Measure (Directions E × Directions E)}
    (hf : MeasurePreserving Prod.fst π uniform)
    (hs : MeasurePreserving Prod.swap π π)
    (hm : 13 ≤ m) (hc : c ∈ Ioo (0:ℝ) 1) (hπ : MixedMoments π m (-c))
    {n : ℕ} {x : Space E G} (hx : x ∈ Degree.below power n) (y : Space E G) :
    ⟪x,average G hf hs y⟫_ℝ =
      ⟪x,y⟫_ℝ - (1-c)*⟪x,cut n (fun i => latSlope m i c) y⟫_ℝ := by
  rw [← real_inner_smul_right,← inner_sub_right,← sub_eq_zero,← inner_sub_right]
  refine below_ext ?_ hx
  intro j hj v hv
  have ht : -c ∈ Icc (-1:ℝ) 1 := by constructor <;> linarith [hc.1,hc.2]
  have he := Degree.eigen power (average_symm (G := G) hf hs)
    (triangular hf hs hm ht hπ) j hv
  rw [inner_sub_right,← average_symm,he,real_inner_smul_left,
    inner_sub_right,real_inner_smul_right,inner_cut hj _ hv,latSlope]
  have : 0 < 1-c := sub_pos.mpr hc.2
  field_simp
  ring

end BorsukParity.Spherical
