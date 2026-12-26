module

public import BorsukParity.LatitudePolynomial
public import BorsukParity.DegreeExpansion
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-! The averaging operator is the adjoint of pullback to the first
coordinate followed, in the expression for its bilinear form, by pullback
to the second. Its symmetry follows from exchange of the two coordinates.
The conditional moment formula then gives a triangular action on powers
of linear scores with vector coefficients. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity.Spherical
noncomputable section
open SphereLaw

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

abbrev Space (E G : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup G] := Lp G 2 (uniform (E := E))

variable {π : Measure (Directions E × Directions E)}
    (hf : MeasurePreserving Prod.fst π uniform)
    (hs : MeasurePreserving Prod.swap π π)

def average (G : Type) [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [FiniteDimensional ℝ G] (hf : MeasurePreserving Prod.fst π uniform)
    (hs : MeasurePreserving Prod.swap π π) : Space E G →L[ℝ] Space E G :=
  let P : Space E G →L[ℝ] Lp G 2 π :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.fst hf).toContinuousLinearMap
  let Q : Space E G →L[ℝ] Lp G 2 π :=
    (Lp.compMeasurePreservingₗᵢ ℝ Prod.snd (hf.comp hs)).toContinuousLinearMap
  P.adjoint.comp Q

theorem average_inner (x y : Space E G) :
    ⟪x,average G hf hs y⟫_ℝ = ∫ z, ⟪x z.1,y z.2⟫_ℝ ∂π := by
  unfold average
  rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_compMeasurePreserving x hf,
    Lp.coeFn_compMeasurePreserving y (show MeasurePreserving Prod.snd π uniform from hf.comp hs)]
    with z hx hy
  exact congrArg₂ (inner ℝ) hx hy

theorem average_symm (x y : Space E G) :
    ⟪average G hf hs x,y⟫_ℝ = ⟪x,average G hf hs y⟫_ℝ := by
  rw [real_inner_comm,average_inner,average_inner]
  let f (z : Directions E × Directions E) := ⟪x z.1,y z.2⟫_ℝ
  have hm : StronglyMeasurable f :=
    ((Lp.stronglyMeasurable x).comp_measurable measurable_fst).inner
      ((Lp.stronglyMeasurable y).comp_measurable measurable_snd)
  have he : (∫ z, f z.swap ∂π) = ∫ z, f z ∂π := by
    rw [← integral_map hs.measurable.aemeasurable hm.aestronglyMeasurable,hs.map_eq]
  exact (integral_congr_ae (Eventually.of_forall fun z => real_inner_comm _ _)).trans he

omit [FiniteDimensional ℝ G] in
theorem power_mem (j : ℕ) (i : E × G) :
    MemLp (fun u : Directions E => ⟪(u:E),i.1⟫_ℝ ^ j • i.2) 2 uniform := by
  refine MemLp.of_bound (by fun_prop) (‖i.1‖^j * ‖i.2‖) (Eventually.of_forall fun u => ?_)
  rw [norm_smul,norm_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    ((norm_inner_le_norm (𝕜 := ℝ) (u:E) i.1).trans_eq (by rw [u.property,one_mul])) _)
    (norm_nonneg _)

def power (j : ℕ) (i : E × G) : Space E G := (power_mem j i).toLp _

omit [FiniteDimensional ℝ G] in
theorem power_ae (j : ℕ) (i : E × G) :
    power j i =ᵐ[uniform] fun u : Directions E => ⟪(u:E),i.1⟫_ℝ ^ j • i.2 :=
  (power_mem j i).coeFn_toLp

omit [FiniteDimensional ℝ G] in
theorem power_inner (x : Space E G) (j : ℕ) (i : E × G) :
    ⟪x,power j i⟫_ℝ = ∫ u : Directions E, ⟪x u,i.2⟫_ℝ * ⟪(u:E),i.1⟫_ℝ ^ j ∂uniform := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [power_ae j i] with u hu
  rw [hu,real_inner_smul_right,mul_comm]

theorem average_power (x : Space E G) (j : ℕ) (i : E × G) :
    ⟪x,average G hf hs (power j i)⟫_ℝ =
      ∫ z, ⟪x z.1,i.2⟫_ℝ * ⟪(z.2:E),i.1⟫_ℝ ^ j ∂π := by
  rw [average_inner]
  have h₂ : MeasurePreserving Prod.snd π uniform := hf.comp hs
  apply integral_congr_ae
  filter_upwards [h₂.quasiMeasurePreserving.ae (power_ae j i)] with z hz
  rw [hz,real_inner_smul_right,mul_comm]

omit [FiniteDimensional ℝ G] in
private theorem combination (x : Space E G) (j : ℕ) (i : E × G) (a : ℝ) (c : ℕ → ℝ) :
    ⟪x, a • power j i + ∑ k ∈ Finset.range j, c k • power k i⟫_ℝ =
      ∫ u : Directions E, ⟪x u,i.2⟫_ℝ *
        (a*⟪(u:E),i.1⟫_ℝ^j + ∑ k ∈ Finset.range j, c k * ⟪(u:E),i.1⟫_ℝ^k) ∂uniform := by
  let g (k) := c k • power k i
  rw [L2.inner_def]
  apply integral_congr_ae
  have hterm (k) : g k =ᵐ[uniform]
      fun u : Directions E => (c k * ⟪(u:E),i.1⟫_ℝ^k) • i.2 := by
    filter_upwards [Lp.coeFn_smul (c k) (power k i),power_ae k i] with u hs' hp
    unfold g
    rw [hs',Pi.smul_apply,hp,smul_smul]
  filter_upwards [Lp.coeFn_add (a • power j i) (∑ k ∈ Finset.range j, g k),
    Lp.coeFn_smul a (power j i),power_ae j i,Lp.coeFn_fun_finsetSum (Finset.range j) g,
    ae_all_iff.mpr hterm] with u hsum ha hj hg hu
  change ⟪x u,(a • power j i + ∑ k ∈ Finset.range j, g k) u⟫_ℝ = _
  rw [hsum,Pi.add_apply,ha,Pi.smul_apply,hj,smul_smul,hg]
  simp_rw [hu]
  rw [← Finset.sum_smul,← add_smul,real_inner_smul_right,mul_comm]

/-- Only scalar mixed moments are needed to determine the operator on
the vector-valued generators. -/
def MixedMoments (π : Measure (Directions E × Directions E)) (m t : ℝ) : Prop :=
  ∀ (w : E) (j : ℕ) (f : Directions E → ℝ), Integrable f uniform →
    (∫ uv, f uv.1 * ⟪(uv.2:E),w⟫_ℝ^j ∂π) =
      ∫ u : Directions E, f u * (∫ y, (-t*⟪(u:E),w⟫_ℝ +
        Real.sqrt (1-t^2)*Real.sqrt (‖w‖^2-⟪(u:E),w⟫_ℝ^2)*y)^j ∂coordLaw (m-1)) ∂uniform

theorem triangular {m t : ℝ} (hm : 13 ≤ m) (ht : t ∈ Icc (-1:ℝ) 1)
    (hπ : MixedMoments π m t) (j : ℕ) (i : E × G) :
    average G hf hs (power j i) - latitudeEigen m t j • power j i ∈
      Degree.below power j := by
  obtain ⟨c,hc⟩ := latitude_polynomial hm ht j (‖i.1‖^2)
  have he : average G hf hs (power j i) = latitudeEigen m t j • power j i +
      ∑ k ∈ Finset.range j, c k • power k i := by
    apply ext_inner_left ℝ
    intro x
    rw [average_power,combination,hπ i.1 j (fun u => ⟪x u,i.2⟫_ℝ) (((Lp.memLp x).inner_const (𝕜 := ℝ) i.2).integrable (by norm_num))]
    apply integral_congr_ae
    filter_upwards with u
    have h : ⟪(u:E),i.1⟫_ℝ^2 ≤ ‖i.1‖^2 := by
      rw [← sq_abs,← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _)
        ((norm_inner_le_norm (𝕜 := ℝ) (u:E) i.1).trans_eq (by rw [u.property,one_mul])) _
    rw [hc _ h]
  rw [he,add_sub_cancel_left]
  exact Submodule.sum_mem _ fun k hk =>
    Submodule.smul_mem _ _ (Degree.gen power (Finset.mem_range.mp hk) _)

end
end BorsukParity.Spherical
