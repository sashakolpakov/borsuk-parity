module

public import BorsukParity.PolarIntegral
public import Mathlib.MeasureTheory.Measure.Continuity

@[expose] public section

/-! Passing from finite to compact contact sets in §14. The open
polars of a finite exhaustion can converge to a set containing some
boundary directions. Each meridian sees at most one such coordinate. -/

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure (Directions E)}
  {p : Directions E} {ν : Measure (TangentDirections p)}
  {d K : ℝ} {A : Set E}

/-- Any measurable subset of the closed polar has mass at most that
of the open polar, as long as the contacts lie in an open hemisphere. -/
theorem polar_boundary_null (hd : 1 < d) (hK : 0 ≤ K) (hlaw : HasCotangentLaw μ p ν d K)
    (hA : IsCompact A) (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < ⟪(p : E), a⟫_ℝ)
    {S : Set (Directions E)} (hS : MeasurableSet S)
    (hs : ∀ w ∈ S, ∀ a ∈ A, 0 ≤ ⟪(w : E), a⟫_ℝ) :
    μ S ≤ μ (positivePolar A) := by
  have := finite_cotangentLaw hd hK
  have hm := (continuous_meridian p).measurable
  have ho := (isOpen_positivePolar hA).measurableSet
  rw [← hlaw, Measure.map_apply hm hS, Measure.map_apply hm ho,
    Measure.prod_apply (hS.preimage hm), Measure.prod_apply (ho.preimage hm)]
  refine lintegral_mono fun u => ?_
  have he : Prod.mk u ⁻¹' (meridian p ⁻¹' positivePolar A) = Ioi (polarSlope A p u) :=
    Set.ext fun t => meridian_mem_polar_iff hA hne hpos u t
  have hnull : cotangentLaw d K {polarSlope A p u} = 0 := by
    exact withDensity_absolutelyContinuous _ _ (measure_singleton _)
  rw [he, measure_congr (Ioi_ae_eq_Ici' hnull)]
  apply measure_mono
  intro t ht
  apply csSup_le (hne.image _)
  rintro _ ⟨a, ha, rfl⟩
  have hn := hs _ ht a ha
  change 0 ≤ ⟪(Real.sqrt (1+t^2))⁻¹ • (t • (p : E) - (u : E)), a⟫_ℝ at hn
  rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
    mul_nonneg_iff_of_pos_left (by positivity), sub_nonneg] at hn
  exact (div_le_iff₀ (hpos a ha)).mpr hn

/-- A lower bound uniform over nonempty finite subsets passes to the
whole compact set, with the strict inequality in the polar unchanged. -/
theorem polar_bound_of_finite [SecondCountableTopology E] [IsFiniteMeasure μ]
    (hd : 1 < d) (hK : 0 ≤ K) (hlaw : HasCotangentLaw μ p ν d K)
    (hA : IsCompact A) (hne : A.Nonempty) (hpos : ∀ a ∈ A, 0 < ⟪(p : E), a⟫_ℝ)
    {P : ℝ} (h : ∀ B ⊆ A, B.Finite → B.Nonempty → P ≤ μ.real (positivePolar B)) :
    P ≤ μ.real (positivePolar A) := by
  have : Nonempty A := hne.to_subtype
  let f (n : ℕ) : E := denseSeq A n
  let B (n : ℕ) := f '' Iic n
  let U (n : ℕ) := positivePolar (B n)
  have hB (n) : B n ⊆ A := by
    rintro _ ⟨i, _, rfl⟩
    exact (denseSeq A i).property
  have hf (n) : (B n).Finite := (finite_Iic n).image f
  have hm (n) : MeasurableSet (U n) :=
    (isOpen_positivePolar (hf n).isCompact).measurableSet
  have hanti : Antitone U := by
    intro m n hmn w hw a ha
    exact hw a (image_mono (Iic_subset_Iic.mpr hmn) ha)
  have hs : μ (⋂ n, U n) ≤ μ (positivePolar A) := by
    apply polar_boundary_null hd hK hlaw hA hne hpos (MeasurableSet.iInter hm)
    intro w hw a ha
    refine (denseRange_denseSeq A).induction_on (p := fun x : A => 0 ≤ ⟪(w : E), (x : E)⟫_ℝ)
      ⟨a, ha⟩ (isClosed_le continuous_const (continuous_const.inner continuous_subtype_val)) ?_
    exact fun n => (mem_iInter.mp hw n (f n) ⟨n, self_mem_Iic, rfl⟩).le
  apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mp
  refine le_trans ?_ hs
  rw [hanti.measure_iInter (fun n => (hm n).nullMeasurableSet) ⟨0, measure_ne_top _ _⟩]
  exact le_iInf fun n => (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)).mpr
    (h (B n) (hB n) (hf n) ⟨f n, n, self_mem_Iic, rfl⟩)

end BorsukParity
