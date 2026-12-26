module

public import BorsukParity.BalancedTrials
public import BorsukParity.NarrowCap
public import BorsukParity.MultiCover
public import BorsukParity.PairPolars

@[expose] public section

/-! The two-polar and balanced partition criteria with the spherical
measures constructed from volume. CertifiedBounds supplies the success
probability for every patch in the tables. -/

open Set Metric Bornology MeasureTheory BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.TrialData

open SphereLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  [Nontrivial E] {c t q s : ℝ} {X : Set E}

private theorem row_center (a : Row) (ha : 4*a.radius < 10^8) :
    ∃ θ : ℝ, 0 < θ ∧ θ^2 + a.radiusReal^2 = 1 := by
  have hu : (4:ℝ) * a.radius < 10^8 := by exact_mod_cast ha
  have hr : a.radiusReal < 1/4 := by unfold Row.radiusReal; linarith
  have hr' : 0 ≤ a.radiusReal := by unfold Row.radiusReal; positivity
  have hp : 0 < 1 - a.radiusReal^2 := by nlinarith
  exact ⟨Real.sqrt (1-a.radiusReal^2), Real.sqrt_pos.mpr hp, by
    rw [Real.sq_sqrt hp.le]; ring⟩

private theorem small_radius (a : Row) (ha : 8*a.radius ≤ 10^8) : a.radiusReal ≤ 1/8 := by
  have hu : (8:ℝ) * a.radius ≤ 10^8 := by exact_mod_cast ha
  unfold Row.radiusReal
  linarith

/-- For the two-polar method only the finite patch estimate remains. -/
theorem table_partition_uniform_polar (a : Row) (ha : a ∈ rows) (hd : Module.finrank ℝ E = a.d)
    (hp : PairedPatchBound (uniform (E := E)) a.radiusReal a.successReal)
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X a.pieces := by
  have hd' := row_dim a ha
  have hdℝ : (2:ℝ) ≤ a.d := by exact_mod_cast hd'
  have hK : 0 ≤ 2 / mass a.d := le_trans (by norm_num) (normalizer_lower hdℝ)
  obtain ⟨_,hr,hr',hs,_⟩ := all_valid a ha
  obtain ⟨θ,hθ,h⟩ := row_center a hr'
  have h₁ : a.successReal ≤ 1 := by
    rw [Row.successReal, div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast hs
  have hr₀ : 0 < a.radiusReal := by unfold Row.radiusReal; positivity
  have hr₁ : a.radiusReal ≤ 1/8 := by
    have : ∀ b ∈ rows, 8*b.radius ≤ 10^8 := by decide +kernel
    exact small_radius a (this a ha)
  refine table_partition (μ := uniform) (ν := uniform) (c := θ) a ha hd
    (fun _ hX hdiam => patch_probability_of_finite_pair (ν := fun p => fiberLaw p hd hd')
      (one_lt_two.trans_le hdℝ) hK (fun p => fiber_cotangent p hd hd') hr₁ hp h₁ h hX hdiam)
    ?_ hb hpos
  intro u hu
  exact (narrow_cap a ha hθ h).trans_eq (capPair_integral (one_lt_two.trans_le hdℝ)
    hK (fiber_cotangent ⟨u,hu⟩ hd hd') hθ hr₀ h).symm

/-- A spectral inequality for the actual normalized tangent distribution
and one real tail comparison suffice for the balanced method. -/
theorem table_partition_uniform_balanced (a : Row) (ha : a ∈ rows)
    (hd : Module.finrank ℝ E = a.d)
    (hc : 0 < c) (hc' : c ≤ 1 - (1+2*a.radiusReal)^2/2) (ht : 0 < t+c)
    (hs : 0 < s) (hs' : ((a.d : ℝ)-1)/a.d ≤ 2*s^2)
    (hq : 0 < q) (hq' : q^2 + (a.radiusReal+s)^2 ≤ 1)
    (hspec : ∀ (p : Directions E) (g : TangentDirections p → E) (z : ℝ),
      Measurable g → (Set.range g).Finite → (∀ u, ‖g u‖ = 1) →
      (∀ u v, c ≤ ⟪g u, g v⟫_ℝ) →
      (∫ u, g u ∂fiberLaw p hd (row_dim a ha)) = z • (p : E) →
      c ≤ z^2 + c*(1-z^2) -
        (t+c)*(∫ u, ⟪(u : E), g u⟫_ℝ ∂fiberLaw p hd (row_dim a ha))^2)
    (hP : a.successReal/2 ≤ q / (2 * Real.sqrt ((t+c)/(1+t))) *
      balancedCap a.d (2 / mass a.d) (Real.sqrt ((1-c)/(t+c))))
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X a.pieces := by
  have hd' := row_dim a ha
  have hK := normalizer_lower (show (2:ℝ) ≤ a.d by exact_mod_cast hd')
  obtain ⟨θ,hθ,hr⟩ := row_center a (all_valid a ha).2.2.1
  exact table_partition_of_balanced (μ := uniform) (ν := fun p => fiberLaw p hd hd')
    a ha hd hθ hr hc hc' ht hs hs' hq hq' (le_trans (by norm_num) hK)
    (fun p => fiber_cotangent p hd hd') hspec hP (narrow_cap a ha hθ hr) hb hpos

/-- All 44 multiplicity rows use the same patch estimate. The cap input
is discharged using the certified lower bounds for those radii. -/
theorem table_multicover_uniform_polar (a : Multiple) (ha : a ∈ multiRows)
    (hd : Module.finrank ℝ E = a.row.d)
    (hp : PairedPatchBound (uniform (E := E)) a.row.radiusReal a.row.successReal)
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictMultiCover X a.s a.row.pieces := by
  obtain ⟨_,_,_,hr,hr',hs,_⟩ := multi_valid a ha
  obtain ⟨θ,hθ,h⟩ := row_center a.row hr'
  have h₁ : a.row.successReal ≤ 1 := by
    rw [Row.successReal, div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast hs.le
  have hd' : 2 ≤ a.row.d := by
    have : ∀ b ∈ multiRows, 2 ≤ b.row.d := by decide +kernel
    exact this a ha
  have hdℝ : (2:ℝ) ≤ a.row.d := by exact_mod_cast hd'
  have hK := normalizer_lower hdℝ
  have hr₀ : 0 < a.row.radiusReal := by unfold Row.radiusReal; positivity
  have hr₁ : a.row.radiusReal ≤ 1/8 := by
    have : ∀ b ∈ multiRows, 8*b.row.radius ≤ 10^8 := by decide +kernel
    exact small_radius a.row (this a ha)
  refine table_multicover (μ := uniform) (ν := uniform) (c := θ) a ha hd
    (fun _ hX hdiam => patch_probability_of_finite_pair (ν := fun p => fiberLaw p hd hd')
      (one_lt_two.trans_le hdℝ) (le_trans (by norm_num) hK)
      (fun p => fiber_cotangent p hd hd') hr₁ hp h₁ h hX hdiam)
    ?_ hb hpos
  intro u hu
  exact (multi_narrow_cap a ha hθ h).trans_eq (capPair_integral (one_lt_two.trans_le hdℝ)
    (le_trans (by norm_num) hK) (fiber_cotangent ⟨u,hu⟩ hd hd') hθ hr₀ h).symm

end BorsukParity.TrialData
