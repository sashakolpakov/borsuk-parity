module

public import BorsukParity.PatchHeight
public import BorsukParity.Pole
public import BorsukParity.CompactPolar

@[expose] public section

/-! From the spherical and spectral inputs of the balanced method to
the integer partition counts. The two remaining numerical comparisons
are inequalities for one-variable tail integrals. -/

open Set Metric Bornology MeasureTheory BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.TrialData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure (Directions E)} [IsProbabilityMeasure μ]
  {ν : ∀ p : Directions E, Measure (TangentDirections p)} [∀ p, IsProbabilityMeasure (ν p)]
  {c t K q s θ : ℝ} {X : Set E}

/-- The larger dimensions use one balanced pole on each side. The
spectral input concerns measurable *finite-valued* contact fields. -/
theorem table_partition_of_balanced (a : Row) (ha : a ∈ rows)
    (hd : Module.finrank ℝ E = a.d)
    (hθ : 0 < θ) (hr : θ^2 + a.radiusReal^2 = 1)
    (hc : 0 < c) (hc' : c ≤ 1 - (1+2*a.radiusReal)^2/2) (ht : 0 < t+c)
    (hs : 0 < s) (hs' : ((a.d : ℝ)-1)/a.d ≤ 2*s^2)
    (hq : 0 < q) (hq' : q^2 + (a.radiusReal+s)^2 ≤ 1)
    (hK : 0 ≤ K) (hlaw : ∀ p, HasCotangentLaw μ p (ν p) a.d K)
    (hspec : ∀ (p : Directions E) (g : TangentDirections p → E) (z : ℝ),
      Measurable g → (Set.range g).Finite → (∀ u, ‖g u‖ = 1) →
      (∀ u v, c ≤ ⟪g u, g v⟫_ℝ) → (∫ u, g u ∂ν p) = z • (p : E) →
      c ≤ z^2 + c*(1-z^2) - (t+c)*(∫ u, ⟪(u : E), g u⟫_ℝ ∂ν p)^2)
    (hP : a.successReal/2 ≤ q / (2 * Real.sqrt ((t+c)/(1+t))) *
      balancedCap a.d K (Real.sqrt ((1-c)/(t+c))))
    (hC : a.capReal ≤ balancedCap a.d K (θ/a.radiusReal))
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X a.pieces := by
  have hv := all_valid a ha
  have hd' : (2:ℝ) ≤ a.d := by
    have : ∀ b ∈ rows, 2 ≤ b.d := by decide +kernel
    exact_mod_cast this a ha
  have hr' : 0 < a.radiusReal := by
    have := hv.2.1
    unfold Row.radiusReal
    positivity
  refine table_partition_of_polar (μ := μ) a ha hd hK hθ hr
    (fun p => ⟨ν p, inferInstance, hlaw p⟩) ?_ hC hb hpos
  intro Y hY hdiam z hne
  let A := patchContacts Y z a.radiusReal
  have hpair : ∀ u ∈ A, ∀ v ∈ A, c ≤ ⟪u,v⟫_ℝ := by
    intro u hu v hv
    have h := pow_le_pow_left₀ dist_nonneg (patchContacts_dist hY hdiam u hu v hv) 2
    rw [dist_eq_norm, norm_sub_sq_real, patchContacts_unit _ hu, patchContacts_unit _ hv] at h
    linarith only [hc', h]
  obtain ⟨u, hu⟩ := hne
  let p : Directions E := ⟨u, patchContacts_unit _ hu⟩
  refine polar_bound_of_finite (one_lt_two.trans_le hd') hK (hlaw p)
    (compact_patchContacts hY _ _) ⟨u, hu⟩ (fun v hv => hc.trans_le (hpair u hu v hv)) ?_
  intro B hB hf hn
  have hpair' := fun x (hx : x ∈ B) y (hy : y ∈ B) => hpair x (hB hx) y (hB hy)
  have hh := patch_height hY hdiam hf hB
    (fun x hx y hy => hc.trans_le (hpair' x hx y hy)) hd hv.1 hr' hs hs' hq'
  refine hP.trans (balanced_finite_polar hf hn (fun x hx => patchContacts_unit _ (hB hx))
    hc (by linarith [sq_nonneg (1+2*a.radiusReal)]) ht hpair' hq hh hd' hK hlaw ?_)
  intro p g z hg hgB hmean
  exact hspec p g z hg (hf.subset (Set.range_subset_iff.mpr hgB))
    (fun i => patchContacts_unit _ (hB (hgB i))) (fun i j => hpair' _ (hgB i) _ (hgB j)) hmean

end BorsukParity.TrialData
