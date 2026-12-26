module

public import BorsukParity.SphericalBounds

@[expose] public section

/-! The limsup formulation of Theorem 15. Each count is the least natural
number valid uniformly in the given dimension. Theorem 15 supplies
witnesses in all sufficiently large dimensions, so the convention for
the infimum of an empty set of naturals cannot affect these limits. -/

open Set Filter Metric Bornology BorsukFormal

namespace BorsukParity

/-- The universal number of pieces for strict partitions in dimension d. -/
noncomputable def partitionCount (d : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ X : Set (EuclideanSpace ℝ (Fin d)),
    IsBounded X → 0 < diam X → StrictPartition X n}

/-- The universal number of sets in a strict cover of multiplicity s. -/
noncomputable def multiCoverCount (d s : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ X : Set (EuclideanSpace ℝ (Fin d)),
    IsBounded X → 0 < diam X → StrictMultiCover X s n}

/-- The universal number of illuminating directions for bodies of constant width. -/
noncomputable def illuminationCount (d : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X → Convex ℝ X →
    HasConstantWidth X → 0 < diam X →
    ∃ w : Fin n → Directions (EuclideanSpace ℝ (Fin d)), ∀ x ∈ frontier X,
      ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • (w i : EuclideanSpace ℝ (Fin d)) ∈ interior X}

private theorem count_limsup (N : ℕ → ℕ)
    (h : ∀ b : ℝ, 1.18468 < b → ∀ᶠ d in atTop, (N d : ℝ) ≤ b ^ d) :
    limsup (fun d => (N d : ℝ) ^ (1 / (d : ℝ))) atTop ≤ 1.18468 := by
  apply le_of_forall_gt_imp_ge_of_dense
  intro b hb
  refine limsup_le_of_le (isCoboundedUnder_le_of_le atTop
    (fun d => Real.rpow_nonneg (Nat.cast_nonneg (N d)) _)) ?_
  filter_upwards [h b hb,eventually_gt_atTop 0] with d hd hd0
  refine (Real.rpow_le_rpow (Nat.cast_nonneg _) hd (by positivity : 0 ≤ 1 / (d : ℝ))).trans ?_
  rw [one_div,Real.pow_rpow_inv_natCast (by linarith : 0 ≤ b) hd0.ne']

/-- Theorem 15 in terms of the exponential growth rates of the three counts. -/
theorem theorem15_limsup {s : ℕ → ℕ}
    (hs : (fun d => Real.log (s d)) =o[atTop] (fun d => (d : ℝ))) :
    limsup (fun d => ((max (partitionCount d) (illuminationCount d) : ℕ) : ℝ) ^
      (1 / (d : ℝ))) atTop ≤ 1.18468 ∧
    limsup (fun d => (multiCoverCount d (s d) : ℝ) ^ (1 / (d : ℝ))) atTop ≤ 1.18468 := by
  constructor
  · apply count_limsup (fun d => max (partitionCount d) (illuminationCount d))
    intro b hb
    filter_upwards [theorem15 hb hs] with d hd
    obtain ⟨⟨n,hn,hp⟩,_,⟨m,hm,hi⟩⟩ := hd
    have hp' : partitionCount d ≤ n := Nat.sInf_le hp
    have hi' : illuminationCount d ≤ m := Nat.sInf_le hi
    rw [Nat.cast_max]
    exact max_le ((Nat.cast_le.mpr hp').trans hn) ((Nat.cast_le.mpr hi').trans hm)
  · apply count_limsup (fun d => multiCoverCount d (s d))
    intro b hb
    filter_upwards [theorem15 hb hs] with d hd
    obtain ⟨n,hn,hm⟩ := hd.2.1
    have hm' : multiCoverCount d (s d) ≤ n := Nat.sInf_le hm
    exact (Nat.cast_le.mpr hm').trans hn

end BorsukParity
