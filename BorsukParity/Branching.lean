module

public import BorsukParity.Extension
public import BorsukParity.ThinCover

@[expose] public section

/-! The branching theorem and compact minimal cores (§17). -/

open Set Metric BorsukFormal

namespace BorsukParity

section Minimal

variable {E : Type*} [MetricSpace E] {X : Set E} {D : ℝ} {s n : ℕ}

/-- A failure of coverability at a *fixed* threshold has an inclusion-minimal
compact witness. Compactness controls the descending-chain intersection. -/
theorem minimal_uncoverable (hX : IsCompact X) (h : ¬ CoverBelow X D s n) :
    ∃ K ⊆ X, IsCompact K ∧ ¬ CoverBelow K D s n ∧
      ∀ H ⊆ K, IsCompact H → ¬ CoverBelow H D s n → K ⊆ H := by
  let S := {K : Set E | K ⊆ X ∧ IsCompact K ∧ ¬ CoverBelow K D s n}
  have hz : ∀ c ⊆ S, IsChain (fun A B => A ⊆ B) c → c.Nonempty →
      ∃ K ∈ S, ∀ A ∈ c, K ⊆ A := by
    intro c hc hchain hne
    let K := ⋂ A : c, (A : Set E)
    have hsub (A : c) : K ⊆ (A : Set E) := iInter_subset _ A
    obtain ⟨A, hA⟩ := hne
    let : Nonempty c := ⟨⟨A, hA⟩⟩
    have hKX := (hsub ⟨A, hA⟩).trans (hc hA).1
    have hK : IsClosed K := isClosed_iInter fun A => (hc A.property).2.1.isClosed
    refine ⟨K, ⟨hKX, hX.of_isClosed_subset hK hKX, ?_⟩, fun A hA => hsub ⟨A, hA⟩⟩
    intro hcover
    obtain ⟨V, ho, hKV, hv⟩ := hcover.neighborhood hX hK hKX
    let R (B : c) := (B : Set E) \ V
    have hR (B) : IsCompact (R B) := (hc B.property).2.1.diff ho
    have hnon (B) : (R B).Nonempty := by
      by_contra hempty
      apply (hc B.property).2.2
      apply hv.restrict (hX.isBounded.subset inter_subset_left)
      intro x hx
      refine ⟨(hc B.property).1 hx, subset_closure ?_⟩
      exact by_contra fun hn => hempty ⟨x, hx, hn⟩
    have hdir : Directed (· ⊇ ·) R := by
      intro B C
      rcases hchain.total B.property C.property with hBC | hCB
      · exact ⟨B, Subset.rfl, sdiff_subset_sdiff hBC Subset.rfl⟩
      · exact ⟨C, sdiff_subset_sdiff hCB Subset.rfl, Subset.rfl⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      R hdir hnon hR (fun i => (hR i).isClosed)
    exact (mem_iInter.mp hx ⟨A, hA⟩).2 (hKV (mem_iInter.mpr fun i => (mem_iInter.mp hx i).1))
  obtain ⟨K, hK, hm⟩ := zorn_superset_nonempty S hz X ⟨Subset.rfl, hX, h⟩
  exact ⟨K, hK, hm.1.2.1, hm.1.2.2, fun _ hk hi hn => hm.2 ⟨hk.trans hK, hi, hn⟩ hk⟩

end Minimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {D : ℝ} {s n d : ℕ}

/-- Theorem 22, in its feasibility form. Once the label budget reaches
2s+d−1, coverability is determined entirely by the closed branch set. -/
theorem coverBelow_branch_iff (hd : Module.finrank ℝ E = d) (hX : IsCompact X)
    (hD : 0 < D) (hdiam : diam X ≤ D) (hs : 1 ≤ s) (hn : 2*s+d-1 ≤ n) :
    CoverBelow X D s n ↔ CoverBelow (branchSet X D) D s n := by
  have hsub : endpoints X D ⊆ X := fun _ hx => hx.1
  refine ⟨fun h => h.restrict hX.isBounded ((branchSet_subset_endpoints hX D).trans hsub), ?_⟩
  intro h
  apply extend_from_branchSet hX hD hdiam (by omega) h
  rintro H T hH hHX hT hTX hsmall haway ⟨C, hC, hc⟩
  obtain ⟨A, hA, hcov, hfree⟩ := thin_cover hd hD hX hdiam hH (hHX.trans hsub)
    (fun _ hx => (hHX hx).2) hs hn hC hc
  exact add_nonbranching_patch hX hD hdiam (hHX.trans hsub) hT (hTX.trans hsub)
    hsmall haway (by omega) hA hcov hfree

/-- Both bounds of Theorem 22, including an empty branch set. -/
theorem branching_bound (hd : Module.finrank ℝ E = d) (hX : IsCompact X)
    (hD : 0 < D) (hdiam : diam X ≤ D) (hs : 1 ≤ s) :
    coverNumber (branchSet X D) D s ≤ coverNumber X D s ∧
      coverNumber X D s ≤ max (2*s+d-1) (coverNumber (branchSet X D) D s) := by
  have hsub : branchSet X D ⊆ X := fun _ hx => (branchSet_subset_endpoints hX D hx).1
  refine ⟨((coverNumber_spec hX hD s).restrict hX.isBounded hsub).number_le, ?_⟩
  apply (coverNumber_le_iff hX hD).mpr
  apply (coverBelow_branch_iff hd hX hD hdiam hs (le_max_left _ _)).mpr
  exact (coverNumber_spec (compact_branchSet hX D) hD s).pad hD (le_max_right _ _)

/-- Every sufficiently large Borsuk number survives passage to the branch set. -/
theorem branching_eq (hd : Module.finrank ℝ E = d) (hX : IsCompact X)
    (hD : 0 < D) (hdiam : diam X ≤ D) (hs : 1 ≤ s)
    (hlarge : 2*s+d-1 < coverNumber X D s) :
    coverNumber (branchSet X D) D s = coverNumber X D s := by
  obtain ⟨h₁, h₂⟩ := branching_bound hd hX hD hdiam hs
  omega

/-- The d+1 test for arbitrary bounded sets uses the original diameter D,
including when the closed branch set is empty or has smaller diameter. -/
theorem strictPartition_branch_iff (hd : Module.finrank ℝ E = d)
    (hX : Bornology.IsBounded X) (hD : 0 < diam X) :
    StrictPartition X (d+1) ↔ CoverBelow (branchSet (closure X) (diam X)) (diam X) 1 (d+1) := by
  rw [← strictMultiCover_one_iff hX, ← coverBelow_diam, ← coverBelow_closure_iff hX]
  exact coverBelow_branch_iff hd hX.isCompact_closure hD (diam_closure _).le
    le_rfl (by omega)

/-- The compact-core corollary. The equality K = branchSet K D says the
points with at least two distinct neighbors are dense in K. -/
theorem compact_branch_core (hd : Module.finrank ℝ E = d) (hX : IsCompact X)
    (hD : 0 < diam X) (hlarge : d+1 < coverNumber X (diam X) 1) :
    ∃ K ⊆ X, IsCompact K ∧ diam K = diam X ∧
      coverNumber K (diam K) 1 = coverNumber X (diam X) 1 ∧ branchSet K (diam K) = K := by
  let n := coverNumber X (diam X) 1 - 1
  have hn : d+1 ≤ n := by unfold n; omega
  have hno : ¬ CoverBelow X (diam X) 1 n := by
    intro hc
    have := hc.number_le
    unfold n at this
    omega
  obtain ⟨K, hKX, hK, hnK, hmin⟩ := minimal_uncoverable hX hno
  have hdiam : diam K = diam X := by
    apply (diam_mono hKX hX.isBounded).eq_of_not_lt
    intro hl
    exact hnK ⟨fun _ => K, fun _ => ⟨Subset.rfl, hl⟩,
      fun _ hx => ⟨Fin.castLEEmb (by omega), fun _ => hx⟩⟩
  refine ⟨K, hKX, hK, hdiam, ?_⟩
  rw [hdiam]
  have hu := ((coverNumber_spec hX hD 1).restrict hX.isBounded hKX).number_le
  have hl : n < coverNumber K (diam X) 1 :=
    lt_of_not_ge fun h => hnK ((coverNumber_le_iff hK hD).mp h)
  have hsub : branchSet K (diam X) ⊆ K :=
    fun _ hx => (branchSet_subset_endpoints hK _ hx).1
  refine ⟨by unfold n at hl; omega, Subset.antisymm hsub
    (hmin _ hsub (compact_branchSet hK _) ?_)⟩
  exact fun h => hnK ((coverBelow_branch_iff hd hK hD hdiam.le le_rfl (by omega)).mpr h)

end BorsukParity
