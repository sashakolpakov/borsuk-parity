module

public import BorsukParity.Threshold

@[expose] public section

/-! Adding points with at most one diameter neighbor (§17). -/

open Set Metric

namespace BorsukParity

variable {E : Type*} [MetricSpace E] {X H T : Set E} {D : ℝ} {n s : ℕ}

/-- Compact shrinking with multiplicity. Shrink the open sets indexed by
whole choices of s labels, then collect the choices using each label. -/
theorem compact_multishrink (hT : IsCompact T) {U : Fin n → Set E}
    (ho : ∀ i, IsOpen (U i))
    (hc : ∀ x ∈ T, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ U (e j)) :
    ∃ B : Fin n → Set E, (∀ i, IsCompact (B i) ∧ B i ⊆ T ∩ U i) ∧
      ∀ x ∈ T, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ B (e j) := by
  let V (e : Fin s ↪ Fin n) := ⋂ j, U (e j)
  have hV : T ⊆ ⋃ e, V e := by
    intro x hx
    obtain ⟨e, he⟩ := hc x hx
    exact mem_iUnion.mpr ⟨e, mem_iInter.mpr he⟩
  obtain ⟨F, hF, hf, hfv⟩ := exists_subset_iUnion_closed_subset (u := V) hT.isClosed
    (fun e => isOpen_iInter_of_finite fun j => ho (e j)) (fun _ _ => Set.toFinite _) hV
  let B := fun i => T ∩ ⋃ e : {e : Fin s ↪ Fin n // i ∈ Set.range e}, F e.val
  refine ⟨B, fun i => ⟨hT.inter_right (isClosed_iUnion_of_finite fun _ => hf _), ?_⟩, ?_⟩
  · rintro x ⟨hxt, hxi⟩
    obtain ⟨⟨e, j, rfl⟩, he⟩ := mem_iUnion.mp hxi
    exact ⟨hxt, mem_iInter.mp (hfv e he) j⟩
  · intro x hx
    obtain ⟨e, he⟩ := mem_iUnion.mp (hF hx)
    exact ⟨e, fun j => ⟨hx, mem_iUnion.mpr ⟨⟨e, j, rfl⟩, he⟩⟩⟩

/-- A small patch T can be added if each point has s labels
unused by any of its neighbors in the covered region H. -/
theorem add_free_patch (hX : IsCompact X) (hD : 0 < D) (hd : diam X ≤ D)
    (hH : H ⊆ X) (hT : IsCompact T) (ht : T ⊆ X) (hsmall : diam T < D)
    {A : Fin n → Set E} (hA : ∀ i, IsCompact (A i) ∧ A i ⊆ H ∧ diam (A i) < D)
    (hc : ∀ x ∈ H, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ A (e j))
    (hf : ∀ x ∈ T, ∃ e : Fin s ↪ Fin n, ∀ j, ¬ ∃ y ∈ A (e j), dist x y = D) :
    CoverBelow (H ∪ T) D s n := by
  let U := fun i => {x | ∃ y ∈ A i, dist x y = D}ᶜ
  have ho (i) : IsOpen (U i) := by
    let : CompactSpace (A i) := isCompact_iff_compactSpace.mp (hA i).1
    let K := {p : E × A i | dist p.1 (p.2 : E) = D}
    have hK : IsClosed K :=
      isClosed_eq (continuous_fst.dist (continuous_subtype_val.comp continuous_snd)) continuous_const
    have he : U i = (Prod.fst '' K)ᶜ := by
      apply congrArg compl
      ext x
      constructor
      · rintro ⟨y, hy, hxy⟩
        exact ⟨(x, ⟨y, hy⟩), hxy, rfl⟩
      · rintro ⟨⟨_, y⟩, hxy, rfl⟩
        exact ⟨y, y.property, hxy⟩
    rw [he]
    exact (isClosedMap_fst_of_compactSpace K hK).isOpen_compl
  obtain ⟨B, hB, hb⟩ := compact_multishrink hT ho hf
  have hcross (i) {x y} (hx : x ∈ B i) (hy : y ∈ A i) : dist x y < D :=
    ((dist_le_diam_of_mem hX.isBounded (ht ((hB i).2 hx).1)
      (hH ((hA i).2.1 hy))).trans hd).lt_of_ne fun he => ((hB i).2 hx).2 ⟨y, hy, he⟩
  refine ⟨fun i => A i ∪ B i, fun i => ⟨union_subset_union (hA i).2.1
    ((hB i).2.trans inter_subset_left), ?_⟩, ?_⟩
  · apply diam_lt_of_compact ((hA i).1.union (hB i).1) hD
    rintro x (hx | hx) y (hy | hy)
    · exact (dist_le_diam_of_mem (hA i).1.isBounded hx hy).trans_lt (hA i).2.2
    · rw [dist_comm]
      exact hcross i hy hx
    · exact hcross i hx hy
    · exact (dist_le_diam_of_mem hT.isBounded ((hB i).2 hx).1 ((hB i).2 hy).1).trans_lt hsmall
  · rintro x (hx | hx)
    · obtain ⟨e, he⟩ := hc x hx
      exact ⟨e, fun j => Or.inl (he j)⟩
    · obtain ⟨e, he⟩ := hb x hx
      exact ⟨e, fun j => Or.inr (he j)⟩

/-- At each point of H at least s labels are still free. A point of T
can consult its unique neighbor in H to choose those labels. -/
theorem add_nonbranching_patch (hX : IsCompact X) (hD : 0 < D) (hd : diam X ≤ D)
    (hH : H ⊆ X) (hT : IsCompact T) (ht : T ⊆ X) (hsmall : diam T < D)
    (haway : ∀ x ∈ T, x ∉ branchSet X D) (hs : s ≤ n)
    {A : Fin n → Set E} (hA : ∀ i, IsCompact (A i) ∧ A i ⊆ H ∧ diam (A i) < D)
    (hc : ∀ x ∈ H, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ A (e j))
    (hf : ∀ x ∈ H, ∃ e : Fin s ↪ Fin n, ∀ j, x ∉ A (e j)) :
    CoverBelow (H ∪ T) D s n := by
  apply add_free_patch hX hD hd hH hT ht hsmall hA hc
  intro x hx
  by_cases hn : ∃ y ∈ H, dist x y = D
  · obtain ⟨y, hy, he⟩ := hn
    obtain ⟨e, he'⟩ := hf y hy
    refine ⟨e, fun j => ?_⟩
    rintro ⟨z, hz, hxz⟩
    have hyz : y ≠ z := fun h => he' j (h.symm ▸ hz)
    exact haway x hx (subset_closure
      ⟨ht hx, y, hH hy, z, hH ((hA _).2.1 hz), he, hxz, hyz⟩)
  · refine ⟨Fin.castLEEmb hs, fun j => ?_⟩
    rintro ⟨z, hz, hxz⟩
    exact hn ⟨z, (hA _).2.1 hz, hxz⟩

/-- It suffices to extend over one small compact patch at a time. -/
theorem extend_from_closed {Y F : Set E} (hY : IsCompact Y) (hD : 0 < D)
    (hF : IsClosed F) (hFY : F ⊆ Y) (h : CoverBelow F D s n)
    (hstep : ∀ H T : Set E, IsCompact H → H ⊆ Y →
      IsCompact T → T ⊆ Y → diam T < D → (∀ x ∈ T, x ∉ F) →
      CoverBelow H D s n → CoverBelow (H ∪ T) D s n) :
    CoverBelow Y D s n := by
  classical
  obtain ⟨V, hV, hEV, hc⟩ := h.neighborhood hY hF hFY
  let R := Y \ V
  have hR : IsCompact R := hY.diff hV
  obtain ⟨t, ht⟩ := hR.elim_finite_subcover (fun x => ball x (D/3))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (by linarith)⟩)
  let T := fun x => R ∩ closedBall x (D/3)
  let H := fun u : Finset E => (Y ∩ closure V) ∪ ⋃ x ∈ u, T x
  have hsub (u) : H u ⊆ Y :=
    union_subset inter_subset_left (iUnion₂_subset fun _ _ => inter_subset_left.trans sdiff_subset)
  have hT (x) : IsCompact (T x) := hR.inter_right isClosed_closedBall
  have hH (u : Finset E) : IsCompact (H u) :=
    (hY.inter_right isClosed_closure).union
      (u.finite_toSet.isCompact_biUnion (fun x _ => hT x))
  have hall (u : Finset E) : CoverBelow (H u) D s n := by
    induction u using Finset.induction_on with
    | empty => simpa [H] using hc
    | @insert x u _ ih =>
      have he : H (insert x u) = H u ∪ T x := by
        ext y
        simp [H, or_left_comm, or_comm]
      rw [he]
      refine hstep _ _ (hH u) (hsub u) (hT x) (inter_subset_left.trans sdiff_subset)
        ?_ (fun y hy he => hy.1.2 (hEV he)) ih
      exact (diam_le_of_subset_closedBall (by linarith : 0 ≤ D/3)
        (show T x ⊆ closedBall x (D/3) from inter_subset_right)).trans_lt (by linarith)
  have he : H t = Y := by
    refine Subset.antisymm (hsub t) ?_
    intro x hx
    by_cases hxV : x ∈ V
    · exact Or.inl ⟨hx, subset_closure hxV⟩
    · obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp (ht ⟨hx, hxV⟩)
      exact Or.inr (mem_iUnion₂.mpr ⟨y, hy, ⟨hx, hxV⟩, ball_subset_closedBall hyx⟩)
  rw [← he]
  exact hall t

/-- After enlarging the cover near the branch set, only finitely many
small compact patches remain to be added. -/
theorem extend_from_branchSet (hX : IsCompact X) (hD : 0 < D) (hd : diam X ≤ D)
    (hs : s ≤ n) (h : CoverBelow (branchSet X D) D s n)
    (hstep : ∀ H T : Set E, IsCompact H → H ⊆ endpoints X D →
      IsCompact T → T ⊆ endpoints X D → diam T < D → (∀ x ∈ T, x ∉ branchSet X D) →
      CoverBelow H D s n → CoverBelow (H ∪ T) D s n) :
    CoverBelow X D s n := by
  apply coverBelow_endpoints hX hD hd hs
  exact extend_from_closed (compact_endpoints hX D) hD isClosed_closure
    (branchSet_subset_endpoints hX D) h hstep

end BorsukParity
