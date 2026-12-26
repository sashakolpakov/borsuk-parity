module

public import BorsukParity.Extension
public import BorsukParity.TupleScores
public import BorsukParity.TupleTies

@[expose] public section

/-! The several-neighbor theorem of §18. Only the number of distinct
unavailable labels matters. Constant score shifts suffice if one counts
the labels in the union of the tie sets. -/

open Set Metric

namespace BorsukParity

variable {E : Type*} [MetricSpace E] {X F : Set E} {D : ℝ} {s n p : ℕ}

/-- Ordered tuples of distinct D-neighbors of one point outside F. -/
def neighborTuples (X F : Set E) (D : ℝ) (k : ℕ) : Set (Fin k → E) :=
  {y | Function.Injective y ∧ ∃ x ∈ X, x ∉ F ∧ ∀ i, y i ∈ X ∧ dist x (y i) = D}

/-- A bound p on the size of every tuple makes the full neighbor list finite. -/
private theorem neighbors_finite (hp : ∀ k, (neighborTuples X F D k).Nonempty → k ≤ p)
    {x : E} (hx : x ∈ X) (hxf : x ∉ F) :
    {y | y ∈ X ∧ dist x y = D}.Finite := by
  let A := {y | y ∈ X ∧ dist x y = D}
  by_contra h
  have hi : A.Infinite := h
  let e : Fin (p+1) ↪ A := Fin.valEmbedding.trans (hi.natEmbedding A)
  apply Nat.not_succ_le_self p
  exact hp _ ⟨fun j => (e j).val, Subtype.val_injective.comp e.injective, x, hx, hxf,
    fun j => (e j).property⟩

/-- The simultaneous bound in feasibility form. There is no condition
on q(k) when no tuple of length k occurs. -/
theorem coverBelow_strata (hX : IsCompact X) (hD : 0 < D) (hd : diam X ≤ D)
    (hF : IsClosed F) (hFX : F ⊆ X) (hs : 0 < s) (hsn : s ≤ n)
    (h : CoverBelow F D s n)
    (hp : ∀ k, (neighborTuples X F D k).Nonempty → k ≤ p) (q : ℕ → ℕ)
    (hparam : ∀ k, 0 < k → (neighborTuples X F D k).Nonempty →
      AdmitsParameters (neighborTuples X F D k) (q k))
    (hn : ∀ k, 0 < k → (neighborTuples X F D k).Nonempty → (k+1)*s+q k ≤ n) :
    CoverBelow X D s n := by
  classical
  apply extend_from_closed hX hD hF hFX h
  rintro H T hH hHX hT hTX hsmall haway ⟨C, hC, hc⟩
  obtain ⟨ε, hε, f, hf, hscore⟩ := scores_for_cover hH hs hsn hC hc
  obtain ⟨a, ha, htie⟩ := perturb_tuple_ties (neighborTuples X F D) q hparam f hf hε
  obtain ⟨A, hA, hcov, hwin⟩ := hscore a ha
  apply add_free_patch hX hD hd hHX hT hTX hsmall hA hcov
  intro x hx
  let N := {y | y ∈ X ∧ dist x y = D}
  rcases N.eq_empty_or_nonempty with h0 | hne
  · refine ⟨Fin.castLEEmb hsn, fun j => ?_⟩
    rintro ⟨y, hy, hxy⟩
    have : y ∈ N := ⟨hHX ((hA _).2.1 hy), hxy⟩
    rw [h0] at this
    exact this
  let : Fintype N := (neighbors_finite hp (hTX hx) (haway x hx)).fintype
  let k := Fintype.card N
  have hk : 0 < k := Fintype.card_pos_iff.mpr hne.to_subtype
  let e : Fin k ≃ N := (Fintype.equivFin N).symm
  let y := fun i => (e i).val
  have hy : y ∈ neighborTuples X F D k :=
    ⟨Subtype.val_injective.comp e.injective, x, hTX hx, haway x hx, fun i => (e i).property⟩
  obtain ⟨b, hb⟩ := free_tuple_labels (fun j i => f i (y j) + a i) hs (hn k hk ⟨y, hy⟩)
    (htie k hk y hy)
  refine ⟨b, fun j => ?_⟩
  rintro ⟨z, hz, he⟩
  obtain ⟨i, hi⟩ := e.surjective ⟨z, hHX ((hA _).2.1 hz), he⟩
  have hiz : y i = z := congrArg Subtype.val hi
  exact hb j i (hwin (y i) _ (hiz.symm ▸ hz))

/-- The largest requirement (k+1)s + q(k) over the nonempty strata.
The supremum in ℕ of the empty set is zero. -/
noncomputable def tupleBudget (X F : Set E) (D : ℝ) (s : ℕ) (q : ℕ → ℕ) : ℕ :=
  sSup {m | ∃ k, 0 < k ∧ (neighborTuples X F D k).Nonempty ∧ m = (k+1)*s + q k}

/-- The full upper bound in §18, valid also for an empty exceptional set. -/
theorem strata_bound (hX : IsCompact X) (hD : 0 < D) (hd : diam X ≤ D)
    (hF : IsClosed F) (hFX : F ⊆ X) (hs : 0 < s)
    (hp : ∀ k, (neighborTuples X F D k).Nonempty → k ≤ p) (q : ℕ → ℕ)
    (hparam : ∀ k, 0 < k → (neighborTuples X F D k).Nonempty →
      AdmitsParameters (neighborTuples X F D k) (q k)) :
    coverNumber X D s ≤ max (max s (coverNumber F D s)) (tupleBudget X F D s q) := by
  apply CoverBelow.number_le
  refine coverBelow_strata hX hD hd hF hFX hs ((le_max_left _ _).trans (le_max_left _ _))
    ((coverNumber_spec (hX.of_isClosed_subset hF hFX) hD s).pad hD
      ((le_max_right _ _).trans (le_max_left _ _))) hp q hparam ?_
  intro k hk hne
  apply le_trans _ (le_max_right _ _)
  unfold tupleBudget
  refine le_csSup ?_ ⟨k, hk, hne, rfl⟩
  refine ⟨(Finset.range (p+1)).sup (fun i => (i+1)*s + q i), ?_⟩
  rintro _ ⟨i, _, hi, rfl⟩
  exact Finset.le_sup (f := fun j => (j+1)*s + q j) (Finset.mem_range.mpr
    (Nat.lt_succ_of_le (hp i hi)))

end BorsukParity
