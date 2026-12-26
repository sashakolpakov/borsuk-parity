module

public import BorsukParity.Ties
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Tactic.Linarith

@[expose] public section

/-! Bounding the multiplicity in §17. An index is selected if no choice
of s distinct indices beats its score strictly. This describes the
closed superlevel sets of the s-th largest score without sorting. -/

open Set Metric

namespace BorsukParity

section Ranks

variable {n s d : ℕ}

def scoreWins (s : ℕ) (v : Fin n → ℝ) (i : Fin n) : Prop :=
  ∀ e : Fin s ↪ Fin n, ∃ j, v (e j) ≤ v i

/-- Maximize the smallest of the chosen scores. -/
theorem scoreWins_cover (v : Fin n → ℝ) (hs : 1 ≤ s) (hsn : s ≤ n) :
    ∃ e : Fin s ↪ Fin n, ∀ j, scoreWins s v (e j) := by
  let : Nonempty (Fin s) := ⟨⟨0, hs⟩⟩
  let : Nonempty (Fin s ↪ Fin n) := ⟨Fin.castLEEmb hsn⟩
  choose low hlow using fun e : Fin s ↪ Fin n => Finite.exists_min (fun j => v (e j))
  obtain ⟨e, he⟩ := Finite.exists_max fun e : Fin s ↪ Fin n => v (e (low e))
  exact ⟨e, fun j b => ⟨low b, (he b).trans (hlow e j)⟩⟩

theorem labels_of_card {k : ℕ} {P : Fin n → Prop} [Fintype {i // P i}]
    (h : k ≤ Fintype.card {i // P i}) :
    ∃ e : Fin k ↪ Fin n, ∀ j, P (e j) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card {i // P i} by rwa [Fintype.card_fin])
  exact ⟨e.trans (Function.Embedding.subtype P), fun j => (e j).property⟩

/-- Fewer than s scores strictly exceed the minimum scoreWins score, and
at most d tie it. This leaves at least s unselected labels. -/
private theorem selected_omit (v : Fin n → ℝ) (hs : 1 ≤ s) (hn : 2*s+d-1 ≤ n)
    (htie : ∀ e : Fin (d+1) ↪ Fin n, ¬ ∀ j, v (e j) = v (e 0)) :
    ∃ e : Fin s ↪ Fin n, ∀ j, ¬ scoreWins s v (e j) := by
  classical
  obtain ⟨e, he⟩ := scoreWins_cover v hs (by omega)
  let : Nonempty {i // scoreWins s v i} := ⟨⟨e ⟨0, hs⟩, he _⟩⟩
  obtain ⟨i, hi⟩ := Finite.exists_min (fun k : {k // scoreWins s v k} => v k)
  have hgt : Fintype.card {j // v i < v j} < s := by
    by_contra! h
    obtain ⟨b, hb⟩ := labels_of_card h
    obtain ⟨j, hj⟩ := i.property b
    exact (hb j).not_ge hj
  have heq : Fintype.card {j // v i = v j} < d+1 := by
    by_contra! h
    obtain ⟨b, hb⟩ := labels_of_card h
    exact htie b (fun j => (hb j).symm.trans (hb 0))
  have hcard := (Fintype.card_subtype_mono (scoreWins s v) (fun j => v i < v j ∨ v i = v j)
    (fun j hj => (hi ⟨j, hj⟩).lt_or_eq)).trans
      (Fintype.card_subtype_or (fun j => v i < v j) (fun j => v i = v j))
  apply labels_of_card (P := fun i => ¬ scoreWins s v i)
  rw [Fintype.card_subtype_compl, Fintype.card_fin]
  omega

private theorem selected_closed {E : Type*} [TopologicalSpace E]
    (g : Fin n → E → ℝ) (hg : ∀ i, Continuous (g i)) (i : Fin n) :
    IsClosed {x | scoreWins s (fun k => g k x) i} := by
  have he : {x | scoreWins s (fun k => g k x) i} =
      ⋂ e : Fin s ↪ Fin n, ⋃ j, {x | g (e j) x ≤ g i x} := by
    ext x
    simp only [scoreWins, mem_ofPred_eq, mem_iInter, mem_iUnion]
  rw [he]
  exact isClosed_iInter fun e =>
    isClosed_iUnion_of_finite fun j => isClosed_le (hg (e j)) (hg i)

end Ranks

/-- A strict cover can be selected by Lipschitz scores. Small constant
offsets can then be chosen to control the ties on points or tuples. -/
theorem scores_for_cover {E : Type*} [MetricSpace E] {H : Set E} {D : ℝ} {n s : ℕ}
    (hH : IsCompact H) (hs : 1 ≤ s) (hn : s ≤ n) {C : Fin n → Set E}
    (hC : ∀ i, C i ⊆ H ∧ diam (C i) < D)
    (hc : ∀ x ∈ H, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ C (e j)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ f : Fin n → E → ℝ, (∀ i, LipschitzWith 1 (f i)) ∧
      ∀ a : Fin n → ℝ, (∀ i, |a i| < ε) → ∃ A : Fin n → Set E,
        (∀ i, IsCompact (A i) ∧ A i ⊆ H ∧ diam (A i) < D) ∧
        (∀ x ∈ H, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ A (e j)) ∧
        ∀ x i, x ∈ A i → scoreWins s (fun j => f j x + a j) i := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨k, hk⟩ := Finite.exists_max (fun i => diam (C i))
  let ε := (D - diam (C k)) / 5
  have hε : 0 < ε := div_pos (sub_pos.mpr (hC k).2) (by norm_num)
  have hthick (i) : diam (thickening (2*ε) (C i)) < D := by
    apply (diam_thickening_le _ (show 0 ≤ 2*ε by linarith)).trans_lt
    dsimp [ε]
    linarith only [hk i, (hC k).2]
  -- Every old label scores zero. A selected label has score above -2ε.
  let f (i : Fin n) (x : E) := if (C i).Nonempty then -infDist x (C i) else -(2*ε)
  have hf (i) : LipschitzWith 1 (f i) := by
    by_cases h : (C i).Nonempty
    · simp only [f, ite_eq_left h]
      exact (lipschitz_infDist_pt (C i)).neg
    · simp only [f, ite_eq_right h]
      exact LipschitzWith.const' _
  refine ⟨ε, hε, f, hf, fun a ha => ?_⟩
  let g (i : Fin n) (x : E) := f i x + a i
  have hg (i) : Continuous (g i) := (hf i).continuous.add continuous_const
  let A (i : Fin n) := H ∩ {x | scoreWins s (fun j => g j x) i}
  have hnear (i) : A i ⊆ thickening (2*ε) (C i) := by
    intro x hx
    obtain ⟨e, he⟩ := hc x hx.1
    obtain ⟨j, hj⟩ := hx.2 e
    have hzero : f (e j) x = 0 := by
      simp only [f, ite_eq_left (show (C (e j)).Nonempty from ⟨x, he j⟩),
        infDist_zero_of_mem (he j), neg_zero]
    change f (e j) x + a (e j) ≤ f i x + a i at hj
    have hscore : -(2*ε) < f i x := by
      linarith only [hj, hzero, (abs_lt.mp (ha (e j))).1, (abs_lt.mp (ha i)).2]
    by_cases h : (C i).Nonempty
    · rw [mem_thickening_iff_infDist_lt h]
      simpa only [f, ite_eq_left h, neg_lt_neg_iff] using hscore
    · simp only [f, ite_eq_right h, lt_self_iff_false] at hscore
  refine ⟨A, fun i => ⟨hH.inter_right (selected_closed g hg i), inter_subset_left, ?_⟩,
    ?_, ?_⟩
  · exact (diam_mono (hnear i) (hH.isBounded.subset (hC i).1).thickening).trans_lt (hthick i)
  · intro x hx
    obtain ⟨e, he⟩ := scoreWins_cover (fun i => g i x) hs (by omega)
    exact ⟨e, fun j => ⟨hx, he j⟩⟩
  · exact fun _ _ hx => hx.2

/-- On compact sets of diameter endpoints, a strict multiple cover can be
chosen so that every point also misses at least s labels. -/
theorem thin_cover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X H : Set E} {D : ℝ} {n s d : ℕ}
    (hd : Module.finrank ℝ E = d) (hD : 0 < D)
    (hX : IsCompact X) (hdiam : diam X ≤ D) (hH : IsCompact H) (hsub : H ⊆ X)
    (hend : ∀ x ∈ H, ∃ y ∈ X, dist x y = D)
    (hs : 1 ≤ s) (hn : 2*s+d-1 ≤ n) {C : Fin n → Set E}
    (hC : ∀ i, C i ⊆ H ∧ diam (C i) < D)
    (hc : ∀ x ∈ H, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ C (e j)) :
    ∃ A : Fin n → Set E, (∀ i, IsCompact (A i) ∧ A i ⊆ H ∧ diam (A i) < D) ∧
      (∀ x ∈ H, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ A (e j)) ∧
      ∀ x ∈ H, ∃ e : Fin s ↪ Fin n, ∀ j, x ∉ A (e j) := by
  obtain ⟨ε, hε, f, hf, hscores⟩ := scores_for_cover hH hs (by omega) hC hc
  obtain ⟨a, ha, htie⟩ := perturb_ties hd hD hX hdiam hH hsub hend f hf hε
  obtain ⟨A, hA, hcov, hw⟩ := hscores a ha
  refine ⟨A, hA, hcov, ?_⟩
  intro x hx
  obtain ⟨e, he⟩ := selected_omit (fun i => f i x + a i) hs hn (htie x hx)
  exact ⟨e, fun j hj => he j (hw x _ hj)⟩

end BorsukParity
