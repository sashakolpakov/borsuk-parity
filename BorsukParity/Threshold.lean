module

public import BorsukParity.Multiplicity
public import Mathlib.Topology.ShrinkingLemma
public import Mathlib.Order.Zorn

@[expose] public section

/-! Fixed-threshold covers in §17. The diameter bound D stays fixed when
we restrict to a subset, even when that subset has a smaller diameter. -/

open Set Metric Bornology BorsukFormal

namespace BorsukParity

variable {E : Type*} [MetricSpace E] {X H T : Set E} {D : ℝ} {s n m : ℕ}

/-- An s-fold cover by n indexed subsets, each of diameter below D. -/
def CoverBelow (X : Set E) (D : ℝ) (s n : ℕ) : Prop :=
  ∃ C : Fin n → Set E, (∀ i, C i ⊆ X ∧ diam (C i) < D) ∧
    ∀ x ∈ X, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ C (e j)

/-- The number b_{s,D}. We use this only for sets admitting a finite cover. -/
noncomputable def coverNumber (X : Set E) (D : ℝ) (s : ℕ) : ℕ :=
  sInf {n | CoverBelow X D s n}

theorem coverBelow_diam : CoverBelow X (diam X) s n ↔ StrictMultiCover X s n := Iff.rfl

theorem CoverBelow.restrict (h : CoverBelow X D s n) (hb : IsBounded X) (hsub : H ⊆ X) :
    CoverBelow H D s n := by
  obtain ⟨C, hC, hc⟩ := h
  refine ⟨fun i => C i ∩ H, fun i => ⟨inter_subset_right,
    (diam_mono inter_subset_left (hb.subset (hC i).1)).trans_lt (hC i).2⟩, ?_⟩
  intro x hx
  obtain ⟨e, he⟩ := hc x (hsub hx)
  exact ⟨e, fun j => ⟨he j, hx⟩⟩

theorem CoverBelow.pad (h : CoverBelow X D s n) (hD : 0 < D) (hle : n ≤ m) :
    CoverBelow X D s m := by
  obtain ⟨C, hC, hc⟩ := h
  let A (i : Fin m) := if hi : i.val < n then C ⟨i, hi⟩ else ∅
  refine ⟨A, fun i => ?_, ?_⟩
  · unfold A
    split
    · exact hC _
    · exact ⟨empty_subset _, by rwa [diam_empty]⟩
  · intro x hx
    obtain ⟨e, he⟩ := hc x hx
    refine ⟨e.trans (Fin.castLEEmb hle), fun j => ?_⟩
    simpa [A, (e j).isLt] using he j

theorem coverBelow_closure_iff (hb : IsBounded X) :
    CoverBelow (closure X) D s n ↔ CoverBelow X D s n := by
  refine ⟨fun h => h.restrict hb.closure subset_closure, ?_⟩
  rintro ⟨C, hC, hc⟩
  refine ⟨fun i => closure (C i), fun i => ⟨closure_mono (hC i).1,
    (diam_closure _).trans_lt (hC i).2⟩, ?_⟩
  let V := ⋃ e : Fin s ↪ Fin n, ⋂ j, closure (C (e j))
  have hV : IsClosed V :=
    isClosed_iUnion_of_finite fun _ => isClosed_iInter fun _ => isClosed_closure
  have hsub : X ⊆ V := by
    intro x hx
    obtain ⟨e, he⟩ := hc x hx
    exact mem_iUnion.mpr ⟨e, mem_iInter.mpr fun j => subset_closure (he j)⟩
  intro x hx
  obtain ⟨e, he⟩ := mem_iUnion.mp (closure_minimal hsub hV hx)
  exact ⟨e, mem_iInter.mp he⟩

/-- The same finite cover works on a relative open neighborhood in X. -/
theorem CoverBelow.neighborhood (h : CoverBelow H D s n) (hX : IsCompact X)
    (hH : IsClosed H) (hsub : H ⊆ X) :
    ∃ V : Set E, IsOpen V ∧ H ⊆ V ∧ CoverBelow (X ∩ closure V) D s n := by
  obtain ⟨C, hC, hc⟩ := h
  choose A U hA hd _ hU hCU hUA using fun i =>
    compact_thickening_within hX ((hC i).1.trans hsub) (hC i).2
  let V := ⋃ e : Fin s ↪ Fin n, ⋂ j, U (e j)
  have ho : IsOpen V := isOpen_iUnion fun _ => isOpen_iInter_of_finite fun _ => hU _
  have hs : H ⊆ V := by
    intro x hx
    obtain ⟨e, he⟩ := hc x hx
    exact mem_iUnion.mpr ⟨e, mem_iInter.mpr fun j => hCU _ (he j)⟩
  obtain ⟨W, hW, hHW, hWV⟩ := normal_exists_closure_subset hH ho hs
  refine ⟨W, hW, hHW, fun i => A i ∩ (X ∩ closure W), fun i => ⟨inter_subset_right,
    (diam_mono inter_subset_left (hA i).isBounded).trans_lt (hd i)⟩, ?_⟩
  intro x hx
  obtain ⟨e, he⟩ := mem_iUnion.mp (hWV hx.2)
  exact ⟨e, fun j => ⟨hUA _ ⟨mem_iInter.mp he j, hx.1⟩, hx⟩⟩

/-- A finite ball cover, with s copies of each ball, gives existence. -/
theorem coverBelow_exists (hX : IsCompact X) (hD : 0 < D) (s : ℕ) :
    ∃ n, CoverBelow X D s n := by
  classical
  obtain ⟨t, ht⟩ := hX.elim_finite_subcover (fun x => ball x (D/3))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (by linarith)⟩)
  let e := Fintype.equivFin (↥t × Fin s)
  refine ⟨_, fun i => X ∩ ball (e.symm i).1.val (D/3), fun i => ⟨inter_subset_left, ?_⟩, ?_⟩
  · have h : X ∩ ball (e.symm i).1.val (D/3) ⊆ closedBall (e.symm i).1.val (D/3) :=
      inter_subset_right.trans ball_subset_closedBall
    exact (diam_le_of_subset_closedBall (by linarith) h).trans_lt (by linarith)
  · intro x hx
    obtain ⟨y, hy, hyx⟩ := mem_iUnion₂.mp (ht hx)
    let f : Fin s ↪ Fin (Fintype.card (↥t × Fin s)) :=
      ⟨fun j => e (⟨y, hy⟩, j), fun _ _ he => congrArg Prod.snd (e.injective he)⟩
    refine ⟨f, fun j => ⟨hx, ?_⟩⟩
    change x ∈ ball (e.symm (e (⟨y, hy⟩, j))).1.val (D/3)
    rw [e.symm_apply_apply]
    exact hyx

theorem coverNumber_spec (hX : IsCompact X) (hD : 0 < D) (s : ℕ) :
    CoverBelow X D s (coverNumber X D s) :=
  Nat.sInf_mem (s := {n | CoverBelow X D s n}) (coverBelow_exists hX hD s)

theorem CoverBelow.number_le (h : CoverBelow X D s n) : coverNumber X D s ≤ n :=
  Nat.sInf_le (s := {k | CoverBelow X D s k}) h

theorem coverNumber_le_iff (hX : IsCompact X) (hD : 0 < D) :
    coverNumber X D s ≤ n ↔ CoverBelow X D s n :=
  ⟨(coverNumber_spec hX hD s).pad hD, CoverBelow.number_le⟩

/-- Endpoints at distance D from at least one member of the set. -/
def endpoints (X : Set E) (D : ℝ) : Set E :=
  {x | x ∈ X ∧ ∃ y ∈ X, dist x y = D}

/-- The closed set E of §17. -/
def branchSet (X : Set E) (D : ℝ) : Set E :=
  closure {x | x ∈ X ∧ ∃ y ∈ X, ∃ z ∈ X, dist x y = D ∧ dist x z = D ∧ y ≠ z}

theorem compact_endpoints (hX : IsCompact X) (D : ℝ) : IsCompact (endpoints X D) := by
  have he : endpoints X D = Prod.fst '' ((X ×ˢ X) ∩ {p | dist p.1 p.2 = D}) := by
    ext x
    constructor
    · rintro ⟨hx, y, hy, he⟩
      exact ⟨(x, y), ⟨⟨hx, hy⟩, he⟩, rfl⟩
    · rintro ⟨⟨x,y⟩, ⟨⟨hx, hy⟩, he⟩, rfl⟩
      exact ⟨hx, y, hy, he⟩
  rw [he]
  exact ((hX.prod hX).inter_right
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)).image continuous_fst

theorem branchSet_subset_endpoints (hX : IsCompact X) (D : ℝ) :
    branchSet X D ⊆ endpoints X D := by
  apply closure_minimal _ (compact_endpoints hX D).isClosed
  rintro x ⟨hx, y, hy, _, _, he, _⟩
  exact ⟨hx, y, hy, he⟩

theorem compact_branchSet (hX : IsCompact X) (D : ℝ) : IsCompact (branchSet X D) :=
  (compact_endpoints hX D).of_isClosed_subset isClosed_closure (branchSet_subset_endpoints hX D)

/-- After the endpoints have been covered, any remaining points can
receive all labels. The case with no diameter pairs is included. -/
theorem coverBelow_endpoints (hX : IsCompact X) (hD : 0 < D) (hd : diam X ≤ D)
    (hs : s ≤ n) (h : CoverBelow (endpoints X D) D s n) : CoverBelow X D s n := by
  rcases lt_or_eq_of_le hd with hl | he
  · exact ⟨fun _ => X, fun _ => ⟨Subset.rfl, hl⟩, fun _ hx => ⟨Fin.castLEEmb hs, fun _ => hx⟩⟩
  subst D
  have hx : X.Nonempty := by
    rcases X.eq_empty_or_nonempty with rfl | hx
    · simp [diam_empty] at hD
    · exact hx
  obtain ⟨x, hx, y, hy, hxy⟩ := exists_dist_eq_diam_of_isCompact hX hx
  have hs' : endpoints X (diam X) ⊆ X := fun _ h => h.1
  have hxe : x ∈ endpoints X (diam X) := ⟨hx, y, hy, hxy⟩
  have hye : y ∈ endpoints X (diam X) := ⟨hy, x, hx, (dist_comm _ _).trans hxy⟩
  have hd' : diam (endpoints X (diam X)) = diam X :=
    le_antisymm (diam_mono hs' hX.isBounded)
      (hxy.symm.trans_le (dist_le_diam_of_mem (compact_endpoints hX _).isBounded hxe hye))
  have h' : StrictMultiCover (endpoints X (diam X)) s n :=
    coverBelow_diam.mp (by rw [hd']; exact h)
  exact h'.extend hX ⟨x, hxe⟩ hs' hd' hD fun _ hx y hy hd => ⟨hx, y, hy, hd⟩

end BorsukParity
