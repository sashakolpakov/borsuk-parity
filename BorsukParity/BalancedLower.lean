module

public import BorsukParity.BalancedRank
public import BorsukParity.ProjectionLowRank

@[expose] public section

/-! Lower bounds from a diameter pair and from a connected sphere of
antipodal diameter pairs. These bounds determine all multiplicities for
balanced two-dimensional projections and for line projections. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {p : V → E} {W : Submodule ℝ E} {s n : ℕ}

private theorem labels_of_diameter {X : Type*} [MetricSpace X] {C : Set X}
    (hc : IsCompact C) {A : Fin n → Set X} (ha : ∀ i, A i ⊆ C ∧ diam (A i) < diam C)
    (hcov : ∀ x ∈ C, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ A (e j))
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) (hd : dist x y = diam C) :
    2*s ≤ n ∧ (n ≤ 2*s → ∀ i, x ∈ A i ∨ y ∈ A i) := by
  obtain ⟨e, he⟩ := hcov x hx
  obtain ⟨f, hf⟩ := hcov y hy
  have hdif : ∀ i j, e i ≠ f j := by
    intro i j hij
    have hm : y ∈ A (e i) := hij.symm ▸ hf j
    have h := (dist_le_diam_of_mem (hc.isBounded.subset (ha _).1) (he i) hm).trans_lt (ha _).2
    exact h.ne hd
  have hi := e.injective.sumElim f.injective hdif
  have hk := Fintype.card_le_of_injective _ hi
  simp only [Fintype.card_sum,Fintype.card_fin] at hk
  refine ⟨by omega,?_⟩
  intro hn i
  have hb := (Fintype.bijective_iff_injective_and_card (Sum.elim e f)).mpr
    ⟨hi, by simp only [Fintype.card_sum,Fintype.card_fin]; omega⟩
  obtain ⟨j,rfl⟩ := hb.2 i
  cases j with
  | inl a => exact Or.inl (he a)
  | inr a => exact Or.inr (hf a)

/-- A single diameter pair forces two disjoint families of labels. -/
theorem two_mul_le {X : Type*} [MetricSpace X] {C : Set X}
    (hc : IsCompact C) (hp : 0 < diam C) (hcov : StrictMultiCover C s n) : 2*s ≤ n := by
  have hn : C.Nonempty := by
    by_contra! he
    simp [he] at hp
  obtain ⟨x,hx,y,hy,hd⟩ := exists_dist_eq_diam_of_isCompact hc hn
  obtain ⟨_,ha,hh⟩ := hcov
  exact (labels_of_diameter hc ha hh hx hy hd).1

/-- The entire boundary of the half-diameter ball occurs in a balanced
projection, even if its interior is missing. -/
theorem balanced_sphere (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u)
    {u : W} (hu : u ∈ sphere (0 : W) (diam (p '' sphere (0 : V) 1) / 2)) :
    (u:E) ∈ W.starProjection '' (p '' sphere (0 : V) 1) := by
  have hr : ‖(u:E)‖ = diam (p '' sphere (0 : V) 1) / 2 := by simpa using hu
  have hp : 0 < ‖(u:E)‖ := by nlinarith [h.diam_sq, norm_nonneg (u:E)]
  obtain ⟨x,hx,y,hy,hyx,hx',a,ha⟩ := h.balanced_pair hb u (norm_pos_iff.mp hp)
  have he := congrArg norm ha
  rw [norm_smul, Real.norm_eq_abs, hx', ← hr] at he
  have he' := mul_right_cancel₀ hp.ne' (he.trans (one_mul _).symm)
  rcases sq_eq_one_iff.mp (show a^2 = 1 by rw [← sq_abs,he',one_pow]) with h1|h1
  · exact ⟨x,hx,by simpa [h1] using ha⟩
  · exact ⟨y,hy,by simpa [hyx,h1] using ha⟩

/-- The connected sphere of antipodal pairs forces one more label than
a single pair. Equality with 2s would put each label on exactly one
point of every pair, also after taking closures. -/
theorem balanced_lower (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u)
    (hw : 2 ≤ Module.finrank ℝ W) (hs : 1 ≤ s)
    (hcov : StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n) :
    2*s + 1 ≤ n := by
  let C := p '' sphere (0 : V) 1
  let S := sphere (0 : W) (diam C / 2)
  let X := W.starProjection '' C
  have hc : IsCompact X := h.compact.image W.starProjection.continuous
  have hm (u : W) (hu : u ∈ S) : (u:E) ∈ X := h.balanced_sphere hb hu
  have hneg (u : W) (hu : u ∈ S) : -u ∈ S := by simpa [S] using hu
  have hd (u : W) (hu : u ∈ S) : dist (u:E) ((-u:W):E) = diam X := by
    have hu' : ‖(u:E)‖ = diam C / 2 := by simpa [S] using hu
    change dist (u:E) (-(u:E)) = _
    rw [dist_eq_norm, sub_neg_eq_add, ← two_smul ℝ, norm_smul,
      Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2), hu']
    have he : diam X = diam C := h.projection_diam hw
    rw [he]
    ring
  have hr : 1 < Module.rank ℝ W := by
    rw [← Module.finrank_eq_rank]
    exact_mod_cast hw
  have hconn : IsConnected S :=
    isConnected_sphere hr (0 : W) (div_nonneg diam_nonneg (by norm_num))
  obtain ⟨A,ha,hh⟩ := hcov
  obtain ⟨u,hu⟩ := hconn.nonempty
  obtain ⟨e,he⟩ := hh _ (hm _ hu)
  let i := e ⟨0,hs⟩
  let B := closure (A i)
  let P := (fun x : W => (x:E)) ⁻¹' B
  let N := (fun x : W => ((-x:W):E)) ⁻¹' B
  by_contra! hn
  have hsub : S ⊆ P ∪ N := by
    intro x hx
    have hpair := labels_of_diameter hc ha hh (hm _ hx) (hm _ (hneg x hx)) (hd x hx)
    exact (hpair.2 (by omega) i).imp (fun h => subset_closure h) (fun h => subset_closure h)
  have hup : u ∈ P := subset_closure (he ⟨0,hs⟩)
  have hun : -u ∈ N := by
    change ((- -u : W) : E) ∈ B
    rw [neg_neg]
    exact hup
  have hp : IsClosed P := isClosed_closure.preimage continuous_subtype_val
  have hn' : IsClosed N := isClosed_closure.preimage (continuous_subtype_val.comp continuous_neg)
  obtain ⟨x,hx,hxp,hxn⟩ := isPreconnected_closed_iff.mp hconn.isPreconnected P N hp hn' hsub
    ⟨u,hu,hup⟩ ⟨-u,hneg u hu,hun⟩
  have hle : dist (x:E) ((-x:W):E) ≤ diam (closure (A i)) :=
    dist_le_diam_of_mem (hc.isBounded.subset (ha i).1).closure hxp hxn
  rw [hd x hx, diam_closure] at hle
  exact (ha i).2.not_ge hle

/-- The exact multicover threshold on a balanced plane. -/
theorem balanced_plane_iff (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u)
    (hw : Module.finrank ℝ W = 2) (hs : 1 ≤ s) :
    StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n ↔ 2*s + 1 ≤ n := by
  refine ⟨h.balanced_lower hb hw.ge hs, ?_⟩
  intro hn
  have hp : 0 < diam (p '' sphere (0 : V) 1) := by
    nlinarith [h.diam_sq, diam_nonneg (s := p '' sphere (0 : V) 1)]
  rw [← coverBelow_diam, h.projection_diam hw.ge]
  exact (balanced_cover h.compact hp hb hs).pad hp (by omega)

/-- The exact multicover threshold on every line. -/
theorem line_iff (h : ProjectorModel p) (hw : Module.finrank ℝ W = 1) :
    StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n ↔ 2*s ≤ n := by
  let X := W.starProjection '' (p '' sphere (0 : V) 1)
  have hc : IsCompact X := h.compact.image W.starProjection.continuous
  have hp : 0 < diam X := h.projection_pos (by omega)
  refine ⟨two_mul_le hc hp, ?_⟩
  intro hn
  obtain ⟨A,ha,hh⟩ := (strictMultiCover_one_iff hc.isBounded).mpr (h.line_projection hw)
  let e : Fin 2 × Fin s ≃ Fin (2*s) := finProdFinEquiv
  apply CoverBelow.pad (n := 2*s) _ hp hn
  refine ⟨fun i => A (e.symm i).1, fun i => ha _, ?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := hh _ hx
  let j : Fin s ↪ Fin (2*s) := ⟨fun k => e (f 0,k), fun k l h => congrArg Prod.snd (e.injective h)⟩
  refine ⟨j, fun k => ?_⟩
  change x ∈ A (e.symm (e (f 0,k))).1
  rw [e.symm_apply_apply]
  exact hf 0

/-- The remaining projection bound concerns only subspaces of rank
at least three on which the supporting slab is unbalanced in some
direction. -/
theorem projectionBound_unbalanced (h : ProjectorModel p) :
    ProjectionBound (p '' sphere (0 : V) 1) ↔
      ∀ W : Submodule ℝ E, 3 ≤ Module.finrank ℝ W →
        (∃ u ∈ W, ¬ BalancedScore (p '' sphere (0 : V) 1) u) →
        StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1))
          (Module.finrank ℝ W + 1) := by
  rw [h.projectionBound_iff]
  refine ⟨fun hπ W hw _ => hπ W hw, ?_⟩
  intro hπ W hw
  by_cases hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u
  · have hp : 0 < diam (p '' sphere (0 : V) 1) := by
      nlinarith [h.diam_sq, diam_nonneg (s := p '' sphere (0 : V) 1)]
    rw [← strictMultiCover_one_iff (h.compact.image W.starProjection.continuous).isBounded,
      ← coverBelow_diam,h.projection_diam (by omega)]
    exact (balanced_cover h.compact hp hb (s := 1) le_rfl).pad hp (by omega)
  push Not at hb
  exact hπ W hw hb

end BorsukParity.ProjectorModel
