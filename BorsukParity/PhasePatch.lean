module

public import BorsukParity.PhasePartition

@[expose] public section

/-! Closing the phase cells near a zero coordinate. The first cell
contains the zero set and is separated from all diameter pairs.
Compactness allows it to absorb a thin strip around the zero set. The
other cells can then be cut back to the complement of the open strip. -/

open Set Metric Filter BorsukFormal
open scoped Topology InnerProductSpace

namespace BorsukParity.ProjectorModel

private theorem enlarge_zero {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (A : Set X) (ha : IsClosed A) (f : X → ℝ) (hf : Continuous f)
    (d : X → X → ℝ) (hd : Continuous (fun p : X × X => d p.1 p.2))
    (h₀ : ∀ x, f x = 0 → x ∈ A) (hs : ∀ x ∈ A, ∀ y ∈ A, d x y = 2 → False) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x, (x ∈ A ∨ |f x| ≤ ε) →
      ∀ y, (y ∈ A ∨ |f y| ≤ ε) → d x y = 2 → False := by
  let K := {p : ℝ × (X × X) | d p.2.1 p.2.2 = 2 ∧
    (p.2.1 ∈ A ∨ |f p.2.1| ≤ p.1) ∧ (p.2.2 ∈ A ∨ |f p.2.2| ≤ p.1)}
  have hc (g : ℝ × (X × X) → X) (hg : Continuous g) :
      IsClosed {p | g p ∈ A ∨ |f (g p)| ≤ p.1} :=
    (ha.preimage hg).union (isClosed_le (hf.comp hg).abs continuous_fst)
  have hK : IsClosed K :=
    (isClosed_eq (hd.comp continuous_snd) continuous_const).inter
      ((hc _ (continuous_fst.comp continuous_snd)).inter
        (hc _ (continuous_snd.comp continuous_snd)))
  have hzero (x : X) (hx : x ∈ A ∨ |f x| ≤ 0) : x ∈ A :=
    hx.elim id fun he => h₀ _ (abs_nonpos_iff.mp he)
  have hn : (0:ℝ) ∉ Prod.fst '' K := by
    rintro ⟨⟨ε,x,y⟩,⟨hxy,hx,hy⟩,he⟩
    change ε = 0 at he
    subst ε
    exact hs x (hzero _ hx) y (hzero _ hy) hxy
  have ho := (isClosedMap_fst_of_compactSpace K hK).isOpen_compl.mem_nhds hn
  have hp : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε := self_mem_nhdsWithin
  have ho' : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∉ Prod.fst '' K := nhdsWithin_le_nhds ho
  obtain ⟨ε,hε,hout⟩ := (hp.and ho').exists
  exact ⟨ε,hε,fun x hx y hy hxy => hout ⟨(ε,x,y),⟨hxy,hx,hy⟩,rfl⟩⟩

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : V → E}

/-- It suffices to exclude diameter pairs in the first cell and in
the portions of the remaining cells where f is nonzero. -/
theorem phase_patch (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : 2 ≤ Module.finrank ℝ W) (A : Fin 7 → Set V) (ha : ∀ i, IsClosed (A i))
    (hc : ∀ x : V, ‖x‖ = 1 → ∃ i, x ∈ A i) (f : V → ℝ) (hf : Continuous f)
    (h₀ : ∀ x : V, ‖x‖ = 1 → f x = 0 → x ∈ A 0)
    (hs : ∀ i, ∀ x : V, ‖x‖ = 1 → x ∈ A i → ∀ y : V, ‖y‖ = 1 → y ∈ A i →
      dist (W.starProjection (p x)) (W.starProjection (p y)) ^ 2 = 2 →
        (i = 0 ∨ (f x ≠ 0 ∧ f y ≠ 0)) → False) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) 7 := by
  let S := sphere (0 : V) 1
  let := FiniteDimensional.proper ℂ V
  let : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : V) 1)
  let F (x : S) := W.starProjection (p x)
  have hF : Continuous F :=
    W.starProjection.continuous.comp (continuousOn_iff_continuous_domRestrict.mp h.continuous_on_sphere)
  have hn (x : S) : ‖(x:V)‖ = 1 := by simp [S]
  obtain ⟨ε,hε,hsep⟩ := enlarge_zero (Subtype.val ⁻¹' A 0 : Set S)
    ((ha 0).preimage continuous_subtype_val) (fun x : S => f x) (hf.comp continuous_subtype_val)
    (fun x y => dist (F x) (F y) ^ 2) (by fun_prop)
    (fun x hx => h₀ x (hn x) hx)
    (fun x hx y hy he => hs 0 x (hn x) hx y (hn y) hy he (Or.inl rfl))
  let B (i : Fin 7) := if i = 0 then A 0 ∪ {x | |f x| ≤ ε}
    else A i ∩ {x | ε ≤ |f x|}
  refine h.phase_partition hw (Fintype.card_fin 7) B ?_ ?_ ?_
  · intro i
    unfold B
    split
    · exact (ha 0).union (isClosed_le hf.abs continuous_const)
    · exact (ha i).inter (isClosed_le continuous_const hf.abs)
  · intro x hx
    by_cases he : |f x| ≤ ε
    · exact ⟨0,by unfold B; rw [ite_eq_left rfl]; exact Or.inr he⟩
    obtain ⟨i,hi⟩ := hc x hx
    refine ⟨i,?_⟩
    unfold B
    by_cases hi' : i = 0
    · subst i
      rw [ite_eq_left rfl]
      exact Or.inl hi
    rw [ite_eq_right hi']
    exact ⟨hi,(lt_of_not_ge he).le⟩
  · intro i x hx hxi y hy hyi he
    unfold B at hxi hyi
    by_cases hi : i = 0
    · rw [ite_eq_left hi] at hxi hyi
      exact hsep ⟨x,by simpa [S] using hx⟩ hxi ⟨y,by simpa [S] using hy⟩ hyi he
    rw [ite_eq_right hi] at hxi hyi
    exact hs i x hx hxi.1 y hy hyi.1 he (Or.inr
      ⟨abs_pos.mp (hε.trans_le hxi.2),abs_pos.mp (hε.trans_le hyi.2)⟩)

end BorsukParity.ProjectorModel
