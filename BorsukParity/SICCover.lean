module

public import BorsukParity.SICChoices
public import BorsukParity.SICStability
public import BorsukParity.SICGap

@[expose] public section

/-! A compact nine-piece cover. A large score earns a label outright.
In the narrow band below the threshold we admit only the labels chosen
for the nearby equality pattern. Bessel's inequality separates these
two cases, and parallel lines settle conflicts within the band. -/

open Metric Set BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.SIC

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {C : Set E} {s : I → E} {δ : ℝ}

def Near (C : Set E) (s : I → E) (i : I) (x : E) : Prop :=
  ∃ m k, Allowed C s m k i ∧ ∀ j ∉ line m k, 49/100 ≤ score s x j

def piece (C : Set E) (s : I → E) (δ : ℝ) (i : I) : Set E :=
  C ∩ {x | 1/2-δ/2 ≤ score s x i ∧ (1/2+δ ≤ score s x i ∨ Near C s i x)}

private theorem closed_near (C : Set E) (s : I → E) (i : I) :
    IsClosed {x | Near C s i x} := by
  unfold Near
  simp only [ofPred_exists]
  apply isClosed_iUnion_of_finite
  intro m
  apply isClosed_iUnion_of_finite
  intro k
  by_cases h : Allowed C s m k i
  · simp only [h,true_and,ofPred_forall]
    apply isClosed_iInter
    intro j
    apply isClosed_iInter
    intro _
    exact isClosed_le continuous_const (by unfold score; fun_prop)
  simp [h]

private theorem compact_piece (hc : IsCompact C) (s : I → E) (δ : ℝ) (i : I) :
    IsCompact (piece C s δ i) := by
  have hs : Continuous (fun x => score s x i) := by unfold score; fun_prop
  exact hc.inter_right ((isClosed_le continuous_const hs).inter
    ((isClosed_le continuous_const hs).union (closed_near C s i)))

namespace Design

variable [FiniteDimensional ℝ E]

private theorem cover (h : Design C s) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∃ i, x ∈ piece C s δ i := by
  obtain ⟨δ,hd,hd',hg⟩ := gap (s := s) h.compact
  refine ⟨δ,hd,?_⟩
  intro x hx
  by_cases hu : ∀ i, score s x i ≤ 1/2+δ
  · obtain ⟨hc,h₁,h₂,h₃⟩ := stability hd hd' (h.nonneg hx) (h.frame.sum x) (h.squares hx) hu
    have he := hg _ hc x hx h₁ h₂ (h.nonneg hx) hu
    obtain ⟨y,hy,e⟩ := he
    obtain ⟨m,k,hZ⟩ := h.lines y hy _ hc (fun i hi => (e i).trans (ite_eq_left hi))
    rw [hZ] at e h₂ h₃
    obtain ⟨i,hi,hs⟩ := h.choose hx hd (m := m) (k := k) ⟨y,hy,e⟩ h₃
    refine ⟨i,hx,hs,Or.inr ⟨m,k,hi,?_⟩⟩
    intro j hj
    exact le_trans (by linarith) (h₂ j hj)
  push Not at hu
  obtain ⟨i,hi⟩ := hu
  exact ⟨i,hx,by linarith,Or.inl hi.le⟩

private theorem separated (h : Design C s) (hd : 0 < δ) (i : I) :
    Metric.diam (piece C s δ i) < Metric.diam C := by
  have hp : 0 < Metric.diam C := by nlinarith [h.diam, diam_nonneg (s := C)]
  apply diam_lt_of_compact (compact_piece h.compact _ _ _) hp
  rintro x ⟨hx,h₁,h₂⟩ y ⟨hy,h₃,h₄⟩
  by_contra! he
  have he' := le_antisymm (dist_le_diam_of_mem h.compact.isBounded hx hy) he
  have ho : ⟪x,y⟫_ℝ = -1/3 := by
    have hh := h.diam
    rw [← he',dist_eq_norm,norm_sub_sq_real,h.norm x hx,h.norm y hy] at hh
    linarith
  have hb := h.bessel hx hy ho i
  rcases h₂ with h₂|⟨m,k,ha,ha'⟩
  · linarith
  rcases h₄ with h₄|⟨n,l,hb,hb'⟩
  · linarith
  exact ha.conflict hb (h.disjoint hx hy ho ha' hb')

theorem partition (h : Design C s) : StrictPartition C 9 := by
  obtain ⟨δ,hd,hc⟩ := h.cover
  let e := Fintype.equivFinOfCardEq h.frame.card
  refine partition_of_strictCover (C := fun i => piece C s δ (e.symm i))
    (fun i => (compact_piece h.compact _ _ _).isBounded)
    (fun i => h.separated hd _) (Subset.antisymm (iUnion_subset fun _ => inter_subset_left) ?_)
  intro x hx
  obtain ⟨i,hi⟩ := hc x hx
  exact mem_iUnion.mpr ⟨e i,by simpa using hi⟩

end Design
end BorsukParity.SIC
