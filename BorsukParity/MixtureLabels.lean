module

public import BorsukParity.MixtureGeometry
public import BorsukParity.AntipodalLabels

@[expose] public section

/-! Project the possible endpoint labels from the compact space of
decompositions. A pure endpoint occurs on the positive side of the
direction, and the chosen opposite endpoint on the negative side. -/

open Set Metric
open scoped InnerProductSpace

namespace BorsukParity.Mixture
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {W : Submodule ℝ E} {C : Set E}

def Witness (C : Set E) (W : Submodule ℝ E) (u : W) (r : ℝ) (P Q : E) : Prop :=
  Face C u r P Q ∧ dist (W.starProjection P) (W.starProjection Q) = diam (W.starProjection '' C)

private def dataSet (C : Set E) (W : Submodule ℝ E) : Set ((W × ℝ) × (E × E)) :=
  {v | ‖v.1.1‖ = 1 ∧ Witness C W v.1.1 v.1.2 v.2.1 v.2.2}

private theorem compact_data (hc : IsCompact C) : IsCompact (dataSet C W) := by
  let t (v : (W × ℝ) × (E × E)) := v.1.2 • (v.1.1:E)
  let m (v : (W × ℝ) × (E × E)) := v.2.1 - t v
  have ct : Continuous t := by unfold t; fun_prop
  have cm : Continuous m := by unfold m; fun_prop
  let K := (sphere (0:W) 1 ×ˢ Icc (0:ℝ) 2) ×ˢ (C ×ˢ C)
  have hK : IsCompact K := ((isCompact_sphere _ _).prod isCompact_Icc).prod (hc.prod hc)
  have he : dataSet C W = K ∩ {v | ⟪t v,v.2.1⟫_ℝ = 1 ∧ ‖m v‖^2 ≤ 2/3 ∧
      ‖m v‖^2 ≤ ⟪m v,v.2.2⟫_ℝ ∧
      dist (W.starProjection v.2.1) (W.starProjection v.2.2) = diam (W.starProjection '' C) ∧
      ∀ X ∈ C, -1/3 ≤ ⟪m v,X⟫_ℝ} := by
    ext v
    constructor
    · rintro ⟨hu,⟨hr,hp,hq,hs,hb,ht,hl⟩,hd⟩
      exact ⟨⟨⟨by simpa using hu,hr⟩,hp,hq⟩,hs,hb,ht,hd,hl⟩
    · rintro ⟨⟨⟨hu,hr⟩,hp,hq⟩,hs,hb,ht,hd,hl⟩
      exact ⟨by simpa using hu,⟨hr,hp,hq,hs,hb,ht,hl⟩,hd⟩
  rw [he]
  apply hK.inter_right
  simp only [ofPred_and,ofPred_forall]
  refine (isClosed_eq (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) continuous_const).inter
    ((isClosed_le (by fun_prop) (by fun_prop)).inter
    ((isClosed_eq (by fun_prop) continuous_const).inter ?_)))
  exact isClosed_iInter fun X => isClosed_iInter fun _ => isClosed_le continuous_const (by fun_prop)

private def labels (C : Set E) (W : Submodule ℝ E) : Set (W × E) :=
  ((fun v => (v.1.1,W.starProjection v.2.1)) '' dataSet C W) ∪
  ((fun v => (-v.1.1,W.starProjection v.2.2)) '' dataSet C W)

private theorem mem_labels {u : W} {X : E} (h : (u,X) ∈ labels C W) :
    (∃ r P Q, Witness C W u r P Q ∧ W.starProjection P = X) ∨
    (∃ r P Q, Witness C W (-u) r P Q ∧ W.starProjection Q = X) := by
  rcases h with ⟨⟨⟨v,r⟩,P,Q⟩,⟨_,hw⟩,he⟩ | ⟨⟨⟨v,r⟩,P,Q⟩,⟨_,hw⟩,he⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Or.inl ⟨r,P,Q,hw,rfl⟩
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact Or.inr ⟨r,P,Q,by simpa using hw,rfl⟩

/-- The sharp dimension term for any projection admitting at least one
orientation of the witness construction in each direction. -/
theorem lower_of_witnesses (hc : IsCompact C) (hn : ∀ X ∈ C, ‖X‖^2 = 2/3)
    (hl : ∀ X ∈ C, ∀ Y ∈ C, -1/3 ≤ ⟪X,Y⟫_ℝ)
    {s n : ℕ} (hs : 1 ≤ s) (hw : 1 ≤ Module.finrank ℝ W)
    (hcov : StrictMultiCover (W.starProjection '' C) s n)
    (hex : ∀ u : W, ‖u‖ = 1 → ∃ r P Q, Witness C W u r P Q ∨ Witness C W (-u) r P Q) :
    2*s + Module.finrank ℝ W - 1 ≤ n := by
  apply lower_of_antipodal_labels W (hc.image W.starProjection.continuous) hs hw hcov (labels C W)
  · have hK := compact_data (W := W) hc
    exact (hK.image (by fun_prop)).union (hK.image (by fun_prop))
  · intro u hu
    obtain ⟨r,P,Q,h | h⟩ := hex u hu
    · exact ⟨_,mem_image_of_mem _ h.1.left,Or.inl ⟨((u,r),P,Q),⟨hu,h⟩,rfl⟩⟩
    · exact ⟨_,mem_image_of_mem _ h.1.right,Or.inr ⟨((-u,r),P,Q),⟨by simpa,h⟩,
        Prod.ext (neg_neg u) rfl⟩⟩
  · intro u x y hx hy
    have hy' := mem_labels hy
    rw [neg_neg] at hy'
    rcases mem_labels hx with ⟨r,P,Q,h,rfl⟩ | ⟨r,P,Q,h,rfl⟩ <;>
      rcases hy' with ⟨s,A,B,g,rfl⟩ | ⟨s,A,B,g,rfl⟩
    · rw [← opposite hn hl h.1 g.1,h.2]
    · rw [same hn h.1 g.1,g.2]
    · rw [← same hn h.1 g.1,dist_comm,h.2]
    · rw [opposite hn hl g.1 h.1,dist_comm,h.2]

end BorsukParity.Mixture
