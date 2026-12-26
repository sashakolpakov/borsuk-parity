module

public import BorsukParity.DefectRank

@[expose] public section

/-! Closed cells in representative space give a compact cover of the
projected model. On a compact cell, excluding every diameter pair
makes the diameter strictly smaller. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : V → E}

/-- Transfer a finite cover by closed cells on the unit sphere to a
strict partition of the projected set. The cells can overlap and need
not be invariant under changes of the representative's phase. -/
theorem phase_partition (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : 2 ≤ Module.finrank ℝ W) {ι : Type} [Fintype ι] {n : ℕ}
    (hn : Fintype.card ι = n) (A : ι → Set V) (ha : ∀ i, IsClosed (A i))
    (hc : ∀ x : V, ‖x‖ = 1 → ∃ i, x ∈ A i)
    (hs : ∀ i, ∀ x : V, ‖x‖ = 1 → x ∈ A i → ∀ y : V, ‖y‖ = 1 → y ∈ A i →
      dist (W.starProjection (p x)) (W.starProjection (p y)) ^ 2 = 2 → False) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) n := by
  let C := W.starProjection '' (p '' sphere (0 : V) 1)
  let F (x : V) := W.starProjection (p x)
  let D (i : ι) := F '' (sphere (0 : V) 1 ∩ A i)
  have hcpt : IsCompact C := h.compact.image W.starProjection.continuous
  have hd : diam C ^ 2 = 2 := h.projection_diam_sq hw
  have hp : 0 < diam C := by nlinarith [diam_nonneg (s := C)]
  have hf : ContinuousOn F (sphere (0 : V) 1) :=
    W.starProjection.continuous.comp_continuousOn h.continuous_on_sphere
  have hD (i : ι) : IsCompact (D i) := by
    let := FiniteDimensional.proper ℂ V
    exact ((isCompact_sphere (0 : V) 1).inter_right (ha i)).image_of_continuousOn
      (hf.mono inter_subset_left)
  have hsub (i : ι) : D i ⊆ C := by
    rintro _ ⟨x,⟨hx,_⟩,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,rfl⟩
  have hlt (i : ι) : diam (D i) < diam C := by
    apply diam_lt_of_compact (hD i) hp
    intro a h₁ b h₂
    apply (dist_le_diam_of_mem hcpt.isBounded (hsub i h₁) (hsub i h₂)).lt_of_ne
    obtain ⟨x,⟨hx,hxi⟩,rfl⟩ := h₁
    obtain ⟨y,⟨hy,hyi⟩,rfl⟩ := h₂
    intro he
    exact hs i x (by simpa using hx) hxi y (by simpa using hy) hyi
      ((congrArg (fun t => t^2) he).trans hd)
  let e := Fintype.equivFinOfCardEq hn
  apply CompactCover.partition
  refine ⟨fun i => D (e.symm i),fun _ => ⟨hD _,hlt _⟩,
    Subset.antisymm (iUnion_subset fun _ => hsub _) ?_⟩
  rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩
  obtain ⟨i,hi⟩ := hc x (by simpa using hx)
  refine mem_iUnion.mpr ⟨e i,?_⟩
  rw [e.symm_apply_apply]
  exact ⟨x,⟨hx,hi⟩,rfl⟩

end BorsukParity.ProjectorModel
