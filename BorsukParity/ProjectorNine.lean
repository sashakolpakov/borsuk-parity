module

public import BorsukParity.SICReferences
public import BorsukParity.SICCover
public import BorsukParity.DefectRank
public import BorsukParity.HighProjections

@[expose] public section

/-! Nine sets are necessary and sufficient for the centered rank-one
complex projectors of order three. The cover uses the original Hesse
references throughout, with a separate choice of labels near a tie. -/

open Metric Set BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel.Columns
open SIC

noncomputable def references (i : I) : space := centered (ref i)

theorem hesse_design : Design source references := by
  have hg (i : I) (x : Vector) (hx : ‖x‖ = 1) :
      score references (centered x) i = ‖⟪ref i,x⟫_ℂ‖^2 := by
    rw [score,references,model.gram _ (ref_unit _) _ hx,sub_add_cancel]
  refine ⟨⟨by decide,column_dimension,fun i => model.norm_sq (ref_unit i),?_⟩,
    model.compact,model.diam_sq,?_,?_,?_,?_,?_⟩
  · intro i j hij
    rw [references,references,model.gram _ (ref_unit _) _ (ref_unit _),ref_overlap hij]
    norm_num
  · rintro _ ⟨x,hx,rfl⟩
    exact model.norm_sq (by simpa using hx)
  · intro i
    exact ⟨ref i, by simpa using ref_unit i,rfl⟩
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [model.gram _ (by simpa using hx) _ (by simpa using hy)]
    linarith [sq_nonneg ‖⟪x,y⟫_ℂ‖]
  · rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ ho
    have hx' : ‖x‖ = 1 := by simpa using hx
    have hy' : ‖y‖ = 1 := by simpa using hy
    rw [model.gram x hx' y hy'] at ho
    obtain ⟨z,hz,_,he⟩ := model.complete_pair hx' hy'
      (norm_eq_zero.mp (by nlinarith : ‖⟪x,y⟫_ℂ‖ = 0))
    exact ⟨z,by simpa using hz,eq_neg_of_add_eq_zero_left ((add_comm _ _).trans he)⟩
  · rintro _ ⟨x,hx,rfl⟩ Z hc hz
    have hx' : ‖x‖ = 1 := by simpa using hx
    exact zeros hx' Z hc fun i hi => (hg i x hx').symm.trans (hz i hi)

theorem nine_partition : StrictPartition source 9 := hesse_design.partition

private theorem nine_minimum {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hr : HighRankBound C)
    (hd : Module.finrank ℝ E = 8) {n : ℕ} (hc : StrictMultiCover C 1 n) : 9 ≤ n := by
  have ht : Module.finrank ℝ (⊤ : Submodule ℝ E) = 8 := by simpa using hd
  have he : ((⊤ : Submodule ℝ E).starProjection : E → E) = id := by
    funext x
    exact Submodule.starProjection_eq_self_iff.mpr Submodule.mem_top
  have hl := hr ⊤ (by omega) 1 n le_rfl
  rw [ht,he,image_id] at hl
  have := hl hc
  omega

theorem nine_le {n : ℕ} (h : StrictPartition source n) : 9 ≤ n :=
  nine_minimum high_rank_lower column_dimension (strictMultiCover_one_iff model.compact.isBounded |>.mpr h)

end BorsukParity.ProjectorModel.Columns
