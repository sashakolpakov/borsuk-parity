module

public import BorsukParity.ProjectionDiameter

@[expose] public section

/-! In a two-dimensional omitted space take one diameter vector.
Its eigenvalues are 1, 0 and −1. A perpendicular second form then
has equal diagonal entries on the two extreme axes. -/

open Metric Set
open scoped InnerProductSpace

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : V → E} {W : Submodule ℝ E}

private theorem perpendicular {U : Submodule ℝ E} (hu : Module.finrank ℝ U = 2)
    {a : E} (ha : a ∈ U) (hn : a ≠ 0) :
    ∃ B : E, B ∈ U ∧ B ≠ 0 ∧ ⟪B,a⟫_ℝ = 0 := by
  let v : U := ⟨a,ha⟩
  have hv : v ≠ 0 := fun e => hn (congrArg Subtype.val e)
  have hr := (ℝ ∙ v).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv,hu] at hr
  let : Nontrivial (ℝ ∙ v)ᗮ := Module.finrank_pos_iff.mp (by omega : 0 < Module.finrank ℝ (ℝ ∙ v)ᗮ)
  obtain ⟨b,hb⟩ := exists_ne (0 : (ℝ ∙ v)ᗮ)
  refine ⟨b.val.val,b.val.property,fun e => hb (Subtype.ext (Subtype.ext e)),?_⟩
  change ⟪b.val,v⟫_ℝ = 0
  exact inner_eq_zero_symm.mp (Submodule.mem_orthogonal_singleton_iff_inner_right.mp b.property)

theorem omitted_axes (h : ProjectorModel p) (hu : Module.finrank ℝ Wᗮ = 2) :
    ∃ (b : OrthonormalBasis (Fin 3) ℂ V) (B : E),
      p (b 0) - p (b 2) ∈ Wᗮ ∧ B ∈ Wᗮ ∧ B ≠ 0 ∧
      ⟪B,p (b 0)⟫_ℝ = ⟪B,p (b 2)⟫_ℝ := by
  obtain ⟨_,⟨x,hx,rfl⟩,_,⟨y,hy,rfl⟩,hd,ha⟩ := h.diameter_in_subspace Wᗮ hu.ge
  have hx' : ‖x‖ = 1 := by simpa using hx
  have hy' : ‖y‖ = 1 := by simpa using hy
  have he : dist (p x) (p y)^2 = 2 := by rw [hd,h.diam_sq]
  have hn : p x - p y ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e,dist_self] at he
    norm_num at he
  obtain ⟨B,hB,hne,heq⟩ := perpendicular hu ha hn
  rw [inner_sub_right,sub_eq_zero] at heq
  rw [h.dist_sq hx' hy'] at he
  have ho : ⟪x,y⟫_ℂ = 0 := norm_eq_zero.mp (by nlinarith)
  let s : Set (Fin 3) := {0,2}
  let f : Fin 3 → V := fun i => if i = 0 then x else y
  have hf : Orthonormal ℂ (s.domRestrict f) := by
    constructor
    · rintro ⟨i,hi⟩
      simp [Set.domRestrict,f,apply_ite norm,hx',hy']
    · rintro ⟨i,hi⟩ ⟨j,hj⟩ hij
      have hd : i ≠ j := fun e => hij (Subtype.ext e)
      simp only [s,Set.mem_insert_iff,Set.mem_singleton_iff] at hi hj
      rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
        simp_all [Set.domRestrict,f,inner_eq_zero_symm.mp ho]
  obtain ⟨b,hb⟩ := hf.exists_orthonormalBasis_extension_of_card_eq (by rw [Fintype.card_fin,h.dim])
  have h0 : b 0 = x := by rw [hb 0 (by simp [s])]; simp [f]
  have h2 : b 2 = y := by rw [hb 2 (by simp [s])]; simp [f]
  exact ⟨b,B,by rw [h0,h2]; exact ha,hB,hne,by rw [h0,h2]; exact heq⟩

end BorsukParity.ProjectorModel
