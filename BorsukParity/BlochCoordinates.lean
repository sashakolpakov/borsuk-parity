module

public import BorsukParity.ProjectorGeometry
public import BorsukParity.BlochScalars
public import Mathlib.Tactic.Choose

@[expose] public section

/-! A Bloch sphere in the projective plane. The choice of a unit vector
over a point of the sphere can jump in phase. The squared absolute inner
product identity shows directly that the projector varies continuously. -/

open Metric
open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : V → E} {z : V}

/-- Spherical coordinates in an orthonormal pair x,y. The two poles
represent the lines through x and y. -/
theorem bloch_frame (h : ProjectorModel p) {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hzx : ⟪z,x⟫_ℂ = 0) (hzy : ⟪z,y⟫_ℂ = 0) (hxy : ⟪x,y⟫_ℂ = 0) :
    ∃ X : EuclideanSpace ℝ (Fin 3) → V,
      (∀ u, ‖u‖ = 1 → ‖X u‖ = 1) ∧ (∀ u, ⟪z,X u⟫_ℂ = 0) ∧
      (∀ u, ‖u‖ = 1 → ∀ v, ‖v‖ = 1 → 2 * ‖⟪X u,X v⟫_ℂ‖^2 = 1 + ⟪u,v⟫_ℝ) ∧
      ContinuousOn (fun u => p (X u)) (sphere 0 1) ∧
      ∀ u, ‖u‖ = 1 → 2 * ‖⟪x,X u⟫_ℂ‖^2 = 1 + u 0 ∧ 2 * ‖⟪y,X u⟫_ℂ‖^2 = 1 - u 0 := by
  have hyx : ⟪y,x⟫_ℂ = 0 := by rw [← inner_conj_symm, hxy, map_zero]
  choose! a b hab using bloch_scalars
  let X (u : EuclideanSpace ℝ (Fin 3)) := a u • x + b u • y
  have hX (u) (hu : ‖u‖ = 1) : ‖X u‖ = 1 := by
    have ho : ⟪a u • x,b u • y⟫_ℂ = 0 := by
      rw [inner_smul_left,inner_smul_right,hxy,mul_zero,mul_zero]
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    unfold X
    rw [pow_two,norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho,
      ← pow_two,← pow_two,norm_smul,norm_smul,hx,hy,mul_one,mul_one,one_pow]
    exact (hab u hu).1
  have hi (u) (hu : ‖u‖ = 1) (v) (hv : ‖v‖ = 1) :
      2 * ‖⟪X u,X v⟫_ℂ‖^2 = 1 + ⟪u,v⟫_ℝ := by
    have he : ⟪X u,X v⟫_ℂ = conj (a u) * a v + conj (b u) * b v := by
      simp only [X,inner_add_left,inner_add_right,inner_smul_left,inner_smul_right,
        hxy,hyx,inner_self_eq_one_of_norm_eq_one hx,inner_self_eq_one_of_norm_eq_one hy]
      ring
    rw [he]
    exact bloch_inner (hab u hu) (hab v hv)
  refine ⟨X,hX,?_,hi,?_,?_⟩
  · intro u
    simp only [X,inner_add_right,inner_smul_right,hzx,hzy,mul_zero,add_zero]
  · rw [Metric.continuousOn_iff]
    intro u hu ε hε
    refine ⟨ε,hε,?_⟩
    intro v hv hvu
    have hnu : ‖u‖ = 1 := by simpa using hu
    have hnv : ‖v‖ = 1 := by simpa using hv
    refine lt_of_le_of_lt ((sq_le_sq₀ dist_nonneg dist_nonneg).mp ?_) hvu
    have hs : 2 * dist (p (X v)) (p (X u))^2 = dist v u ^ 2 := by
      rw [h.dist_sq (hX v hnv) (hX u hnu),dist_eq_norm,norm_sub_sq_real,hnv,hnu]
      linarith [hi v hnv u hnu]
    linarith [sq_nonneg (dist (p (X v)) (p (X u)))]
  · intro u hu
    simp only [X,inner_add_right,inner_smul_right,hxy,hyx,mul_zero,add_zero,zero_add,
      inner_self_eq_one_of_norm_eq_one hx,inner_self_eq_one_of_norm_eq_one hy,mul_one]
    constructor <;> linarith only [(hab u hu).1,(hab u hu).2.1]

/-- A continuous family of projectors in the complement of a fixed line.
Antipodal points represent orthogonal lines. -/
theorem bloch_pair (h : ProjectorModel p) (hz : ‖z‖ = 1) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → E, ContinuousOn f (sphere 0 1) ∧
      ∀ u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        ∃ x y : V, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ ⟪x,y⟫_ℂ = 0 ∧ ⟪z,x⟫_ℂ = 0 ∧
          ⟪z,y⟫_ℂ = 0 ∧ f u = p x ∧ f (-u) = p y := by
  let : Fact (Module.finrank ℂ V = 2+1) := ⟨h.dim⟩
  let e := OrthonormalBasis.fromOrthogonalSpanSingleton (𝕜 := ℂ) 2
    (show z ≠ 0 by intro h; simp [h] at hz)
  let w (i : Fin 2) : V := e i
  have hw (i) : ‖w i‖ = 1 := e.orthonormal.1 i
  have hz' (i) : ⟪z,w i⟫_ℂ = 0 :=
    Submodule.mem_orthogonal_singleton_iff_inner_right.mp (e i).property
  have h01 : ⟪w 0,w 1⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨X,hX,ho,hi,hc,_⟩ := h.bloch_frame (hw 0) (hw 1) (hz' 0) (hz' 1) h01
  refine ⟨fun u => p (X u),hc,?_⟩
  intro u hu
  have hnu : ‖u‖ = 1 := by simpa using hu
  have hnv : ‖-u‖ = 1 := (norm_neg _).trans hnu
  refine ⟨X u,X (-u),hX u hnu,hX _ hnv,?_,ho _,ho _,rfl,rfl⟩
  have he := hi u hnu (-u) hnv
  rw [inner_neg_right,inner_self_eq_one_of_norm_eq_one hnu] at he
  exact norm_eq_zero.mp (by nlinarith)

end BorsukParity.ProjectorModel
