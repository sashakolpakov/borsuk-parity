module

public import BorsukParity.LatitudeSpectrum
public import BorsukParity.SphereSymmetry

@[expose] public section

/-! Restrict spherical harmonics to the tangent plane and return the pair law
to the ambient space. The transverse moment sees only the orthogonal
projection of the test field. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BorsukParity
open SphereLaw

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [MeasurableSpace F]

/-- Spectral decomposition on a sphere, with values in a possibly
different real inner product space. -/
def HasSphereSpectrum (ν : Measure (Directions F)) (m : ℝ) (G : Type)
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G] : Prop :=
  ∀ (a : Directions F → G), Measurable a → (∀ u, ‖a u‖ ≤ 3) →
    ∀ t ∈ Icc (-1:ℝ) 1, ∃ (b : ℕ → ℝ) (T : F →L[ℝ] G)
      (π : Measure (Directions F × Directions F)),
      IsProbabilityMeasure π ∧ MeasurePreserving Prod.fst π ν ∧
      MeasurePreserving Prod.swap π π ∧
      (∀ g : Directions F → F, Measurable g → (∀ u, ‖g u‖ ≤ 3) →
        (∫ uv, ⟪(uv.2:F) - (-t) • (uv.1:F),g uv.1⟫_ℝ ^ 2 ∂π) ≤ 9*(1-(-t)^2)/(m-1)) ∧
      (∀ j, 0 ≤ b j) ∧ HasSum b (∫ u, ‖a u‖^2 ∂ν) ∧
      b 0 = ‖∫ u, a u ∂ν‖^2 ∧ b 1 = (∫ u, ‖T (u : F)‖^2 ∂ν) ∧
      (∀ L : F →L[ℝ] G, (∫ u, ⟪L (u:F),T (u:F)⟫_ℝ ∂ν) =
        (∫ u, ⟪L (u:F),a u⟫_ℝ ∂ν)) ∧
      HasSum (fun j => latitudeEigen m t j * b j)
        (∫ uv, ⟪a uv.1, a uv.2⟫_ℝ ∂π)

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E]

def tangentEquiv (p : Directions E) :
    Directions (plane p) ≃ᵐ TangentDirections p where
  toFun u := ⟨u.val, u.property, perp p u.val⟩
  invFun v := ⟨flatten p v, v.property.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_subtype_coe.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (measurable_flatten p).subtype_mk

variable [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

theorem tangent_preserving (p : Directions E) {d : ℕ}
    (hd : Module.finrank ℝ E = d) (hd' : 3 ≤ d) [Nontrivial (plane p)] :
    MeasurePreserving (tangentEquiv p) uniform (fiberLaw p hd (by omega)) := by
  refine ⟨(tangentEquiv p).measurable,
    (tangentEquiv p).map_apply_eq_iff_map_symm_apply_eq.mpr ?_⟩
  have h : MeasurableEmbedding (fun u : Directions (plane p) => (u:plane p)) :=
    MeasurableEmbedding.subtype_coe (isClosed_eq continuous_norm continuous_const).measurableSet
  apply h.map_injective
  rw [Measure.map_map h.measurable (tangentEquiv p).symm.measurable]
  exact (fiber_plane p hd hd').symm

omit [Nontrivial E] [FiniteDimensional ℝ E] in
private theorem tangent_transverse (p : Directions E) {m q : ℝ}
    {π : Measure (Directions (plane p) × Directions (plane p))}
    (h : ∀ g : Directions (plane p) → plane p, Measurable g → (∀ u, ‖g u‖ ≤ 3) →
      (∫ uv, ⟪(uv.2:plane p) - q • (uv.1:plane p),g uv.1⟫_ℝ ^ 2 ∂π) ≤ 9*(1-q^2)/(m-1))
    (g : TangentDirections p → E) (hg : Measurable g) (hb : ∀ u, ‖g u‖ ≤ 3) :
    (∫ uv, ⟪(uv.2:E) - q • (uv.1:E),g uv.1⟫_ℝ ^ 2
      ∂π.map ((tangentEquiv p).prodCongr (tangentEquiv p))) ≤ 9*(1-q^2)/(m-1) := by
  let e := tangentEquiv p
  let P := (plane p).orthogonalProjectionOnto
  have hm := P.continuous.measurable.comp (hg.comp e.measurable)
  have hi := h (P ∘ g ∘ e) hm fun u =>
    ((plane p).norm_orthogonalProjectionOnto_apply_le _).trans (hb _)
  rw [integral_map_equiv]
  refine le_of_eq_of_le ?_ hi
  congr 1
  funext uv
  change _ = ⟪(uv.2:plane p) - q • (uv.1:plane p),
    (plane p).orthogonalProjectionOnto (g (e uv.1))⟫_ℝ ^ 2
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

/-- The spherical expansion in dimension d−1 gives the tangent
expansion about any pole in dimension d. -/
theorem tangent_expansion (p : Directions E) {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hd' : 3 ≤ d) [Nontrivial (plane p)]
    (hs : HasSphereSpectrum (uniform (E := plane p)) (↑(d-1) : ℝ) E) :
    HasLatitudeSpectrum (fiberLaw p hd (by omega)) (↑(d-1) : ℝ) := by
  let e := tangentEquiv p
  let J := e.prodCongr e
  let P := (plane p).orthogonalProjectionOnto
  have he := tangent_preserving p hd hd'
  intro a ha hb t ht
  obtain ⟨b, T, π, prob, first, swap, trans, pos, H, H₀, H₁, proj, corr⟩ :=
    hs (a ∘ e) (ha.comp e.measurable) (fun u => hb _) t ht
  refine ⟨b, T.comp P, π.map J, (Measure.isProbabilityMeasure_map_iff J.measurable.aemeasurable).mpr prob,
    ⟨⟨measurable_fst, ?_⟩,⟨measurable_swap, ?_⟩,tangent_transverse p trans⟩,
    pos, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst J.measurable]
    exact (he.comp first).map_eq
  · rw [Measure.map_map measurable_swap J.measurable]
    exact (Measure.map_map J.measurable measurable_swap).symm.trans
      (congrArg (Measure.map J) swap.map_eq)
  · rw [← he.integral_comp' (fun u => ‖a u‖^2)]
    exact H
  · rw [← he.integral_comp' a]
    exact H₀
  · rw [← he.integral_comp' (fun u => ‖T.comp P (u:E)‖^2)]
    change b 1 = ∫ u : Directions (plane p), ‖T (P (u.val:E))‖^2 ∂uniform
    simpa only [P, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self] using H₁
  · rw [← he.integral_comp' (fun u => ⟪(u:E),T.comp P (u:E)⟫_ℝ),
      ← he.integral_comp' (fun u => ⟪(u:E),a u⟫_ℝ)]
    change (∫ u : Directions (plane p), ⟪(u.val:E),T (P (u.val:E))⟫_ℝ ∂uniform) = _
    simp only [P, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    exact proj (plane p).subtypeL
  · rw [integral_map_equiv]
    exact corr

end BorsukParity
