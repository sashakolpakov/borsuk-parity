module

public import BorsukParity.SphereExpansion
public import BorsukParity.LatitudeMinimum
public import BorsukParity.PatchAveraging

@[expose] public section

/-! The two inequalities for a finite patch must use the same pair
of directions. Here we prove the displacement estimate for every law
with the latitude moments and state the support-point estimate
proved in SupportBound. Transport to the tangent plane preserves both inequalities. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BorsukParity
open SphereLaw Spherical

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {m t : ℝ}

theorem Spherical.displacement {π : Measure (Directions E × Directions E)}
    [IsProbabilityMeasure π] (hf : MeasurePreserving Prod.fst π uniform)
    (hs : MeasurePreserving Prod.swap π π)
    (hm : 13 ≤ m) (ht : 0 < t) (hl : 1/3 ≤ t^2) (hu : t^2 ≤ 2/5)
    (hπ : MixedMoments π m t) {x : Directions E → G} {v : G} {r : ℝ}
    (hx : ∀ u, dist (x u) v ≤ r) (mx : Measurable x) :
    (∫ uv, dist (x uv.1) (x uv.2)^2 ∂π) ≤ 2*(1+t)*r^2 := by
  have hx' : ∀ u, ‖x u - v‖ ≤ r := fun u => (dist_eq_norm (x u) v) ▸ hx u
  obtain ⟨_,y,_,_,_,hn,hR⟩ := vector_expansion hf hs hm ⟨by linarith,by nlinarith⟩ hπ
    (fun u => x u - v) (mx.sub measurable_const) hx'
  exact field_displacement hm ht hl hu hf (hf.comp hs) hx mx
    (b := fun j => ‖y j‖^2) (fun j => sq_nonneg _) hn hR

/-- The support-point estimate from §10 on the ordinary unit sphere.
Only the finite range case enters the patch bound. -/
def SupportCorrelation (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (m t : ℝ) : Prop :=
  ∀ π : Measure (Directions E × Directions E), IsProbabilityMeasure π →
    MeasurePreserving Prod.fst π uniform → MeasurePreserving Prod.swap π π →
    MixedMoments π m t →
    ∀ a : Directions E → E, Measurable a → (range a).Finite →
      (∀ u v : Directions E, ⟪(u:E),a v⟫_ℝ ≤ ⟪(u:E),a u⟫_ℝ) →
      let h (u : Directions E) := ⟪(u:E),a u⟫_ℝ
      (∫ uv, ⟪a uv.1,a uv.2⟫_ℝ ∂π) ≤
        -t * (∫ u, h u ∂uniform)^2 + m * ((∫ u, h u^2 ∂uniform) - (∫ u, h u ∂uniform)^2)

theorem support_averaging_of_correlation {d : ℕ} (hd : Module.finrank ℝ E = d)
    (hd' : 14 ≤ d) (ht : 0 < t) (hl : 1/3 ≤ t^2) (hu : t^2 ≤ 2/5)
    (p : Directions E) (hc : ∀ [Nontrivial (plane p)], SupportCorrelation (plane p) (↑(d-1):ℝ) t) :
    HasSupportAveraging (fiberLaw p hd (by omega)) (↑(d-1):ℝ) t := by
  have hr : Module.finrank ℝ (plane p) = d-1 := by
    have := plane_rank p hd (by omega)
    omega
  let : Nontrivial (plane p) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  have hm : 13 ≤ d-1 := by omega
  obtain ⟨π,hπ,hf,hs,hM,_⟩ := sphere_pair hr hm (show t ∈ Icc (-1:ℝ) 1 from
    ⟨by linarith,by nlinarith⟩)
  let e := tangentEquiv p
  let J := e.prodCongr e
  have he := tangent_preserving p hd (by omega)
  refine ⟨π.map J, (Measure.isProbabilityMeasure_map_iff J.measurable.aemeasurable).mpr hπ,
    ⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_,?_⟩
  · rw [Measure.map_map measurable_fst J.measurable]
    exact (he.comp hf).map_eq
  · rw [Measure.map_map measurable_snd J.measurable]
    exact (he.comp (hf.comp hs)).map_eq
  · intro x v r mx hx
    rw [integral_map_equiv]
    exact Spherical.displacement hf hs (by exact_mod_cast hm : 13 ≤ (↑(d-1):ℝ))
      ht hl hu hM (x := x ∘ e) (v := v) (fun u => hx _) (mx.comp e.measurable)
  · intro a ma ha ho hmax h
    let b : Directions (plane p) → plane p := fun u =>
      ⟨a (e u), Submodule.mem_orthogonal_singleton_iff_inner_right.mpr (ho _)⟩
    have mb : Measurable b := (ma.comp e.measurable).subtype_mk
    have fb : (range b).Finite := by
      refine (ha.preimage (f := (Subtype.val : plane p → E)) Subtype.val_injective.injOn).subset ?_
      rintro _ ⟨u,rfl⟩
      exact ⟨e u,rfl⟩
    rw [integral_map_equiv,← he.integral_comp' h,← he.integral_comp' (fun u => h u^2)]
    exact hc π hπ hf hs hM b mb fb (fun u v => hmax (e u) (e v))

end BorsukParity
