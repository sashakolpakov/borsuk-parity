module

public import BorsukParity.VectorSpectrum
public import BorsukParity.LowDegrees
public import BorsukParity.SpherePair
public import BorsukParity.TangentExpansion

@[expose] public section

/-! From the symmetric latitude sample to the spectral estimates.
The joint law is fixed before the field is chosen. In particular, a
single pair can be used to test several fields at once. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity

open SphereLaw Spherical

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {d : ℕ}

theorem sphere_expansion (hd : Module.finrank ℝ E = d) (hm : 13 ≤ d) :
    HasSphereSpectrum (uniform (E := E)) (d:ℝ) G := by
  intro a ma ha t ht
  obtain ⟨π,hπ,hf,hs,hM,hT⟩ := sphere_pair hd hm ht
  obtain ⟨x,v,he,hv,hi,hn,hr⟩ := vector_expansion hf hs
    (by exact_mod_cast hm : 13 ≤ (d:ℝ)) ht hM a ma ha
  obtain ⟨h0,T,h1,hl⟩ := low_degrees power power_ae x v hv hi
  refine ⟨fun j => ‖v j‖^2,T,π,hπ,hf,hs,hT,fun j => sq_nonneg _,hn,?_,h1,?_,hr⟩
  · exact h0.trans (by rw [integral_congr_ae he])
  · intro L
    exact (hl L).trans (integral_congr_ae
      (he.mono fun u hu => congrArg (fun z => ⟪L (u:E),z⟫_ℝ) hu))

/-- The full spectral input on each tangent sphere of dimension d−2. -/
theorem fiber_expansion (p : Directions E) (hd : Module.finrank ℝ E = d) (hd' : 14 ≤ d) :
    HasLatitudeSpectrum (fiberLaw p hd (by omega)) (↑(d-1):ℝ) := by
  have hr : Module.finrank ℝ (plane p) = d-1 := by
    have := plane_rank p hd (by omega)
    omega
  let : Nontrivial (plane p) := (Module.finrank_pos_iff (R := ℝ)).mp (by omega)
  exact tangent_expansion p hd (by omega) (sphere_expansion hr (by omega))

theorem latitude_expansion (hd : 14 ≤ d) : LatitudeExpansion d := by
  intro h
  let : NeZero d := ⟨by omega⟩
  intro p
  exact fiber_expansion p (by simp) hd

end BorsukParity
