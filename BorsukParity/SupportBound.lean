module

public import BorsukParity.SupportDisplacement
public import BorsukParity.SupportComponents
public import BorsukParity.SupportSeries
public import BorsukParity.SupportNorm
public import BorsukParity.SupportCoefficients

@[expose] public section

/-! The support-point estimate of §10. The adjacent degrees of the scalar
support function determine every vector projection. After summing, the
constant term gives the squared mean and the other terms give the variance. -/

open MeasureTheory Set
open scoped InnerProductSpace

namespace BorsukParity
open SphereLaw Spherical

variable {E G : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

private theorem identify_bands {x : Space E G} {v : ℕ → Space E G}
    (hv : ∀ j, v j ∈ Degree.layer power j)
    (hi : ∀ j y, y ∈ Degree.layer power j → ⟪y,v j⟫_ℝ = ⟪y,x⟫_ℝ) :
    v = fun j => band j x := by
  funext j
  have he : band j (v j) = v j := Submodule.starProjection_eq_self_iff.mpr (hv j)
  apply ext_inner_left ℝ
  intro y
  rw [← he,← band_symm,hi j _ (band_mem j y),band_symm]

theorem support_correlation {m : ℕ} (hd : Module.finrank ℝ E = m) (hm : 13 ≤ m)
    {t : ℝ} (ht : 0 < t) (hl : 1/3 ≤ t^2) (hu : t^2 ≤ 2/5)
    (hc : 4*t^4+(3*(m:ℝ)-6)*t^2 ≤ m) : SupportCorrelation E m t := by
  intro π hprob hf hs hπ A ma fa ha H
  have hm' : 13 ≤ (m:ℝ) := by exact_mod_cast hm
  have ht' : t ∈ Icc (-1:ℝ) 1 := ⟨by linarith, by nlinarith⟩
  obtain ⟨C,hC⟩ := fa.isBounded.exists_norm_le
  have hb (u : Directions E) : ‖A u‖ ≤ C := hC _ (mem_range_self u)
  have hH : Measurable H := measurable_subtype_coe.inner ma
  have hHC (u : Directions E) : ‖H u‖ ≤ C := by
    rw [Real.norm_eq_abs]
    apply (abs_real_inner_le_norm (u:E) (A u)).trans
    rw [show ‖(u:E)‖ = 1 from u.property,one_mul]
    exact hb u
  obtain ⟨a,v,ea,hv,hi,_,hr⟩ := vector_expansion hf hs hm' ht' hπ A ma hb
  obtain ⟨h,w,eh,hw,hw',hsum,_⟩ := vector_expansion hf hs hm' ht' hπ H hH hHC
  have h0 := (low_degrees power power_ae h w hw hw').1
  rw [integral_congr_ae eh,Real.norm_eq_abs,sq_abs] at h0
  rw [identify_bands hv hi] at hr
  rw [identify_bands hw hw'] at hsum h0
  simp only [Real.norm_eq_abs,sq_abs] at hsum
  have bound := support_series hm' (a := fun j => ‖band j h‖^2) (b := fun j => ‖band j a‖^2)
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) hsum hr
    (support_norm hd hm (support_components hd hm ma fa ha ea eh))
    (eigen_one hm' t) (support_coeff_bound hm' ht hl hu hc)
  rw [h0] at bound
  exact bound

theorem support_averaging {d : ℕ} (hd : Module.finrank ℝ E = d) (hd' : 14 ≤ d)
    {t : ℝ} (ht : 0 < t) (hl : 1/3 ≤ t^2) (hu : t^2 ≤ 2/5)
    (hc : 4*t^4+(3*(↑(d-1):ℝ)-6)*t^2 ≤ (↑(d-1):ℝ)) (p : Directions E) :
    HasSupportAveraging (fiberLaw p hd (by omega)) (↑(d-1):ℝ) t := by
  apply support_averaging_of_correlation hd hd' ht hl hu p
  intro _
  have hr := plane_rank p hd (by omega)
  exact support_correlation (m := d-1) (by omega) (by omega) ht hl hu hc

end BorsukParity
