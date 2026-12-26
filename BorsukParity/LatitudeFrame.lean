module

public import BorsukParity.LatitudeShift
public import BorsukParity.Retention
public import BorsukParity.Pole

@[expose] public section

/-! Geometry of a retained pair in §14. The residual direction L may
be arbitrary perpendicular to U when the residual has length zero. -/

open Set Metric MeasureTheory Filter
open scoped InnerProductSpace Topology

namespace BorsukParity
local notation "τ" => (0.773 : ℝ)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {p : E} {g : E → E} {A : Set E} {d : ℕ} {r ε μ R z c K C : ℝ}

noncomputable def tangentSupport (A : Set E) (p u : E) := sSup (slopeAt p u '' A)

noncomputable def rawSupport (A : Set E) (u : E) := sSup ((fun a => ⟪u,a⟫_ℝ) '' A)

/-- At the first direction U, decompose the centrally projected maximizing
contact in the frame U,L. The second direction is determined by α and B. -/
structure LatitudeFrame (p : E) (g : E → E) where
  U : E
  L : E
  B : E
  α : ℝ
  ℓ : ℝ
  normU : ‖U‖ = 1
  normL : ‖L‖ = 1
  normB : ‖B‖ = 1
  orthogonal : ⟪U,L⟫_ℝ = 0
  decompose : slopeAt p U (g U) • U + ℓ • L = (⟪p,g U⟫_ℝ)⁻¹ • g U - p

namespace LatitudeFrame

variable (f : LatitudeFrame p g)

noncomputable def V := latitudeMix (-τ) f.U (latitudeMix f.α f.L f.B)
noncomputable def w := ⟪p,g f.U⟫_ℝ
noncomputable def h := slopeAt p f.U (g f.U)
noncomputable def sample (A : Set E) (t : ℝ × ℝ) :=
  tangentSupport A p (latitudeSample f.U f.L f.B t)

noncomputable def error (A : Set E) (μ R : ℝ) (i : Fin 5) :=
  match i.val with
  | 0 => f.α
  | 1 => f.h - μ
  | 2 => slopeAt p f.V (g f.V) - μ
  | 3 => rawSupport A f.U - R
  | _ => rawSupport A f.V - R

theorem residual (hp : ‖p‖ = 1) (ha : ‖g f.U‖ = 1) (hw : 0 < f.w) :
    f.ℓ^2 = f.w⁻¹^2 - 1 - f.h^2 := by
  have H : f.h • f.U + f.ℓ • f.L = f.w⁻¹ • g f.U - p := f.decompose
  have ht := congrArg (fun v => ‖v‖^2) H
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, f.orthogonal,
    norm_sub_sq_real, real_inner_smul_left, real_inner_comm p, norm_smul, norm_smul,
    norm_smul, f.normU, f.normL, ha, hp, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs, mul_one, mul_one, mul_one, sq_abs, sq_abs, sq_abs] at ht
  have hw' : f.w⁻¹ * ⟪p,g f.U⟫_ℝ = 1 := inv_mul_cancel₀ hw.ne'
  linarith only [ht,hw']

private theorem density_expansion {h y : ℝ} (hH : latitudeH h y ∈ Icc (0:ℝ) 1)
    (hD : 1 ≤ latitudeD h y) (hr : 0 ≤ r) (hr' : r ≤ ε) (hε : ε ≤ 0.001) :
    0 ≤ latitudeH h y / Real.sqrt (latitudeD h y) + 88*ε ∧
    1+(latitudeH h y / Real.sqrt (latitudeD h y) + 88*ε + r)^2 ≤
      1+latitudeH h y ^ 2 / latitudeD h y + 400*ε := by
  let t := latitudeH h y / Real.sqrt (latitudeD h y)
  have hsd := Real.one_le_sqrt.mpr hD
  have ht : 0 ≤ t := div_nonneg hH.1 (Real.sqrt_nonneg _)
  have ht' : t ≤ 1 := (div_le_iff₀ (by linarith : 0 < Real.sqrt (latitudeD h y))).mpr (by
    linarith [hH.2])
  have he : t^2 = latitudeH h y ^ 2 / latitudeD h y := by
    unfold t; rw [div_pow, Real.sq_sqrt (by linarith)]
  change 0 ≤ t + 88*ε ∧ 1+(t+88*ε+r)^2 ≤ _
  refine ⟨by linarith,?_⟩
  rw [← he]
  have h1 : 0 ≤ 88*ε+r := by linarith
  have h2 : 88*ε+r ≤ 0.1 := by linarith
  linarith only [hr,hr',mul_le_mul_of_nonneg_right ht' h1, mul_le_mul_of_nonneg_right h2 h1]


private theorem raw_le (hf : A.Finite) {a : E} (ha : a ∈ A) (u : E) :
    ⟪u,a⟫_ℝ ≤ rawSupport A u :=
  le_csSup (hf.image _).bddAbove (mem_image_of_mem _ ha)

private theorem y_range (hε : 0 ≤ ε) (hε' : ε ≤ 0.00001) (hc : 1/2-ε ≤ c)
    (hz : Real.sqrt c ≤ z) (hw : z-ε ≤ f.w) (hw' : f.w ≤ 1)
    (hraw : ⟪f.U,g f.U⟫_ℝ ≤ 1/2+2*ε) (hh : 0.635-ε ≤ f.h) :
    f.w⁻¹ ∈ Icc (1:ℝ) 2 ∧ 1.27-10*ε ≤ f.w⁻¹ ∧ f.w⁻¹ ≤ 1.415 := by
  have hz' : 0.70705 ≤ Real.sqrt c := (Real.le_sqrt (by norm_num) (by linarith)).mpr (by linarith)
  have hp : 0 < f.w := by linarith
  have hlo : 1 ≤ f.w⁻¹ := (one_le_inv₀ hp).mpr hw'
  have hhi : f.w⁻¹ ≤ 1.415 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  have hu : f.w⁻¹ ≤ 2 := by linarith
  have he : f.h = ⟪f.U,g f.U⟫_ℝ * f.w⁻¹ := div_eq_mul_inv _ _
  refine ⟨⟨hlo,hu⟩,?_,hhi⟩
  linarith only [he,hh,mul_le_mul_of_nonneg_right hraw (inv_nonneg.mpr hp.le),
    mul_le_mul_of_nonneg_left hu hε]

variable [MeasurableSpace E] {ρ : Measure E}

/-- Every retained pair gives a valid target. The only assumptions on
the extra coordinates are their interval laws and integrability. -/
theorem target_of_retained
    (hpole : IsBalancedPole A c ρ p z g)
    (hf : A.Finite) (hunit : ∀ a ∈ A, ‖a‖ = 1)
    (hpair : ∀ a ∈ A, ∀ b ∈ A, c ≤ ⟪a,b⟫_ℝ)
    (hc : 1/2-ε ≤ c) (hε : 0 ≤ ε) (hε' : ε ≤ 0.00001)
    (hμ : μ ∈ Icc (0.635:ℝ) 0.643595) (hR : R ≤ 1/2+ε)
    (hw : z-ε ≤ f.w)
    (herr : ∀ i, (if i.val < 3 then |f.error A μ R i| else f.error A μ R i) ≤ ε)
    (hr : 1/(d:ℝ) ≤ r) (hr' : r ≤ ε) (hC : 1/2 ≤ C) (hK : 1/2 ≤ K)
    {X Y : Measure ℝ} [IsProbabilityMeasure X] [IsProbabilityMeasure Y]
    (hx : ∀ x : ℝ, |x| ≤ 0.9 → X.real (Icc (x-r) (x+r)) = r)
    (hv : ∀ v : ℝ, |v| ≤ 0.5 → Y.real (Icc (v-r) (v+r)) =
      ∫ t in Icc (v-r) (v+r), C * (1-t^2)^(((d:ℝ)-5)/2))
    (hi : Integrable (fun t => balancedCap d K (f.sample A t)) (X.prod Y)) :
    LatitudeTarget d (400*ε) (∫ t, balancedCap d K (f.sample A t) ∂X.prod Y) := by
  have ha := hpole.mem f.U
  have hα : |f.α| ≤ ε := herr 0
  have hh : |f.h - μ| ≤ ε := herr 1
  have hV : |slopeAt p f.V (g f.V) - μ| ≤ ε := herr 2
  have hUraw : rawSupport A f.U - R ≤ ε := herr 3
  have hVraw : rawSupport A f.V - R ≤ ε := herr 4
  have hw' : f.w ≤ 1 := (real_inner_le_norm p (g f.U)).trans_eq
    (by rw [hpole.unit,hunit _ ha,one_mul])
  have hp : 0 < f.w := lt_of_lt_of_le (by linarith : 0 < c) (hpole.height _ ha)
  obtain ⟨hlo,hhi⟩ := abs_le.mp hh
  have hh' : f.h ∈ Icc (0.6:ℝ) 0.7 := by constructor <;> linarith [hμ.1,hμ.2]
  obtain ⟨hy,hy₀,hy₁⟩ := f.y_range hε hε' hc hpole.lower hw hw'
    (by linarith only [raw_le hf ha f.U,hUraw,hR]) (by linarith [hμ.1])
  have hr₀ := (show 0 ≤ r from le_trans (by positivity) hr)
  have he := f.residual hpole.unit (hunit _ ha) hp
  obtain ⟨hD,hH,hG,hx₀,hv₀⟩ := shift_ranges hh' hy he
  let u := latitudeH f.h f.w⁻¹ / Real.sqrt (latitudeD f.h f.w⁻¹) + 88*ε
  obtain ⟨hu,hb⟩ := density_expansion hH hD hr₀ hr' (by linarith : ε ≤ 0.001)
  refine ⟨f.h, f.w⁻¹, latitudeG f.h f.w⁻¹+20*r, 1+(u+r)^2,
    ⟨by linarith [hμ.1],by linarith [hμ.2]⟩, ⟨by linarith, by linarith⟩,
    by linarith [hG.1], by linarith, hb, shiftX f.h f.w⁻¹, shiftY f.ℓ, u, r, C, K,
    X,Y,f.sample A,inferInstance,inferInstance,hr,hC,hK,
    shift_density hh' hy he hr₀ (by linarith), hu, le_rfl,hx _ hx₀,hv _ hv₀,hi,?_,le_rfl⟩
  intro t ht
  refine csSup_le ((show A.Nonempty from ⟨_,ha⟩).image _) ?_
  rintro _ ⟨a,ha',rfl⟩
  refine latitude_contact_bound f.normU f.normL f.normB (hunit _ ha')
    (by linarith only [hpole.height a ha',hc,hε']) (hc.trans (hpair _ ha _ ha'))
    hh' hy he f.decompose hα rfl ?_ ?_ hr' (by linarith) ht
  · exact (hpole.maximal f.V a ha').trans (show slopeAt p f.V (g f.V) ≤ f.h + 2*ε by
      linarith only [hlo, (abs_le.mp hV).2])
  · exact (raw_le hf ha' f.V).trans (by linarith only [hVraw,hR])

end LatitudeFrame
end BorsukParity
