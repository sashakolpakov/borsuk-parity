module

public import BorsukParity.JointWidth

@[expose] public section

/-! The displacement estimate of §10 is used on the chord in the
patch. The contact chosen at the first endpoint can have a different
second endpoint. Chord contraction controls the first endpoint, and
the two other endpoints are at distance at most one. -/

open MeasureTheory Set Metric Filter
open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {Y : Set E} {v : E} {r q M : ℝ} {d : ℕ}

/-- The displacement estimate may be tested either on the witnessing
chord or directly on the first endpoint for a ball of contacts. -/
theorem PolarField.witness_energy {A : Set E} (F : PolarField A q M)
    (hw : ContactWitness A v r)
    {π : Measure (TangentDirections F.p × TangentDirections F.p)} [IsProbabilityMeasure π]
    {t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hfield : ∀ x : TangentDirections F.p → E, Measurable x → (∀ u, dist (x u) v ≤ r) →
      (∫ uv, dist (x uv.1) (x uv.2)^2 ∂π) ≤ 2*(1+t)*r^2) :
    1-(1+Real.sqrt (2+2*t)*r)^2/2 ≤ ∫ uv, ⟪F.g uv.1,F.g uv.2⟫_ℝ ∂π := by
  obtain ⟨X,Y,Z,hg,hy,hxy,hz⟩ := hw.2
  have : Finite A := F.fin.to_subtype
  let g (u : TangentDirections F.p) : A := ⟨F.g u,F.mem u⟩
  have mg : Measurable g := F.measurable.subtype_mk
  let x := X ∘ g
  let a := Y ∘ g
  let z := Z ∘ g
  have mx : Measurable x := (measurable_of_finite X).comp mg
  have ma : Measurable a := (measurable_of_finite Y).comp mg
  have hv (u) : dist (a u) v ≤ r := hy (g u)
  have he (u) : x u - z u = F.g u := hg (g u)
  have hcon (u w) : ‖x u - x w‖^2 ≤ dist (a u) (a w)^2 := by
    rw [← dist_eq_norm]
    exact pow_le_pow_left₀ dist_nonneg (hxy (g u) (g w)) _
  have ia : Integrable (fun uv => dist (a uv.1) (a uv.2)^2) π := by
    refine Integrable.of_bound (by fun_prop) ((2*r)^2) (Eventually.of_forall fun uv => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    apply pow_le_pow_left₀ dist_nonneg
    rw [two_mul]
    exact (dist_triangle_right _ _ v).trans (add_le_add (hv _) (hv _))
  have ix : Integrable (fun uv => ‖x uv.1 - x uv.2‖^2) π := by
    refine ia.mono' (by fun_prop) (Eventually.of_forall fun uv => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hcon _ _
  have ig : Integrable (fun uv => ⟪F.g uv.1,F.g uv.2⟫_ℝ) π := by
    have mg := F.measurable
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun uv => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans_eq (by
      rw [F.unit _ (F.mem _),F.unit _ (F.mem _),one_mul])
  have henergy : (∫ uv, ‖x uv.1 - x uv.2‖^2 ∂π) ≤ (Real.sqrt (2+2*t)*r)^2 := by
    rw [mul_pow,Real.sq_sqrt (by positivity),show 2+2*t = 2*(1+t) by ring]
    exact (integral_mono ix ia (fun uv => hcon _ _)).trans (hfield a ma hv)
  have hunit (u) : ‖x u - z u‖ = 1 := by rw [he,F.unit _ (F.mem _)]
  have hnear (u w) : ‖z u - z w‖ ≤ 1 := by rw [← dist_eq_norm]; exact hz (g u) (g w)
  have h := polar_contact_average (μ := π)
    (x := fun uv => x uv.1) (x' := fun uv => x uv.2)
    (z := fun uv => z uv.1) (z' := fun uv => z uv.2)
    (show 0 < Real.sqrt (2+2*t)*r by positivity)
    (fun uv => hunit _) (fun uv => hunit _) (fun uv => hnear _ _) ix
    (by simp_rw [he]; exact ig) henergy
  simpa only [he] using h

/-- The field displacement bound implies the lower contact correlation
at the two sampled tangent directions. -/
theorem PolarField.contact_energy (_hd : Module.finrank ℝ E = d) (_hd' : 2 ≤ d)
    (hy : Y.Finite) (hdiam : diam Y = 1)
    (F : PolarField (patchContacts Y v r) q M)
    {π : Measure (TangentDirections F.p × TangentDirections F.p)} [IsProbabilityMeasure π]
    {t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hfield : ∀ x : TangentDirections F.p → E, Measurable x → (∀ u, dist (x u) v ≤ r) →
      (∫ uv, dist (x uv.1) (x uv.2)^2 ∂π) ≤ 2*(1+t)*r^2) :
    1-(1+Real.sqrt (2+2*t)*r)^2/2 ≤ ∫ uv, ⟪F.g uv.1,F.g uv.2⟫_ℝ ∂π := by
  exact F.witness_energy (patch_witness hy.isCompact hdiam Subset.rfl) hr ht hfield

end BorsukParity
