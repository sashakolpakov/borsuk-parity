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

omit [FiniteDimensional ℝ E] in
/-- Choose a witnessing patch chord once for each of the finitely
many possible contacts. Composition with the contact selector is
measurable, even at ties in the support maximization. -/
private theorem patch_witness (F : PolarField (patchContacts Y v r) q M) :
    ∃ x y z : TangentDirections F.p → E, Measurable x ∧ Measurable y ∧
      (∀ u, x u ∈ Y) ∧ (∀ u, y u ∈ Y) ∧ (∀ u, z u ∈ Y) ∧
      (∀ u, dist (x u) (y u) = 1) ∧ (∀ u, dist (x u - y u) v ≤ r) ∧
      ∀ u, x u - z u = F.g u := by
  let A := patchContacts Y v r
  have : Finite A := F.fin.to_subtype
  have hw (a : A) : ∃ x y z : Y, dist (x:E) (y:E) = 1 ∧ dist ((x:E) - y) v ≤ r ∧
      dist (x:E) (z:E) = 1 ∧ (x:E) - z = a.val := a.property
  choose X U Z hX hv _ hZ using hw
  let g (u : TangentDirections F.p) : A := ⟨F.g u,F.mem u⟩
  have mg : Measurable g := F.measurable.subtype_mk
  exact ⟨fun u => X (g u),fun u => U (g u),fun u => Z (g u),
    (measurable_of_finite (fun a : A => (X a:E))).comp mg,
    (measurable_of_finite (fun a : A => (U a:E))).comp mg,
    fun u => (X (g u)).property,fun u => (U (g u)).property,fun u => (Z (g u)).property,
    fun u => hX (g u),fun u => hv (g u),fun u => hZ (g u)⟩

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
  obtain ⟨x,y,z,mx,my,hx,hy',hz,hxy,hv,he⟩ := patch_witness F
  let a (u) := x u - y u
  have ma : Measurable a := mx.sub my
  have hdist {w w' : E} (hw : w ∈ Y) (hw' : w' ∈ Y) : dist w w' ≤ 1 :=
    (dist_le_diam_of_mem hy.isCompact.isBounded hw hw').trans_eq hdiam
  have hcon (u w) : ‖x u - x w‖^2 ≤ dist (a u) (a w)^2 := by
    rw [← dist_eq_norm]
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans
      (chord_contraction (hxy u) (hxy w) (hdist (hx u) (hy' w)) (hdist (hx w) (hy' u))).1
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
  have hnear (u w) : ‖z u - z w‖ ≤ 1 := by rw [← dist_eq_norm]; exact hdist (hz u) (hz w)
  have h := polar_contact_average (μ := π)
    (x := fun uv => x uv.1) (x' := fun uv => x uv.2)
    (z := fun uv => z uv.1) (z' := fun uv => z uv.2)
    (show 0 < Real.sqrt (2+2*t)*r by positivity)
    (fun uv => hunit _) (fun uv => hunit _) (fun uv => hnear _ _) ix
    (by simp_rw [he]; exact ig) henergy
  simpa only [he] using h

end BorsukParity
