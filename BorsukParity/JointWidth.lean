module

public import BorsukParity.PolarField
public import BorsukParity.WidthAverage

@[expose] public section

/-! The joint width argument of §9. Each pole sees only the first
endpoints of its own patch. Comparing their mean widths on the two
tangent spheres with widths in the ambient sphere lets us add the two
bounds before using contraction of the chords. -/

open MeasureTheory Set Metric Filter
open scoped InnerProductSpace

namespace BorsukParity

open SphereLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {Y : Set E} {v : E} {r q M H : ℝ}

/-- First endpoints of unit chords in the closed ball about v. -/
def patchEnds (Y : Set E) (v : E) (r : ℝ) : Set E :=
  {x | x ∈ Y ∧ ∃ y ∈ Y, dist x y = 1 ∧ dist (x-y) v ≤ r}

omit [InnerProductSpace ℝ E] in
theorem patchEnds_finite (hy : Y.Finite) (v : E) (r : ℝ) : (patchEnds Y v r).Finite :=
  hy.subset fun _ hx => hx.1

omit [InnerProductSpace ℝ E] in
theorem patchEnds_nonempty (hn : (patchContacts Y v r).Nonempty) :
    (patchEnds Y v r).Nonempty := by
  obtain ⟨_,x,y,_,hxy,hv,_,_⟩ := hn
  exact ⟨x,x.property,y,y.property,hxy,hv⟩

private theorem patch_cross (hy : Y.Finite) (hdiam : diam Y = 1)
    {x y : E} (hx : x ∈ patchEnds Y v r) (hy' : y ∈ patchEnds Y (-v) r) :
    dist (x-y) v ≤ Real.sqrt 2 * r := by
  obtain ⟨hx,a,ha,hxa,hv⟩ := hx
  obtain ⟨hy',b,hb,hyb,hv'⟩ := hy'
  have h (u : E) (hu : u ∈ Y) (z : E) (hz : z ∈ Y) : dist u z ≤ 1 :=
    (dist_le_diam_of_mem hy.isCompact.isBounded hu hz).trans_eq hdiam
  refine chord_cross_bound hxa ((dist_comm b y).trans hyb) (h x hx y hy') (h b hb a ha) hv ?_
  rw [← dist_neg_neg,neg_sub]
  exact hv'

/-- The sum of the two endpoint widths is bounded in every common
unit direction, independently of the two poles. -/
theorem patchEnds_joint_width (hy : Y.Finite) (hdiam : diam Y = 1)
    (hn : (patchEnds Y v r).Nonempty) (hn' : (patchEnds Y (-v) r).Nonempty)
    {w : E} (hw : ‖w‖ = 1) :
    width (patchEnds Y v r) w + width (patchEnds Y (-v) r) w ≤ 2 * Real.sqrt 2 * r := by
  rw [← le_sub_iff_add_le]
  apply width_le hn
  intro x hx y hy'
  rw [le_sub_comm]
  apply width_le hn'
  intro a ha b hb
  have h₁ := real_inner_le_norm w (x-b-v)
  have h₂ := neg_le_of_abs_le (abs_real_inner_le_norm w (y-a-v))
  rw [hw,one_mul,← dist_eq_norm] at h₁ h₂
  simp only [inner_sub_right] at h₁ h₂ ⊢
  linarith only [h₁,h₂,patch_cross hy hdiam hx hb,patch_cross hy hdiam hy' ha]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {d : ℕ}

omit [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem raw_opposite_bound (hy : Y.Finite) (hdiam : diam Y = 1)
    (F : PolarField (patchContacts Y v r) q M) (u : TangentDirections F.p) :
    F.raw u + F.raw (F.opposite u) ≤ width (patchEnds Y v r) (u:E) + 1 := by
  obtain ⟨x,y,a,hxy,hv,_,he⟩ := F.mem u
  obtain ⟨x',y',a',hxy',hv',_,he'⟩ := F.mem (F.opposite u)
  have hx : (x:E) ∈ patchEnds Y v r := ⟨x.property,y,y.property,hxy,hv⟩
  have hx' : (x':E) ∈ patchEnds Y v r := ⟨x'.property,y',y'.property,hxy',hv'⟩
  have hwidth := le_width (patchEnds_finite hy v r) (u:E) hx hx'
  have hdist := (dist_le_diam_of_mem hy.isCompact.isBounded a'.property a.property).trans_eq hdiam
  have h := real_inner_le_norm (u:E) ((a':E)-(a:E))
  rw [u.property.1,one_mul,← dist_eq_norm] at h
  change ⟪(u:E),F.g u⟫_ℝ + ⟪-(u:E),F.g (F.opposite u)⟫_ℝ ≤ _
  rw [← he,← he',inner_neg_left]
  simp only [inner_sub_right] at hwidth h ⊢
  linarith only [hwidth,h,hdist]

variable (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d)

/-- At one pole the raw contact mean is at most half the sum of
the mean endpoint width and the ambient diameter. -/
theorem PolarField.raw_mean_width (hy : Y.Finite) (hdiam : diam Y = 1)
    (F : PolarField (patchContacts Y v r) q M) :
    2 * (∫ u, F.raw u ∂F.law hd hd') ≤
      (∫ u, BorsukParity.width (patchEnds Y v r) (u:E) ∂F.law hd hd') + 1 := by
  have hm : Measurable F.raw := measurable_subtype_coe.inner F.measurable
  have hi : Integrable F.raw (F.law hd hd') := by
    refine Integrable.of_bound hm.aestronglyMeasurable 1 (Eventually.of_forall fun u => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) (u:E) (F.g u)).trans_eq
      (by rw [u.property.1,F.unit _ (F.mem u),one_mul])
  have ho := F.opposite_law hd hd'
  have hi' : Integrable (fun u => F.raw (F.opposite u)) (F.law hd hd') :=
    ho.integrable_comp_of_integrable hi
  have he : (∫ u, F.raw (F.opposite u) ∂F.law hd hd') = ∫ u, F.raw u ∂F.law hd hd' := by
    rw [← integral_map ho.measurable.aemeasurable hm.aestronglyMeasurable,ho.map_eq]
  have iw : Integrable (fun u : TangentDirections F.p =>
      BorsukParity.width (patchEnds Y v r) (u:E)) (F.law hd hd') :=
    integrable_width (patchEnds_finite hy v r) (patchEnds_nonempty F.nonempty)
      measurable_subtype_coe (fun u => u.property.1)
  have h := integral_mono (hi.fun_add hi') (iw.fun_add (integrable_const 1))
    (fun u => raw_opposite_bound hy hdiam F u)
  rw [integral_add hi hi', integral_add iw (integrable_const _), he, ← two_mul,
    integral_const, probReal_univ, one_smul] at h
  exact h

private theorem width_arithmetic {a b x y u w X Y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 2*x ≤ u+1) (hy : 2*y ≤ w+1)
    (hu : b/a*u ≤ X) (hw : b/a*w ≤ Y) (h : X+Y ≤ 2*Real.sqrt 2*r)
    (hH : 1/2 + a/b*r/Real.sqrt 2 ≤ H) :
    x + y ≤ 2*H := by
  have hp : 0 < Real.sqrt 2 := by positivity
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have he : a/b*r/Real.sqrt 2 = a/b*r*Real.sqrt 2/2 := by
    apply (div_eq_iff hp.ne').mpr
    linarith only [congrArg (fun k => (a/b*r)*k) hs]
  rw [he] at hH
  have ht : u+w ≤ a/b * (2*Real.sqrt 2*r) := by
    calc
      u+w = a/b * (b/a*u + b/a*w) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left ((add_le_add hu hw).trans h) (by positivity)
  linarith only [hx,hy,hH,ht]

/-- The sum of the raw means is controlled by endpoint widths on
the ambient sphere. The poles of the two fields may be different. -/
theorem PolarField.paired_raw_width (hy : Y.Finite) (hdiam : diam Y = 1)
    (F : PolarField (patchContacts Y v r) q M) (G : PolarField (patchContacts Y (-v) r) q M)
    (hH : 1/2 + mass d/mass ((d:ℝ)+1)*r/Real.sqrt 2 ≤ H) :
    (∫ u, F.raw u ∂F.law hd hd') + (∫ u, G.raw u ∂G.law hd hd') ≤ 2*H := by
  have hdim : 2 ≤ (d:ℝ) := by exact_mod_cast hd'
  have hf := patchEnds_finite hy v r
  have hf' := patchEnds_finite hy (-v) r
  have hn := patchEnds_nonempty F.nonempty
  have hn' := patchEnds_nonempty G.nonempty
  have iw : Integrable (fun w : Directions E =>
      BorsukParity.width (patchEnds Y v r) (w:E)) uniform :=
    integrable_width hf hn measurable_subtype_coe (fun u => u.property)
  have iw' : Integrable (fun w : Directions E =>
      BorsukParity.width (patchEnds Y (-v) r) (w:E)) uniform :=
    integrable_width hf' hn' measurable_subtype_coe (fun u => u.property)
  have hw := integral_mono (iw.fun_add iw') (integrable_const (2*Real.sqrt 2*r))
    (fun u => patchEnds_joint_width hy hdiam hn hn' u.property)
  rw [integral_add iw iw',integral_const,probReal_univ,one_smul] at hw
  exact width_arithmetic (mass_bounds hdim).1 (mass_bounds (by linarith : 2 ≤ (d:ℝ)+1)).1
    (F.raw_mean_width hd hd' hy hdiam) (G.raw_mean_width hd hd' hy hdiam)
    (width_average hf hn F.p hd hd') (width_average hf' hn' G.p hd hd') hw hH

variable {m c t α R β step : ℝ} {n : ℕ} {z : ℕ → ℝ}

/-- The remaining geometric input for each finite patch is its support
variance. The joint width inequality is uniform over both choices of field. -/
theorem PolarField.pairedPatchBound_of_variation {s P : ℝ}
    (hr : 0 < r) (hr' : (1+2*r)^2 < 2)
    (haux : 0 < s) (haux' : ((d:ℝ)-1)/d ≤ 2*s^2) (hq : 0 < q)
    (hq' : q^2 + (r+s)^2 ≤ 1) (hM : 1+2*r ≤ 2*M)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 ≤ t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hH : 1/2 + mass d/mass ((d:ℝ)+1)*r/Real.sqrt 2 ≤ H)
    (hn : 0 < n) (hs : 0 < step) (hspan : (n:ℝ)*step = 2*M)
    (hz : PolarMesh (meshCap d q M (mass d)) m c t H α R z n step)
    (hp : P ≤ PolarField.area d q (2*M) + 2*(α*(β+t*H^2) + (meshScan z n n).2/2) / mass d)
    (hv : ∀ Y : Set E, Y.Finite → diam Y = 1 → ∀ v : E, ‖v‖^2+r^2 = 1 →
      ∀ F : PolarField (patchContacts Y v r) q M, F.Variation hd hd' m c t β) :
    PairedPatchBound (uniform (E := E)) r P := by
  apply PolarField.pairedPatchBound_of_mesh hd hd' hr hr' haux haux' hq hq' hM hm hc ht hα hR hn hs hspan hz hp
  intro Y hy hdiam v hvr F G
  exact ⟨hv Y hy hdiam v hvr F, hv Y hy hdiam (-v) (by rw [norm_neg]; exact hvr) G,
    F.paired_raw_width hd hd' hy hdiam G hH⟩

end BorsukParity
