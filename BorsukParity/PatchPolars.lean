module

public import BorsukParity.PolarIntegral
public import BorsukParity.TrialBounds

@[expose] public section

/-! The two polar events in §9. Orient each contact outwards from
the endpoint being selected. Thus our second contact set is −B. -/

open Metric Set Bornology MeasureTheory BorsukFormal
open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {r c P : ℝ} {z : E}

/-- All outgoing unit chords from the first endpoints of the patch. -/
def patchContacts (X : Set E) (z : E) (r : ℝ) : Set E :=
  {v | ∃ x y a : X, dist (x : E) (y : E) = 1 ∧ dist ((x : E) - y) z ≤ r ∧
    dist (x : E) (a : E) = 1 ∧ (x : E) - a = v}

omit [InnerProductSpace ℝ E] in
theorem compact_patchContacts (hX : IsCompact X) (z : E) (r : ℝ) :
    IsCompact (patchContacts X z r) := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let K := {p : X × X × X | dist (p.1 : E) p.2.1 = 1 ∧
    dist ((p.1 : E) - p.2.1) z ≤ r ∧ dist (p.1 : E) p.2.2 = 1}
  have hx : Continuous (fun p : X × X × X => (p.1 : E)) := by fun_prop
  have hy : Continuous (fun p : X × X × X => (p.2.1 : E)) := by fun_prop
  have ha : Continuous (fun p : X × X × X => (p.2.2 : E)) := by fun_prop
  have hk : IsClosed K :=
    (isClosed_eq (hx.dist hy) continuous_const).inter
      ((isClosed_le ((hx.sub hy).dist continuous_const) continuous_const).inter
        (isClosed_eq (hx.dist ha) continuous_const))
  have he : patchContacts X z r = (fun p : X × X × X => (p.1 : E) - p.2.2) '' K := by
    ext v
    constructor
    · rintro ⟨x, y, a, h, h', h'', rfl⟩
      exact ⟨(x,y,a), ⟨h,h',h''⟩, rfl⟩
    · rintro ⟨⟨x,y,a⟩, ⟨h,h',h''⟩, rfl⟩
      exact ⟨x, y, a, h, h', h'', rfl⟩
  rw [he]
  exact hk.isCompact.image (by fun_prop)

omit [InnerProductSpace ℝ E] in
theorem patchContacts_unit : ∀ a ∈ patchContacts X z r, ‖a‖ = 1 := by
  rintro _ ⟨x, _, a, _, _, ha, rfl⟩
  exact (dist_eq_norm _ _).symm.trans ha

omit [InnerProductSpace ℝ E] in
theorem common_patch_chord (h : (patchContacts X z r).Nonempty) :
    ∃ u ∈ patchContacts X z r, -u ∈ patchContacts X (-z) r := by
  obtain ⟨_, x, y, _, hxy, hz, _, _⟩ := h
  refine ⟨(x : E) - y, ⟨x, y, y, hxy, hz, hxy, rfl⟩, y, x, x, ?_, ?_, ?_, ?_⟩
  · exact (dist_comm _ _).trans hxy
  · rw [← neg_sub, dist_neg_neg]
    exact hz
  · exact (dist_comm _ _).trans hxy
  · exact (neg_sub _ _).symm

theorem patchContacts_dist (hX : IsCompact X) (hd : diam X = 1) :
    ∀ a ∈ patchContacts X z r, ∀ b ∈ patchContacts X z r, dist a b ≤ 1+2*r := by
  have h (x y : X) := (dist_le_diam_of_mem hX.isBounded x.property y.property).trans_eq hd
  rintro _ ⟨x,y,a,hxy,hz,_,rfl⟩ _ ⟨u,v,b,huv,hz',_,rfl⟩
  have hsq := (chord_contraction hxy huv (h x v) (h u y)).1
  have hxu : dist (x : E) u ≤ dist ((x : E)-y) ((u : E)-v) :=
    (sq_le_sq₀ dist_nonneg dist_nonneg).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans hsq)
  have h' := hxu.trans ((dist_triangle_right _ _ z).trans (add_le_add hz hz'))
  rw [dist_eq_norm, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by
    rw [← dist_eq_norm, ← dist_eq_norm]
    linarith only [h', h a b])

theorem mem_polar_iff_selected (hd : diam X = 1) (w : Directions E) :
    w ∈ positivePolar (patchContacts X z r) ↔ ¬ missesSide X r w z := by
  constructor
  · rintro h ⟨x,y,a,hxy,hz,ha,hn⟩
    exact (h _ ⟨x,y,a,hxy,hz,ha.trans hd,rfl⟩).not_ge hn
  · rintro h _ ⟨x,y,a,hxy,hz,ha,rfl⟩
    exact lt_of_not_ge fun hn => h ⟨x,y,a,hxy,hz,ha.trans hd.symm,hn⟩

variable [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (Directions E)} [IsProbabilityMeasure μ]

/-- For a nonempty patch the success events are disjoint, even though a
direction could be tested on more than one endpoint on each side. -/
theorem badPatch_probability (μ : Measure (Directions E)) [IsProbabilityMeasure μ]
    (hX : IsCompact X) (hd : diam X = 1) (e : Directions E)
    (hne : (patchContacts X (c • (e : E)) r).Nonempty) :
    μ.real {w | badPatch X c r w e} = 1 -
      (μ.real (positivePolar (patchContacts X (c • (e : E)) r)) +
       μ.real (positivePolar (patchContacts X (-(c • (e : E))) r))) := by
  let A := positivePolar (patchContacts X (c • (e : E)) r)
  let B := positivePolar (patchContacts X (-(c • (e : E))) r)
  have hA : MeasurableSet A := (isOpen_positivePolar (compact_patchContacts hX _ _)).measurableSet
  have hB : MeasurableSet B := (isOpen_positivePolar (compact_patchContacts hX _ _)).measurableSet
  have hdis : Disjoint A B := by
    obtain ⟨u, hu, hu'⟩ := common_patch_chord hne
    apply Set.disjoint_left.mpr
    intro w hw hw'
    have h := hw' (-u) hu'
    rw [inner_neg_right] at h
    exact (neg_pos.mp h).not_ge (hw u hu).le
  have he : {w | badPatch X c r w e} = (A ∪ B)ᶜ := by
    ext w
    simp only [A, B, mem_ofPred_eq, badPatch, mem_compl_iff, mem_union, mem_polar_iff_selected hd,
      not_or, not_not]
  rw [he, measureReal_compl (hA.union hB), probReal_univ, measureReal_union hdis hB]

/-- A uniform estimate for one polar suffices for a two-sided trial. -/
theorem patch_probability_of_single (hp : P ≤ 1)
    (h : ∀ z : E, (patchContacts X z r).Nonempty →
      P/2 ≤ μ.real (positivePolar (patchContacts X z r)))
    (hX : IsCompact X) (hd : diam X = 1) (e : Directions E) :
    μ.real {w | badPatch X c r w e} ≤ 1 - P := by
  by_cases hne : (patchContacts X (c • (e : E)) r).Nonempty
  · rw [badPatch_probability μ hX hd e hne]
    obtain ⟨u, _, hu'⟩ := common_patch_chord hne
    linarith only [h _ hne, h _ ⟨-u,hu'⟩]
  · have he : {w | badPatch X c r w e} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨⟨x,y,a,hxy,hz,ha,_⟩,_⟩
      exact hne ⟨_, x,y,a,hxy,hz,ha.trans hd,rfl⟩
    rw [he, measureReal_empty]
    exact sub_nonneg.mpr hp

/-- Specialization to the single-polar method. A cotangent law around
each axis reduces the cap input to one real integral. -/
theorem TrialData.table_partition_of_polar
    [FiniteDimensional ℝ E] [SecondCountableTopology E] {K : ℝ}
    (a : TrialData.Row) (ha : a ∈ TrialData.rows) (hd : Module.finrank ℝ E = a.d)
    (hK : 0 ≤ K) (hc : 0 < c) (h : c^2 + a.radiusReal^2 = 1)
    (hlaw : ∀ p : Directions E, ∃ ν : Measure (TangentDirections p),
      IsProbabilityMeasure ν ∧ HasCotangentLaw μ p ν a.d K)
    (hp : ∀ Y : Set E, IsCompact Y → diam Y = 1 → ∀ z : E,
      (patchContacts Y z a.radiusReal).Nonempty →
      a.successReal/2 ≤ μ.real (positivePolar (patchContacts Y z a.radiusReal)))
    (hcap : a.capReal ≤ balancedCap a.d K (c/a.radiusReal))
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X a.pieces := by
  have hv := TrialData.all_valid a ha
  have hr : 0 < a.radiusReal := by
    have := hv.2.1
    unfold TrialData.Row.radiusReal
    positivity
  have h₁ : a.successReal ≤ 1 := by
    rw [TrialData.Row.successReal, div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast hv.2.2.2.1
  have hd' : (1:ℝ) < a.d := by
    have : ∀ b ∈ TrialData.rows, 1 < b.d := by decide +kernel
    exact_mod_cast this a ha
  refine TrialData.table_partition (μ := μ) (ν := μ) (c := c) a ha hd
    (fun _ hX hdiam => patch_probability_of_single h₁ (hp _ hX hdiam) hX hdiam) ?_ hb hpos
  intro u hu
  obtain ⟨ν, hν, hν'⟩ := hlaw ⟨u, hu⟩
  exact hcap.trans_eq (capPair_integral hd' hK hν' hc hr h).symm

end BorsukParity
