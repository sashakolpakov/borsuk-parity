module

public import BorsukParity.Nets
public import BorsukParity.SampledCover
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Probability.UniformOn
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

/-! The last step of §14, conditional on a lower bound for the measure
of the positive polar of a single compact contact set. -/

open Set Metric MeasureTheory ProbabilityTheory BorsukFormal Bornology Filter
open scoped InnerProductSpace Topology

namespace BorsukParity

variable {p : ℝ} {d m n : ℕ}

/-- The union bound in first moment form. If the expected number of missed
events is less than one, some sample meets every event. -/
theorem sample_meets_all {U : Type*} [MeasurableSpace U] {μ : Measure U}
    [IsProbabilityMeasure μ] [Nonempty (Fin m)]
    (A : Fin m → Set U) (hA : ∀ j, MeasurableSet (A j))
    (hp : 0 ≤ p) (hp' : p ≤ 1) (hgood : ∀ j, p ≤ μ.real (A j))
    (hsmall : (m : ℝ) * (1-p)^n < 1) :
    ∃ w : Fin n → U, ∀ j, ∃ i, w i ∈ A j := by
  let ν := uniformOn (univ : Set (Fin m))
  let bad (u : U) (j : Fin m) := u ∉ A j
  have hbad : MeasurableSet {x : U × Fin m | bad x.1 x.2} := by
    have he : {x : U × Fin m | bad x.1 x.2} = ⋃ j, (A j)ᶜ ×ˢ {j} := by
      ext x
      simp [bad]
    rw [he]
    exact MeasurableSet.iUnion fun j => (hA j).compl.prod (measurableSet_singleton _)
  have hb (j : Fin m) : μ.real {u | bad u j} ≤ 1 - p := by
    change μ.real (A j)ᶜ ≤ _
    rw [measureReal_compl (hA j), probReal_univ]
    exact sub_le_sub_left (hgood j) _
  obtain ⟨w, hw⟩ := exists_sample_bound (ν := ν) bad hbad hp hp' hb n
  refine ⟨w, fun j => ?_⟩
  by_contra! hmiss
  have hsingle : ν.real {j} = 1 / (m : ℝ) := by
    simp [ν, measureReal_def, uniformOn_univ]
  have hsub : {j} ⊆ {k | ∀ i, bad (w i) k} := singleton_subset_iff.mpr hmiss
  have h := (measureReal_mono (μ := ν) hsub).trans hw
  rw [hsingle, div_le_iff₀ (Nat.cast_pos.mpr (Fin.pos j)), mul_comm] at h
  exact hsmall.not_ge h

/-- The number of independent directions in the proof of the rate theorem. -/
noncomputable def latitudeCount (d : ℕ) (p : ℝ) : ℕ :=
  ⌈(1 + (d : ℝ) * Real.log (1 + 2*d)) / p⌉₊

theorem latitude_count_suffices (d : ℕ) (hp : 0 < p) (hp' : p ≤ 1) :
    (1 + 2*(d : ℝ))^d * (1-p)^latitudeCount d p < 1 := by
  have hn : 1 + (d : ℝ) * Real.log (1 + 2*d) ≤ (latitudeCount d p : ℝ) * p :=
    (div_le_iff₀ hp).mp (Nat.le_ceil _)
  have hpos : (0 : ℝ) < 1 + 2*d := by positivity
  have he : 1 - p ≤ Real.exp (-p) := by linarith only [Real.add_one_le_exp (-p)]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (sub_nonneg.mpr hp') he _) (pow_nonneg hpos.le _))
  rw [← Real.exp_nat_mul, ← Real.exp_log hpos, ← Real.exp_nat_mul, ← Real.exp_add,
    Real.exp_lt_one_iff]
  linarith only [hn]

section Patch

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}

/-- Directions having strictly positive inner product with every contact. -/
def positivePolar (A : Set E) : Set (Directions E) :=
  {w | ∀ a ∈ A, 0 < ⟪(w : E), a⟫_ℝ}

theorem isOpen_positivePolar {A : Set E} (hA : IsCompact A) : IsOpen (positivePolar A) := by
  let : CompactSpace A := isCompact_iff_compactSpace.mp hA
  let K := {p : Directions E × A | ⟪(p.1 : E), (p.2 : E)⟫_ℝ ≤ 0}
  have hc : IsClosed K :=
    isClosed_le ((continuous_subtype_val.comp continuous_fst).inner
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  have he : positivePolar A = (Prod.fst '' K)ᶜ := by
    ext w
    constructor
    · rintro h ⟨⟨_, a⟩, hn, rfl⟩
      exact (h a a.property).not_ge hn
    · intro h a ha
      exact lt_of_not_ge fun hn => h ⟨(w, ⟨a, ha⟩), hn, rfl⟩
  rw [he]
  exact (isClosedMap_fst_of_compactSpace K hc).isOpen_compl

/-- A measure on directions with a uniform single-patch polar lower bound. -/
def SinglePatchBound [MeasurableSpace E] (μ : Measure (Directions E)) (r p : ℝ) : Prop :=
  ∀ A : Set E, IsCompact A → A.Nonempty → (∀ a ∈ A, ‖a‖ = 1) →
    (∀ a ∈ A, ∀ b ∈ A, dist a b ≤ 1 + 2*r) → p ≤ μ.real (positivePolar A)

/-- All outgoing unit chords from points in one closed net ball. -/
def ballContacts (X : Set E) (z : E) (r : ℝ) : Set E :=
  (fun a : E × E => a.1 - a.2) ''
    (((X ∩ closedBall z r) ×ˢ X) ∩ {a | dist a.1 a.2 = 1})

omit [InnerProductSpace ℝ E] in
theorem compact_ballContacts (hX : IsCompact X) (z : E) (r : ℝ) :
    IsCompact (ballContacts X z r) :=
  (((hX.inter_right isClosed_closedBall).prod hX).inter_right
    (isClosed_eq (continuous_fst.dist continuous_snd) continuous_const)).image
      (continuous_fst.sub continuous_snd)

omit [InnerProductSpace ℝ E] in
theorem ballContacts_dist (hX : IsCompact X) (hd : diam X = 1) (z : E) (r : ℝ) :
    ∀ a ∈ ballContacts X z r, ∀ b ∈ ballContacts X z r, dist a b ≤ 1 + 2*r := by
  rintro _ ⟨⟨x,y⟩, ⟨⟨⟨_,hx⟩,hy⟩,_⟩, rfl⟩ _ ⟨⟨u,v⟩, ⟨⟨⟨_,hu⟩,hv⟩,_⟩, rfl⟩
  have hxu : dist x u ≤ r+r :=
    (dist_triangle_right x u z).trans (add_le_add (mem_closedBall.mp hx) (mem_closedBall.mp hu))
  have hyv := (dist_le_diam_of_mem hX.isBounded hy hv).trans_eq hd
  change dist (x - y) (u - v) ≤ _
  rw [dist_eq_norm, sub_sub_sub_comm]
  exact (norm_sub_le _ _).trans (by rw [← dist_eq_norm, ← dist_eq_norm]; linarith only [hxu, hyv])

/-- No leftover piece is needed when the selections cover every point. -/
theorem compactCover_of_full_selection (hX : IsCompact X) (hpos : 0 < diam X)
    {w : Fin n → Directions E} (h : ∀ x ∈ X, ∃ i, x ∈ selected X (w i)) :
    CompactCover X n (diam X) := by
  let U (i : Fin n) := selected X (w i)
  have hc : X ⊆ ⋃ i, U i := fun x hx => mem_iUnion.mpr (h x hx)
  obtain ⟨F, hXF, hF, hFU⟩ := exists_subset_iUnion_closed_subset hX.isClosed
    (fun i => isOpen_selected hX (w i)) (fun _ _ => Set.toFinite _) hc
  have hK (i) : IsCompact (F i ∩ X) := hX.inter_left (hF i)
  refine ⟨fun i => F i ∩ X, fun i => ⟨hK i, ?_⟩, ?_⟩
  · apply diam_lt_of_compact (hK i) hpos
    intro x hx y hy
    exact (dist_le_diam_of_mem hX.isBounded hx.2 hy.2).lt_of_ne
      (selected_no_pair (w := (w i : E)) ⟨hFU i hx.1, hx.2⟩ ⟨hFU i hy.1, hy.2⟩)
  · refine Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hXF hx)
    exact mem_iUnion.mpr ⟨i, hi, hx⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (Directions E)} [IsProbabilityMeasure μ]

/-- Directions selecting every point of the normalized compact set, with the
exact ceiling in §14. Each sample meeting one polar selects the whole patch. -/
theorem selection_of_single_patch (hdim : Module.finrank ℝ E = d) (hd : 0 < d)
    (hp : 0 < p) (hp' : p ≤ 1) (hpolar : SinglePatchBound μ (1/d) p)
    (hX : IsCompact X) (hdiam : diam X = 1) :
    ∃ w : Fin (latitudeCount d p) → Directions E, ∀ x ∈ X, ∃ i, x ∈ selected X (w i) := by
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  obtain ⟨m, hm, z, _, hnet⟩ := unit_diameter_net hX hdiam (one_div_pos.mpr hd')
  rw [hdim, div_div_eq_mul_div, div_one] at hm
  obtain ⟨a, ha⟩ : X.Nonempty := by
    by_contra! h
    simp [h] at hdiam
  let : Nonempty (Fin m) := ⟨(hnet a ha).choose⟩
  let A (j : Fin m) := ballContacts X (z j) (1/d)
  have hA (j : Fin m) : IsCompact (A j) := compact_ballContacts hX _ _
  have hsuccess (j : Fin m) : p ≤ μ.real (positivePolar (A j)) := by
    rcases (A j).eq_empty_or_nonempty with he | hne
    · simpa [he, positivePolar] using hp'
    refine hpolar _ (hA j) hne ?_ (ballContacts_dist hX hdiam _ _)
    rintro _ ⟨⟨x,y⟩, ⟨_, hxy⟩, rfl⟩
    exact (dist_eq_norm x y).symm.trans hxy
  have hsmall := (mul_le_mul_of_nonneg_right hm
    (pow_nonneg (sub_nonneg.mpr hp') _)).trans_lt (latitude_count_suffices d hp hp')
  obtain ⟨w, hw⟩ := sample_meets_all (fun j => positivePolar (A j))
    (fun j => (isOpen_positivePolar (hA j)).measurableSet) hp.le hp' hsuccess hsmall
  refine ⟨w, fun x hx => ?_⟩
  obtain ⟨j, hj⟩ := hnet x hx
  obtain ⟨i, hi⟩ := hw j
  refine ⟨i, fun y hy hxy => hi (x-y) ?_⟩
  exact ⟨(x,y), ⟨⟨⟨hx, mem_closedBall.mpr hj⟩, hy⟩, hxy.trans hdiam⟩, rfl⟩

/-- The single-patch probability estimate yields a strict partition of any
bounded set of positive diameter in the same dimension. -/
theorem partition_of_single_patch (hdim : Module.finrank ℝ E = d) (hd : 0 < d)
    (hp : 0 < p) (hp' : p ≤ 1) (hpolar : SinglePatchBound μ (1/d) p)
    (hb : IsBounded X) (hpos : 0 < diam X) :
    StrictPartition X (latitudeCount d p) := by
  refine partition_of_normalized ?_ hb hpos
  intro K hK hdiam
  obtain ⟨w, hw⟩ := selection_of_single_patch hdim hd hp hp' hpolar hK hdiam
  rw [← hdiam]
  exact compactCover_of_full_selection hK (hdiam.symm ▸ zero_lt_one) hw

end Patch

/-- Repeating a strict partition s times provides distinct labels even
when their underlying pieces coincide. -/
theorem repeat_partition {E : Type*} [MetricSpace E] {X : Set E}
    (h : StrictPartition X n) (s : ℕ) : StrictMultiCover X s (s*n) := by
  obtain ⟨C, _, hd, hu⟩ := h
  let e : Fin s × Fin n ≃ Fin (s*n) := finProdFinEquiv
  refine ⟨fun j => C (e.symm j).2, fun j => ⟨hu ▸ subset_iUnion C _, hd _⟩, ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hu.symm ▸ hx : x ∈ ⋃ i, C i)
  refine ⟨⟨fun a => e (a, i), fun _ _ h => congrArg Prod.fst (e.injective h)⟩, fun a => ?_⟩
  change x ∈ C (e.symm (e (a, i))).2
  rw [e.symm_apply_apply]
  exact hi

section Rate

variable {c : ℕ → ℝ} {b : ℝ}

private theorem latitude_count_le {a t : ℝ} (hd : 1 ≤ d) (ht : 1 ≤ t) (ha : t ≤ a) :
    (latitudeCount d (t ^ d)⁻¹ : ℝ) ≤ 4 * ((d : ℝ) ^ 2 * a ^ d) := by
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hsq : 1 ≤ (d : ℝ)^2 := one_le_pow₀ hd'
  have hlog : 0 ≤ Real.log (1 + 2*d) := Real.log_nonneg (by simp)
  have hnum : 0 ≤ 1 + (d : ℝ) * Real.log (1 + 2*d) := by positivity
  have hnum' : 1 + (d : ℝ) * Real.log (1 + 2*d) ≤ 3 * (d : ℝ)^2 := by
    have h := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + 2*d)
    linarith only [hsq, mul_le_mul_of_nonneg_left h (Nat.cast_nonneg d)]
  have ht' : 0 ≤ t := zero_le_one.trans ht
  unfold latitudeCount
  rw [div_inv_eq_mul]
  apply (Nat.ceil_lt_add_one (mul_nonneg hnum (pow_nonneg ht' d))).le.trans
  have hmul := mul_le_mul hnum' (pow_le_pow_left₀ ht' ha d) (pow_nonneg ht' d)
    (by positivity)
  linarith only [hmul, one_le_mul_of_one_le_of_one_le hsq (one_le_pow₀ (ht.trans ha) (n := d))]

/-- Rounding and the logarithm of the net size cost no exponential factor. -/
theorem latitude_count_rate (hc : Tendsto c atTop (𝓝 1.18468)) (hb : 1.18468 < b) :
    ∀ᶠ d : ℕ in atTop, (latitudeCount d (c d ^ d)⁻¹ : ℝ) ≤ b ^ d := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have ha' : 0 < a := lt_trans (by norm_num) ha
  have hb' := ha'.trans hab
  have ho := isLittleO_pow_const_mul_const_pow_const_pow_of_norm_lt 2
    (show ‖a‖ < b from by rwa [Real.norm_eq_abs, abs_of_pos ha'])
  filter_upwards [eventually_ge_atTop 1, hc.eventually (gt_mem_nhds ha),
    hc.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 1.18468)),
    ho.def (by norm_num : (0 : ℝ) < 1/4)] with d hd hca ht h
  apply (latitude_count_le hd ht.le hca.le).trans
  simp only [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (d : ℝ)^2 * a^d),
    abs_of_pos (pow_pos hb' d)] at h
  linarith only [h]

/-- The probabilistic input still needed from the change of latitude.
For all large dimensions a single probability measure works for every
nonempty compact set of unit contacts with pair distances at most 1 + 2/d. -/
def LatitudeEstimate (c : ℕ → ℝ) : Prop :=
  ∀ᶠ d : ℕ in atTop, ∃ μ : Measure (Directions (EuclideanSpace ℝ (Fin d))),
    IsProbabilityMeasure μ ∧ SinglePatchBound μ (1/d) (c d ^ d)⁻¹

open Asymptotics in
/-- A subexponential loss in the probability is absorbed into the base.
In particular one can keep the probability of retaining a sampled pair
outside the exponential until this step. -/
theorem latitude_estimate_of_subexponential_loss {a L : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 1.18468)) (hL : ∀ᶠ d in atTop, 0 < L d)
    (hlog : (fun d => Real.log (L d)) =o[atTop] (fun d => (d : ℝ)))
    (h : ∀ᶠ d : ℕ in atTop, ∃ μ : Measure (Directions (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ ∧ SinglePatchBound μ (1/d) (L d * a d ^ d)⁻¹) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1.18468) ∧ LatitudeEstimate c := by
  let c (d : ℕ) := Real.exp (Real.log (L d) / d) * a d
  refine ⟨c, ?_, ?_⟩
  · simpa only [c, Real.exp_zero, one_mul] using hlog.tendsto_div_nhds_zero.rexp.mul ha
  · filter_upwards [eventually_gt_atTop 0, hL, h] with d hd hLd hpol
    have he : c d ^ d = L d * a d ^ d := by
      unfold c
      rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_pos.mpr hd).ne',
        Real.exp_log hLd]
    rw [he]
    exact hpol

open Asymptotics in
/-- A fixed polynomial denominator in the single-patch lower bound
preserves the base 1.18468. -/
theorem latitude_estimate_of_polynomial_loss {A : ℝ} (hA : 0 < A) (k : ℕ)
    (h : ∀ᶠ d : ℕ in atTop, ∃ μ : Measure (Directions (EuclideanSpace ℝ (Fin d))),
      IsProbabilityMeasure μ ∧ SinglePatchBound μ (1/d) (A * (d : ℝ)^k * 1.18468^d)⁻¹) :
    ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 1.18468) ∧ LatitudeEstimate c := by
  refine latitude_estimate_of_subexponential_loss (L := fun d => A * (d : ℝ)^k)
    tendsto_const_nhds ?_ ?_ h
  · filter_upwards [eventually_gt_atTop 0] with d hd
    exact mul_pos hA (pow_pos (Nat.cast_pos.mpr hd) k)
  · have ho := ((isLittleO_const_id_atTop (Real.log A)).add
      (Real.isLittleO_log_id_atTop.const_mul_left (k : ℝ))).comp_tendsto
        (tendsto_natCast_atTop_atTop (R := ℝ))
    refine ho.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop 0] with d hd
    rw [Real.log_mul hA.ne' (pow_pos (Nat.cast_pos.mpr hd) k).ne', Real.log_pow]
    rfl

/-- Conditional exponential bound, stated for every base above 1.18468.
The same number of directions selects every point of a normalized compact
set and bounds the partition size for arbitrary bounded sets. -/
theorem latitude_partition_rate (hc : Tendsto c atTop (𝓝 1.18468))
    (hpolar : LatitudeEstimate c) (hb : 1.18468 < b) :
    ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
      (∀ X : Set (EuclideanSpace ℝ (Fin d)), IsBounded X → 0 < diam X → StrictPartition X n) ∧
      (∀ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X → diam X = 1 →
        ∃ w : Fin n → Directions (EuclideanSpace ℝ (Fin d)),
          ∀ x ∈ X, ∃ i, x ∈ selected X (w i)) := by
  filter_upwards [eventually_ge_atTop 1, hpolar, latitude_count_rate hc hb,
    hc.eventually (lt_mem_nhds (by norm_num : (1 : ℝ) < 1.18468))] with d hd h hn hcd
  obtain ⟨μ, hμ, hpol⟩ := h
  have hp : 0 < (c d ^ d)⁻¹ := inv_pos.mpr (pow_pos (zero_lt_one.trans hcd) d)
  have hp' : (c d ^ d)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hcd.le)
  refine ⟨_, hn, fun _ hX hpos => ?_, fun _ hX hdiam => ?_⟩
  · exact partition_of_single_patch finrank_euclideanSpace_fin hd hp hp' hpol hX hpos
  · exact selection_of_single_patch finrank_euclideanSpace_fin hd hp hp' hpol hX hdiam

open Asymptotics in
/-- The same conditional rate for multiplicities satisfying log s(d) = o(d). -/
theorem latitude_multicover_rate (hc : Tendsto c atTop (𝓝 1.18468))
    (hpolar : LatitudeEstimate c) (hb : 1.18468 < b) {s : ℕ → ℕ}
    (hs : (fun d => Real.log (s d)) =o[atTop] (fun d => (d : ℝ))) :
    ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
      ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsBounded X → 0 < diam X →
        StrictMultiCover X (s d) n := by
  obtain ⟨a, ha, hab⟩ := exists_between hb
  have ha' : 0 < a := lt_trans (by norm_num) ha
  have hq : 1 < b/a := (one_lt_div ha').mpr hab
  filter_upwards [latitude_partition_rate hc hpolar ha, hs.def (Real.log_pos hq)] with d h hsd
  obtain ⟨n, hn, hpart, _⟩ := h
  have hpow : (s d : ℝ) ≤ (b/a)^d := by
    rcases (Nat.cast_nonneg (α := ℝ) (s d)).eq_or_lt with hz | hz
    · exact hz ▸ pow_nonneg (zero_le_one.trans hq.le) d
    rw [← Real.log_le_log_iff hz (pow_pos (zero_lt_one.trans hq) d), Real.log_pow, mul_comm]
    simp only [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) d)] at hsd
    exact (le_abs_self _).trans hsd
  refine ⟨s d * n, ?_, fun X hX hd => repeat_partition (hpart X hX hd) _⟩
  rw [Nat.cast_mul]
  apply (mul_le_mul hpow hn (Nat.cast_nonneg _) (pow_nonneg (zero_le_one.trans hq.le) _)).trans
  rw [← mul_pow, div_mul_cancel₀ _ ha'.ne']

end Rate

section Illumination

open scoped Pointwise
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : Set E}

/-- In each unit direction the width attains the diameter. The reverse
inequality follows from Cauchy-Schwarz for any two points of a bounded set. -/
def HasConstantWidth (X : Set E) : Prop :=
  ∀ u : E, ‖u‖ = 1 → ∃ a ∈ X, ∃ b ∈ X, ⟪u, a-b⟫_ℝ = diam X

/-- A compact convex set of constant width equals the intersection of
the balls of radius diam X centered at its points. -/
theorem constant_width_mem_iff (hX : IsCompact X) (hcv : Convex ℝ X)
    (hw : HasConstantWidth X) (hpos : 0 < diam X) (z : E) :
    z ∈ X ↔ ∀ y ∈ X, dist z y ≤ diam X := by
  refine ⟨fun hz _ hy => dist_le_diam_of_mem hX.isBounded hz hy, fun hz => ?_⟩
  by_contra hz'
  have hne : X.Nonempty := by
    by_contra! he
    simp [he] at hpos
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex hne hX.isComplete hcv z
  have hn : 0 < ‖z-v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (by rintro rfl; contradiction))
  let u := ‖z-v‖⁻¹ • (z-v)
  have hu : ‖u‖ = 1 := by
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn),
      inv_mul_cancel₀ hn.ne']
  obtain ⟨a, ha, b, hb, hab⟩ := hw u hu
  have hproj : ⟪u, a-v⟫_ℝ ≤ 0 := by
    unfold u
    rw [real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_pos.mpr hn).le
      ((norm_eq_iInf_iff_real_inner_le_zero hcv hv).mp hmin a ha)
  have hup : 0 < ⟪u, z-v⟫_ℝ := by
    unfold u
    rw [real_inner_smul_self_left]
    exact mul_pos (inv_pos.mpr hn) (mul_pos hn hn)
  have hlo := real_inner_le_norm u (z-b)
  rw [hu, one_mul, ← dist_eq_norm] at hlo
  have hle := hlo.trans (hz b hb)
  simp only [inner_sub_right] at hle hab hproj hup
  linarith only [hle, hab, hproj, hup]

/-- The direction opposite to a selecting direction illuminates the point.
Compactness supplies one step size that works for every ball constraint. -/
theorem illuminates_of_selected (hX : IsCompact X) (hcv : Convex ℝ X)
    (hw : HasConstantWidth X) (hpos : 0 < diam X) {w : Directions E} {x : E}
    (hx : x ∈ X) (hs : x ∈ selected X w) :
    ∃ t : ℝ, 0 < t ∧ x + t • (-(w : E)) ∈ interior X := by
  let S := {p : ℝ × E | dist (x - p.1 • (w : E)) p.2 < diam X ∨
    p.1 < 2 * ⟪x - p.2, (w : E)⟫_ℝ}
  have hopen : IsOpen S := by
    have hc : Continuous (fun p : ℝ × E => dist (x - p.1 • (w : E)) p.2) := by fun_prop
    have hi : Continuous (fun p : ℝ × E => 2 * ⟪x - p.2, (w : E)⟫_ℝ) := by fun_prop
    exact (isOpen_lt hc continuous_const).union (isOpen_lt continuous_fst hi)
  have hzero : ({0} : Set ℝ) ×ˢ X ⊆ S := by
    rintro ⟨t,y⟩ ⟨ht,hy⟩
    change t = 0 at ht
    subst t
    rcases (dist_le_diam_of_mem hX.isBounded hx hy).lt_or_eq with hlt | he
    · exact Or.inl (by simpa using hlt)
    · right
      change (0 : ℝ) < 2 * ⟪x-y, (w : E)⟫_ℝ
      rw [real_inner_comm]
      exact mul_pos zero_lt_two (hs y hy he)
  obtain ⟨U, V, hU, _, h0, hV, hUV⟩ :=
    generalized_tube_lemma isCompact_singleton hX hopen hzero
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU 0 (h0 rfl)
  let t := r / 2
  have ht : 0 < t := half_pos hr
  have htU : t ∈ U := hball (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    exact half_lt_self hr)
  let z := x - t • (w : E)
  have hstrict (y : E) (hy : y ∈ X) : dist z y < diam X := by
    rcases hUV (show (t,y) ∈ U ×ˢ V from ⟨htU, hV hy⟩) with h | h
    · exact h
    change t < 2 * ⟪x-y, (w : E)⟫_ℝ at h
    apply (sq_lt_sq₀ dist_nonneg hpos.le).mp
    unfold z
    rw [dist_eq_norm, sub_right_comm, norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos ht, w.property, ← dist_eq_norm]
    linarith only [pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem hX.isBounded hx hy) 2,
      mul_lt_mul_of_pos_left h ht]
  have hsub : {z} ×ˢ X ⊆ {p : E × E | dist p.1 p.2 < diam X} := by
    rintro ⟨a,y⟩ ⟨ha,hy⟩
    change a = z at ha
    subst a
    exact hstrict y hy
  obtain ⟨W, Y, hW, _, hz, hY, hWY⟩ := generalized_tube_lemma isCompact_singleton hX
    (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const) hsub
  have hWX : W ⊆ X := by
    intro a ha
    apply (constant_width_mem_iff hX hcv hw hpos a).mpr
    intro y hy
    exact (show dist a y < diam X from hWY (show (a,y) ∈ W ×ˢ Y from ⟨ha, hY hy⟩)).le
  refine ⟨t, ht, ?_⟩
  rw [smul_neg, ← sub_eq_add_neg]
  exact interior_maximal hWX hW (hz rfl)

/-- The directions work at the original scale as well as after normalization. -/
theorem illuminate_of_unit_selection (hX : IsCompact X) (hcv : Convex ℝ X)
    (hw : HasConstantWidth X) (hpos : 0 < diam X)
    (h : ∀ K : Set E, IsCompact K → diam K = 1 →
      ∃ w : Fin n → Directions E, ∀ x ∈ K, ∃ i, x ∈ selected K (w i)) :
    ∃ w : Fin n → Directions E, ∀ x ∈ frontier X, ∃ i, ∃ t : ℝ, 0 < t ∧
      x + t • (w i : E) ∈ interior X := by
  let a := (diam X)⁻¹
  have ha : 0 < a := inv_pos.mpr hpos
  let K := a • X
  have hk : diam K = 1 := by
    unfold K
    rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos ha, inv_mul_cancel₀ hpos.ne']
  obtain ⟨w, hw'⟩ := h K (hX.smul a) hk
  refine ⟨fun i => ⟨-(w i : E), (norm_neg _).trans (w i).property⟩, fun x hx => ?_⟩
  have hx' : x ∈ X := hX.isClosed.frontier_subset hx
  obtain ⟨i, hi⟩ := hw' (a • x) (smul_mem_smul_set hx')
  refine ⟨i, illuminates_of_selected hX hcv hw hpos (w := w i) hx' ?_⟩
  intro y hy he
  have hdist : dist (a • x) (a • y) = diam K := by
    rw [dist_smul₀, he]
    exact (diam_smul₀ _ _).symm
  have hlt := hi (a • y) (smul_mem_smul_set hy) hdist
  rw [← smul_sub, real_inner_smul_right] at hlt
  exact pos_of_mul_pos_right hlt ha.le

/-- The conditional rate for illumination of constant-width convex bodies.
The directions are unit vectors, and the positive step can depend on the point. -/
theorem latitude_illumination_rate {c : ℕ → ℝ} {b : ℝ} (hc : Tendsto c atTop (𝓝 1.18468))
    (hpolar : LatitudeEstimate c) (hb : 1.18468 < b) :
    ∀ᶠ d : ℕ in atTop, ∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
      ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X → Convex ℝ X →
        HasConstantWidth X → 0 < diam X →
        ∃ w : Fin n → Directions (EuclideanSpace ℝ (Fin d)), ∀ x ∈ frontier X,
          ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • (w i : EuclideanSpace ℝ (Fin d)) ∈ interior X := by
  filter_upwards [latitude_partition_rate hc hpolar hb] with d h
  obtain ⟨n, hn, _, hs⟩ := h
  exact ⟨n, hn, fun _ hX hcv hw hpos => illuminate_of_unit_selection hX hcv hw hpos hs⟩

end Illumination

end BorsukParity
