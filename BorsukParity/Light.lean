module

public import BorsukParity.BallPatch

@[expose] public section

/-! Antipodal sampling and repair for illumination in §13. Sampling takes
place on directions, while the packing estimate uses a second law on
ambient centers. The former law need not be invariant under negation. -/

open Set Metric MeasureTheory
open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X A : Set E} {r p : ℝ} {d B : ℕ}

private def opposite (w : Directions E) : Directions E :=
  ⟨-(w : E), (norm_neg _).trans w.property⟩

private def lightMiss (X : Set E) (r : ℝ) (w : Directions E) (z : E) : Prop :=
  w ∉ positivePolar (ballContacts X z r) ∧
    opposite w ∉ positivePolar (ballContacts X z r)

private theorem closed_miss_polar {Y : Type*} [TopologicalSpace Y]
    {w : Y → Directions E} {z : Y → E} (hX : IsCompact X)
    (hw : Continuous (fun t => (w t : E))) (hz : Continuous z) :
    IsClosed {t | w t ∉ positivePolar (ballContacts X (z t) r)} := by
  let : CompactSpace X := isCompact_iff_compactSpace.mp hX
  let K := {t : Y × X × X | dist (t.2.1 : E) (z t.1) ≤ r ∧
    dist (t.2.1 : E) (t.2.2 : E) = 1 ∧ ⟪(w t.1 : E), (t.2.1 : E) - t.2.2⟫_ℝ ≤ 0}
  have hk : IsClosed K := by
    have hx : Continuous (fun t : Y × X × X => (t.2.1 : E)) := by fun_prop
    have hy : Continuous (fun t : Y × X × X => (t.2.2 : E)) := by fun_prop
    have hi : Continuous (fun t : Y × X × X => ⟪(w t.1 : E), (t.2.1 : E) - t.2.2⟫_ℝ) :=
      (hw.comp continuous_fst).inner (hx.sub hy)
    exact (isClosed_le (hx.dist (hz.comp continuous_fst)) continuous_const).inter
      ((isClosed_eq (hx.dist hy) continuous_const).inter
        (isClosed_le hi continuous_const))
  have he : {t | w t ∉ positivePolar (ballContacts X (z t) r)} = Prod.fst '' K := by
    ext t
    constructor
    · intro h
      by_contra hn
      apply h
      rintro _ ⟨⟨x,y⟩, ⟨⟨⟨hx,hxz⟩,hy⟩,hxy⟩, rfl⟩
      exact lt_of_not_ge fun hl => hn ⟨(t,⟨x,hx⟩,⟨y,hy⟩),
        ⟨mem_closedBall.mp hxz,hxy,hl⟩,rfl⟩
    · rintro ⟨⟨t,x,y⟩, ⟨hx,hxy,hl⟩,rfl⟩ hp
      exact (hp ((x : E) - y) ⟨(x,y),⟨⟨⟨x.property,mem_closedBall.mpr hx⟩,y.property⟩,
        hxy⟩,rfl⟩).not_ge hl
  rw [he]
  exact isClosedMap_fst_of_compactSpace K hk

omit [InnerProductSpace ℝ E] in
private theorem contacts_unit (z : E) : ∀ a ∈ ballContacts X z r, ‖a‖ = 1 := by
  rintro _ ⟨⟨x,y⟩, ⟨_, hxy⟩, rfl⟩
  exact (dist_eq_norm x y).symm.trans hxy

private theorem select_of_polar (hd : diam X = 1) {z x : E} {w : Directions E}
    (h : w ∈ positivePolar (ballContacts X z r)) (hx : x ∈ X) (hz : dist x z ≤ r) :
    x ∈ selected X (w : E) := by
  intro y hy hxy
  exact h (x-y) ⟨(x,y), ⟨⟨⟨hx, mem_closedBall.mpr hz⟩, hy⟩, hxy.trans hd⟩, rfl⟩

/-- One contact direction selects the entire enlarged patch. -/
private theorem repair_direction (hX : IsCompact X) (hd : diam X = 1)
    (hr : (1+4*r)^2 < 2) (u : Directions E) (z : E) :
    ∃ w : Directions E, ∀ x ∈ X, dist x z ≤ 2*r → x ∈ selected X (w : E) := by
  suffices ∃ w, w ∈ positivePolar (ballContacts X z (2*r)) by
    obtain ⟨w,hw⟩ := this
    exact ⟨w, fun _ hx hz => select_of_polar hd hw hx hz⟩
  rcases (ballContacts X z (2*r)).eq_empty_or_nonempty with he | ⟨a,ha⟩
  · exact ⟨u, by simp [he, positivePolar]⟩
  have hn := contacts_unit z a ha
  refine ⟨⟨a,hn⟩, fun b hb => ?_⟩
  have hs := ballContacts_dist hX hd z _ a ha b hb
  have hl := pow_le_pow_left₀ dist_nonneg hs 2
  rw [dist_eq_norm, norm_sub_sq_real, hn, contacts_unit z b hb] at hl
  change 0 < ⟪a,b⟫_ℝ
  linarith only [hr, hl]

omit [InnerProductSpace ℝ E] in
private theorem cover_of_packing (hpack : ∀ (m : ℕ) (x : Fin m → E), (∀ i, x i ∈ A) →
    (∀ i j, i ≠ j → 2*r < dist (x i) (x j)) → m ≤ B) :
    ∃ z : Fin B → E, ∀ x ∈ A, ∃ i, dist x (z i) ≤ 2*r := by
  by_contra! hmiss
  have build (m : ℕ) (hm : m ≤ B+1) : ∃ x : Fin m → E, (∀ i, x i ∈ A) ∧
      ∀ i j, i ≠ j → 2*r < dist (x i) (x j) := by
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
    | succ m ih =>
      obtain ⟨x,hx,hs⟩ := ih (by omega)
      let z : Fin B → E := fun i => if h : i.val < m then x ⟨i.val,h⟩ else 0
      obtain ⟨a,ha,hfar⟩ := hmiss z
      have hf (i : Fin m) : 2*r < dist a (x i) := by
        simpa [z,i.isLt] using hfar (i.castLE (Nat.le_of_succ_le_succ hm))
      refine ⟨Fin.cons a x, ?_, ?_⟩
      · intro i
        cases i using Fin.cases with
        | zero => simpa using ha
        | succ i => simpa using hx i
      · intro i j hij
        cases i using Fin.cases with
        | zero =>
          cases j using Fin.cases with
          | zero => exact False.elim (hij rfl)
          | succ j => simpa using hf j
        | succ i =>
          cases j using Fin.cases with
          | zero => simpa [dist_comm] using hf i
          | succ j => simpa using hs i j (fun he => hij (congrArg Fin.succ he))
  obtain ⟨x,hx,hs⟩ := build (B+1) le_rfl
  exact Nat.not_succ_le_self B (hpack _ x hx hs)

omit [InnerProductSpace ℝ E] in
/-- Reflection reverses all the outgoing chords while preserving the
radius and the source diameter. -/
private theorem reflected_contacts (X : Set E) (z : E) (r : ℝ) :
    Neg.neg '' ballContacts X z r = ballContacts (Neg.neg '' X) (-z) r := by
  ext a
  constructor
  · rintro ⟨_,⟨⟨x,y⟩,⟨⟨⟨hx,hz⟩,hy⟩,hd⟩,rfl⟩,rfl⟩
    refine ⟨(-x,-y),⟨⟨⟨⟨x,hx,rfl⟩,?_⟩,⟨y,hy,rfl⟩⟩,?_⟩,?_⟩
    · exact mem_closedBall.mpr ((dist_neg_neg x z).trans_le (mem_closedBall.mp hz))
    · exact (dist_neg_neg x y).trans hd
    · simp [neg_sub]
      rw [sub_eq_add_neg,add_comm]
  · rintro ⟨⟨x,y⟩,⟨⟨⟨⟨x,hx,rfl⟩,hz⟩,⟨y,hy,rfl⟩⟩,hd⟩,rfl⟩
    refine ⟨x-y,⟨(x,y),⟨⟨⟨hx,?_⟩,hy⟩,?_⟩,rfl⟩,?_⟩
    · exact mem_closedBall.mpr ((dist_neg_neg x z).symm.trans_le (mem_closedBall.mp hz))
    · exact (dist_neg_neg x y).symm.trans hd
    · simp [neg_sub]
      rw [sub_eq_add_neg,add_comm]

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure (Directions E)} [IsProbabilityMeasure μ] {ν : Measure E} [IsProbabilityMeasure ν]

omit [SecondCountableTopology E] in
private theorem lightMiss_le (hX : IsCompact X) (hd : diam X = 1) (hp' : 2*p ≤ 1)
    (hpolar : BallPatchBound μ r p) (z : E) :
    μ.real {w | lightMiss X r w z} ≤ 1 - 2*p := by
  let A := ballContacts X z r
  let B := Neg.neg '' A
  have hA : IsCompact A := compact_ballContacts hX _ _
  have hB : IsCompact B := hA.image continuous_neg
  have he : {w | lightMiss X r w z} = (positivePolar A ∪ positivePolar B)ᶜ := by
    ext w
    have heq : opposite w ∈ positivePolar A ↔ w ∈ positivePolar B := by
      constructor
      · rintro h _ ⟨a,ha,rfl⟩
        simpa [opposite, inner_neg_left, inner_neg_right] using h a ha
      · intro h a ha
        simpa [opposite, inner_neg_left, inner_neg_right] using h (-a) ⟨a,ha,rfl⟩
    simp only [lightMiss, mem_ofPred_eq, mem_compl_iff, mem_union, not_or, ← heq, A]
  have hma := (isOpen_positivePolar hA).measurableSet
  have hmb := (isOpen_positivePolar hB).measurableSet
  rw [he, measureReal_compl (hma.union hmb), probReal_univ]
  apply sub_le_sub_left
  rcases A.eq_empty_or_nonempty with hem | hne
  · simpa [hem, positivePolar] using hp'
  have hdis : Disjoint (positivePolar A) (positivePolar B) := by
    obtain ⟨a,ha⟩ := hne
    apply Set.disjoint_left.mpr
    intro w hw hw'
    have hh := hw' (-a) ⟨a,ha,rfl⟩
    rw [inner_neg_right] at hh
    exact (neg_pos.mp hh).not_ge (hw a ha).le
  rw [measureReal_union hdis hmb, two_mul]
  apply add_le_add (hpolar X hX hd z hne)
  have hi : Isometry (Neg.neg : E → E) := Isometry.of_dist_eq dist_neg_neg
  have hn : B.Nonempty := hne.image _
  have hb : B = ballContacts (Neg.neg '' X) (-z) r := reflected_contacts X z r
  rw [hb] at hn ⊢
  exact hpolar _ (hX.image continuous_neg) ((hi.diam_image X).trans hd) (-z) hn

/-- A sample of antipodal pairs followed by individual repairs. The center
law is used only through its mass on closed balls about source points. -/
theorem selection_of_antipodal_trials (hr : 0 < r) (hr' : (1+4*r)^2 < 2)
    (hp : 0 ≤ 2*p) (hp' : 2*p ≤ 1) (hpolar : BallPatchBound μ r p)
    (hX : IsCompact X) (hd : diam X = 1)
    (hcenter : ∀ x ∈ X, 1 / (1 + 1/(2*r))^d ≤ ν.real (closedBall x r)) (k : ℕ) :
    ∃ w : Fin (2*k + ⌊(1 + 1/(2*r))^d * (1-2*p)^k⌋₊) → Directions E,
      ∀ x ∈ X, ∃ i, x ∈ selected X (w i) := by
  have hm : IsClosed {t : Directions E × E | lightMiss X r t.1 t.2} := by
    have hw : Continuous (fun t : Directions E × E => (t.1 : E)) := by fun_prop
    exact (closed_miss_polar (w := Prod.fst) hX hw continuous_snd).inter
      (closed_miss_polar (w := fun t => opposite t.1) hX hw.neg continuous_snd)
  obtain ⟨w,hw⟩ := exists_sample_bound (ν := ν) (lightMiss X r) hm.measurableSet hp hp'
    (lightMiss_le hX hd hp' hpolar) k
  let U := Fin.append w (fun i => opposite (w i))
  let A := {x | x ∈ X ∧ ∀ i, x ∉ selected X (U i)}
  let B := ⌊(1 + 1/(2*r))^d * (1-2*p)^k⌋₊
  have hbad {x : E} (hx : x ∈ A) :
      closedBall x r ⊆ {z | ∀ i, lightMiss X r (w i) z} := by
    intro z hz i
    have hzx : dist x z ≤ r := (dist_comm x z).trans_le (mem_closedBall.mp hz)
    constructor
    · intro h
      apply hx.2 (i.castAdd k)
      simpa only [U, Fin.append_left] using select_of_polar hd h hx.1 hzx
    · intro h
      apply hx.2 (i.natAdd k)
      simpa only [U, Fin.append_right] using select_of_polar hd h hx.1 hzx
  have hpack (m : ℕ) (x : Fin m → E) (hx : ∀ i, x i ∈ A)
      (hs : ∀ i j, i ≠ j → 2*r < dist (x i) (x j)) : m ≤ B := by
    let V (i) := closedBall (x i) r
    have hdis : Pairwise (Function.onFun Disjoint V) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      intro z hi hj
      exact (hs i j hij).not_ge (by
        linarith only [mem_closedBall.mp hi, mem_closedBall.mp hj,
          dist_triangle_left (x i) (x j) z])
    have hsub : (⋃ i, V i) ⊆ {z | ∀ i, lightMiss X r (w i) z} :=
      iUnion_subset fun i => hbad (hx i)
    apply Nat.le_floor
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < (1 + 1/(2*r))^d)]
    calc
      _ = ∑ _i : Fin m, 1 / (1 + 1/(2*r))^d := by simp [div_eq_mul_inv]
      _ ≤ ∑ i, ν.real (V i) := Finset.sum_le_sum fun i _ => hcenter _ (hx i).1
      _ = ν.real (⋃ i, V i) :=
        (measureReal_iUnion_fintype hdis (fun _ => measurableSet_closedBall)).symm
      _ ≤ (1-2*p)^k := (measureReal_mono hsub).trans hw
  obtain ⟨z,hz⟩ := cover_of_packing hpack
  obtain ⟨u,_⟩ := nonempty_of_measure_ne_zero (show μ univ ≠ 0 by simp)
  choose v hv using fun i => repair_direction hX hd hr' u (z i)
  rw [two_mul k]
  change ∃ v : Fin (k+k+B) → Directions E, ∀ x ∈ X, ∃ i, x ∈ selected X (v i)
  refine ⟨Fin.append U v, fun x hx => ?_⟩
  by_cases h : ∃ i, x ∈ selected X (U i)
  · obtain ⟨i,hi⟩ := h
    exact ⟨i.castAdd B, by simpa only [Fin.append_left] using hi⟩
  · obtain ⟨i,hi⟩ := hz x ⟨hx, not_exists.mp h⟩
    exact ⟨i.natAdd (k+k), by simpa only [Fin.append_right] using hv i x hx hi⟩

/-- The illumination estimate of §13, conditional on the polar lower
bound and the normalized center law from the isodiametric inequality. -/
theorem illumination_of_single_patch (hr : 0 < r) (hr' : (1+4*r)^2 < 2)
    (hp : 0 ≤ 2*p) (hp' : 2*p ≤ 1) (hpolar : BallPatchBound μ r p)
    (hcenter : ∀ K : Set E, IsCompact K → diam K = 1 →
      ∃ ν : Measure E, IsProbabilityMeasure ν ∧
        ∀ x ∈ K, 1 / (1 + 1/(2*r))^d ≤ ν.real (closedBall x r))
    (k : ℕ) (hX : IsCompact X) (hcv : Convex ℝ X) (hw : HasConstantWidth X)
    (hpos : 0 < diam X) :
    ∃ w : Fin (2*k + ⌊(1 + 1/(2*r))^d * (1-2*p)^k⌋₊) → Directions E,
      ∀ x ∈ frontier X, ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • (w i : E) ∈ interior X := by
  apply illuminate_of_unit_selection hX hcv hw hpos
  intro K hK hd
  obtain ⟨ν,hν,hc⟩ := hcenter K hK hd
  exact selection_of_antipodal_trials hr hr' hp hp' hpolar hK hd hc k

end BorsukParity
