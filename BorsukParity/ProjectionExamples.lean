module

public import BorsukParity.BalancedLower
public import Mathlib.Tactic.Module

@[expose] public section

/-! The two possible Borsuk numbers of a plane projection. In one
plane the three coordinate lines give a diameter triangle. In the
other, reflection across a coordinate plane forces all diameter chords
to be parallel. -/

open Set Metric BorsukFormal
open scoped InnerProductSpace ComplexConjugate

namespace BorsukParity.ProjectorModel

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] {p : V → E}

private theorem span_two {A B : E} (hA : ‖A‖^2 = 2) (hB : ‖B‖^2 = 2/3)
    (hAB : ⟪A,B⟫_ℝ = 0) : Module.finrank ℝ (Submodule.span ℝ ({A,B} : Set E)) = 2 := by
  have hne : A ≠ 0 := by intro he; simp [he] at hA
  have hne' : B ≠ 0 := by intro he; norm_num [he] at hB
  have hi : LinearIndependent ℝ ![A,B] := by
    apply linearIndependent_of_ne_zero_of_inner_eq_zero
    · intro i
      fin_cases i
      · exact hne
      · exact hne'
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [inner_eq_zero_symm.mp hAB]
  have hr : Set.range ![A,B] = ({A,B} : Set E) := by
    ext x
    simp [eq_comm,or_comm]
  rw [← hr,finrank_span_eq_card hi,Fintype.card_fin]

private theorem unit_of_inner {x : V} (hx : ⟪x,x⟫_ℂ = 1) : ‖x‖ = 1 := by
  have he := inner_self_eq_norm_sq (𝕜 := ℂ) x
  rw [hx] at he
  change (1 : ℝ) = ‖x‖^2 at he
  nlinarith [norm_nonneg x]

/-- Reflection fixes the scores of projectors on the coordinate plane.
For an extremal lift, the reflected ray must be unchanged. -/
private theorem reflection (h : ProjectorModel p) {a b t c x y : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ht : ‖t‖ = 1) (hc : ‖c‖ = 1)
    (hac : ⟪a,c⟫_ℂ = 0) (hbc : ⟪b,c⟫_ℂ = 0) (htc : ⟪t,c⟫_ℂ = 0)
    (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (hm : p x-p y ∈ Submodule.span ℝ ({p a-p b,p t} : Set E)) :
    ‖⟪c,x⟫_ℂ‖^2 = 0 ∨ ‖⟪c,x⟫_ℂ‖^2 = 1 := by
  let z := x - (2 * ⟪c,x⟫_ℂ) • c
  have hcx : ⟪x,c⟫_ℂ = conj ⟪c,x⟫_ℂ := (inner_conj_symm _ _).symm
  have hz : ‖z‖ = 1 := by
    apply unit_of_inner
    unfold z
    simp only [inner_sub_left,inner_sub_right,inner_smul_left,inner_smul_right,
      inner_self_eq_one_of_norm_eq_one hx,inner_self_eq_one_of_norm_eq_one hc,hcx,
      map_mul,map_ofNat]
    ring
  have hz' (v : V) (hv : ‖v‖ = 1) (hvc : ⟪v,c⟫_ℂ = 0) :
      ⟪p v,p z⟫_ℝ = ⟪p v,p x⟫_ℝ := by
    rw [h.gram _ hv _ hz,h.gram _ hv _ hx]
    simp [z,inner_sub_right,inner_smul_right,hvc]
  have he : ⟪p x-p y,p z⟫_ℝ = ⟪p x-p y,p x⟫_ℝ := by
    obtain ⟨r,s,hrs⟩ := Submodule.mem_span_pair.mp hm
    rw [← hrs]
    simp only [inner_add_left,real_inner_smul_left,inner_sub_left,hz' a ha hac,
      hz' b hb hbc,hz' t ht htc]
  have hzx : ⟪x,z⟫_ℂ = ((1-2*‖⟪c,x⟫_ℂ‖^2 : ℝ):ℂ) := by
    unfold z
    rw [inner_sub_right,inner_smul_right,hcx,inner_self_eq_one_of_norm_eq_one hx,
      mul_assoc,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    push_cast
    ring
  rw [inner_sub_left,inner_sub_left,h.gram _ hx _ hz,h.gram _ hy _ hz,
    h.gram _ hx _ hx,h.gram _ hy _ hx,inner_self_eq_one_of_norm_eq_one hx,
    inner_eq_zero_symm.mp hxy,norm_one,norm_zero,hzx,Complex.norm_real,Real.norm_eq_abs,
    sq_abs] at he
  have hle := norm_inner_le_norm c x (𝕜 := ℂ)
  rw [hc,hx,one_mul] at hle
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
  rcases (sq_nonneg ‖⟪c,x⟫_ℂ‖).eq_or_lt with h0 | h0
  · exact Or.inl h0.symm
  right
  by_contra hn
  have hl : ‖⟪c,x⟫_ℂ‖^2 < 1 := lt_of_le_of_ne (by simpa using h1) hn
  linarith [mul_pos h0 (sub_pos.mpr hl), sq_nonneg ‖⟪y,z⟫_ℂ‖]

variable [FiniteDimensional ℂ V] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] in
private theorem axial (h : ProjectorModel p) {a b t c : V}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (ht : ‖t‖ = 1) (hc : ‖c‖ = 1)
    (hac : ⟪a,c⟫_ℂ = 0) (hbc : ⟪b,c⟫_ℂ = 0) (htc : ⟪t,c⟫_ℂ = 0)
    (hA : ‖p a-p b‖^2 = 2) (hAt : ⟪p a-p b,p t⟫_ℝ = 0)
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x,y⟫_ℂ = 0)
    (hm : p x-p y ∈ Submodule.span ℝ ({p a-p b,p t} : Set E)) :
    ∃ r : ℝ, r • (p a-p b) = p x-p y := by
  have hr := h.reflection ha hb ht hc hac hbc htc hx hy hxy hm
  have hm' : p y-p x ∈ Submodule.span ℝ ({p a-p b,p t} : Set E) := by
    simpa only [neg_sub] using Submodule.neg_mem _ hm
  have hs := h.reflection ha hb ht hc hac hbc htc hy hx (inner_eq_zero_symm.mp hxy) hm'
  obtain ⟨r,s,he⟩ := Submodule.mem_span_pair.mp hm
  have he1 := congrArg (fun v => ⟪p c,v⟫_ℝ) he
  simp only [inner_add_right,real_inner_smul_right,inner_sub_right,h.gram _ hc _ ha,
    h.gram _ hc _ hb,h.gram _ hc _ ht,h.gram _ hc _ hx,h.gram _ hc _ hy,
    inner_eq_zero_symm.mp hac,inner_eq_zero_symm.mp hbc,inner_eq_zero_symm.mp htc,norm_zero] at he1
  have hle := congrArg (fun v => ‖v‖^2) he
  change ‖r • (p a-p b) + s • p t‖^2 = ‖p x-p y‖^2 at hle
  rw [norm_add_sq_real,real_inner_smul_left,real_inner_smul_right,hAt,
    norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    hA,h.norm_sq ht,← dist_eq_norm,h.dist_sq hx hy,hxy,norm_zero] at hle
  have hs0 : s = 0 := by
    have he2 : s = 0 ∨ s = 3 ∨ s = -3 := by
      rcases hr with hr|hr <;> rcases hs with hs|hs
      · left; linarith
      · right; left; linarith
      · right; right; linarith
      · left; linarith
    rcases he2 with he2|he2|he2
    · exact he2
    · rw [he2] at hle
      linarith [sq_nonneg r]
    · rw [he2] at hle
      linarith [sq_nonneg r]
  exact ⟨r,by simpa [hs0] using he⟩

private theorem axial_partition (h : ProjectorModel p) {W : Submodule ℝ E}
    (hw : Module.finrank ℝ W = 2) (A : E)
    (hax : ∀ x : V, ‖x‖ = 1 → ∀ y : V, ‖y‖ = 1 → ⟪x,y⟫_ℂ = 0 →
      p x-p y ∈ W → ∃ r : ℝ, r • A = p x-p y) :
    StrictPartition (W.starProjection '' (p '' sphere (0 : V) 1)) 2 := by
  let X := W.starProjection '' (p '' sphere (0 : V) 1)
  let f (x : E) := ⟪A,x⟫_ℝ
  have hf : Continuous f := continuous_const.inner continuous_id
  have hc : IsCompact X := h.compact.image W.starProjection.continuous
  have hp : 0 < diam X := h.projection_pos (by omega)
  have hd (x : E) (hx : x ∈ X) (y : E) (hy : y ∈ X) (hsg : 0 ≤ f x * f y) :
      dist x y < diam X := by
    apply (dist_le_diam_of_mem hc.isBounded hx hy).lt_of_ne
    rintro he
    obtain ⟨_,⟨v,hv,rfl⟩,rfl⟩ := hx
    obtain ⟨_,⟨w,hw',rfl⟩,rfl⟩ := hy
    have hvn : ‖v‖ = 1 := by simpa using hv
    have hwn : ‖w‖ = 1 := by simpa using hw'
    obtain ⟨hvw, hm⟩ := (h.projection_pair_iff hw.ge hvn hwn).mp he
    obtain ⟨r,hr⟩ := hax v hvn w hwn hvw hm
    have hval (u : V) : r * f (W.starProjection (p u)) = ⟪p v-p w,p u⟫_ℝ := by
      unfold f
      rw [← real_inner_smul_left,hr]
      have ho := W.starProjection_inner_eq_zero (p u) _ hm
      rw [inner_sub_left,sub_eq_zero] at ho
      rw [real_inner_comm (W.starProjection _) (p v-p w),real_inner_comm (p u) (p v-p w),ho]
    have hx1 := hval v
    have hy1 := hval w
    rw [inner_sub_left,real_inner_self_eq_norm_sq,h.norm_sq hvn,h.gram _ hwn _ hvn,
      inner_eq_zero_symm.mp hvw,norm_zero] at hx1
    rw [inner_sub_left,real_inner_self_eq_norm_sq,h.norm_sq hwn,h.gram _ hvn _ hwn,
      hvw,norm_zero] at hy1
    have hle := mul_nonneg (sq_nonneg r) hsg
    rw [sq,mul_mul_mul_comm,hx1,hy1] at hle
    norm_num at hle
  let P := X ∩ {x | 0 ≤ f x}
  let N := X ∩ {x | f x ≤ 0}
  have hP : IsCompact P := hc.inter_right (isClosed_le continuous_const hf)
  have hN : IsCompact N := hc.inter_right (isClosed_le hf continuous_const)
  apply CompactCover.partition
  refine ⟨![P,N], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨hP, diam_lt_of_compact hP hp fun x hx y hy =>
        hd _ hx.1 _ hy.1 (mul_nonneg hx.2 hy.2)⟩
    · exact ⟨hN, diam_lt_of_compact hN hp fun x hx y hy =>
        hd _ hx.1 _ hy.1 (mul_nonneg_of_nonpos_of_nonpos hx.2 hy.2)⟩
  · ext x
    simp only [mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨fun h => h.elim And.left And.left,
      fun hx => (le_total 0 (f x)).imp (fun h => ⟨hx,h⟩) (fun h => ⟨hx,h⟩)⟩

private theorem repeat_labels {X : Type*} [MetricSpace X] {C : Set X}
    (hc : IsCompact C) (hp : 0 < diam C) {d s n : ℕ} (h : StrictPartition C d)
    (hn : d*s ≤ n) : StrictMultiCover C s n := by
  obtain ⟨A,ha,hh⟩ := (strictMultiCover_one_iff hc.isBounded).mpr h
  let e : Fin d × Fin s ≃ Fin (d*s) := finProdFinEquiv
  apply CoverBelow.pad (n := d*s) _ hp hn
  refine ⟨fun i => A (e.symm i).1, fun i => ha _, ?_⟩
  intro x hx
  obtain ⟨f,hf⟩ := hh _ hx
  let j : Fin s ↪ Fin (d*s) := ⟨fun k => e (f 0,k), fun k l h => congrArg Prod.snd (e.injective h)⟩
  refine ⟨j, fun k => ?_⟩
  change x ∈ A (e.symm (e (f 0,k))).1
  rw [e.symm_apply_apply]
  exact hf 0

theorem three_mul_le {X : Type*} [MetricSpace X] {C : Set X} {s n : ℕ} (hc : IsCompact C)
    {x y z : X} (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ C)
    (hxy : dist x y = diam C) (hxz : dist x z = diam C) (hyz : dist y z = diam C)
    (hcov : StrictMultiCover C s n) : 3*s ≤ n := by
  obtain ⟨A,ha,hh⟩ := hcov
  obtain ⟨f,hf⟩ := hh _ hx
  obtain ⟨g,hg⟩ := hh _ hy
  obtain ⟨k,hk⟩ := hh _ hz
  have hdiff (a b : X) (hab : dist a b = diam C) (i j : Fin n)
      (hai : a ∈ A i) (hbj : b ∈ A j) : i ≠ j := by
    rintro rfl
    exact ((dist_le_diam_of_mem (hc.isBounded.subset (ha _).1) hai hbj).trans_lt
      (ha _).2).ne hab
  have hfg := f.injective.sumElim g.injective (fun i j => hdiff x y hxy _ _ (hf i) (hg j))
  have h3 := hfg.sumElim k.injective (by
    rintro (i|i) j
    · exact hdiff x z hxz _ _ (hf i) (hk j)
    · exact hdiff y z hyz _ _ (hg i) (hk j))
  have hc' := Fintype.card_le_of_injective _ h3
  simp only [Fintype.card_sum,Fintype.card_fin] at hc'
  omega

/-- The axial plane spanned by a coordinate difference and the
projector onto the sum of those two coordinates has exactly 2s labels. -/
theorem plane_two (h : ProjectorModel p) :
    ∃ W : Submodule ℝ E, Module.finrank ℝ W = 2 ∧
      ∀ s n, StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n ↔
        2*s ≤ n := by
  let e := (stdOrthonormalBasis ℂ V).reindex (finCongr h.dim)
  let a := e 0
  let b := e 1
  let c := e 2
  have ha : ‖a‖ = 1 := e.orthonormal.1 _
  have hb : ‖b‖ = 1 := e.orthonormal.1 _
  have hc : ‖c‖ = 1 := e.orthonormal.1 _
  have hab : ⟪a,b⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have hac : ⟪a,c⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have hbc : ⟪b,c⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide)
  let t := (‖a+b‖ : ℂ)⁻¹ • (a+b)
  have ht : ‖t‖ = 1 := by
    have hp : ‖a+b‖ ≠ 0 := by
      apply norm_ne_zero_iff.mpr
      intro he
      have hh : ⟪a,a+b⟫_ℂ = 1 := by rw [inner_add_right,inner_self_eq_one_of_norm_eq_one ha,hab,add_zero]
      simp [he] at hh
    unfold t
    rw [norm_smul,norm_inv,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),inv_mul_cancel₀ hp]
  have htc : ⟪t,c⟫_ℂ = 0 := by simp [t,inner_smul_left,inner_add_left,hac,hbc]
  have hA : ‖p a-p b‖^2 = 2 := by
    rw [← dist_eq_norm,h.dist_sq ha hb,hab,norm_zero]
    norm_num
  have hAt : ⟪p a-p b,p t⟫_ℝ = 0 := by
    rw [inner_sub_left,h.gram _ ha _ ht,h.gram _ hb _ ht]
    simp [t,inner_smul_right,inner_add_right,hab,inner_eq_zero_symm.mp hab,
      ha,hb]
  let W := Submodule.span ℝ ({p a-p b,p t} : Set E)
  have hw : Module.finrank ℝ W = 2 := span_two hA (h.norm_sq ht) hAt
  have hp := h.axial_partition hw (p a-p b) (fun _ hx _ hy hxy hm =>
    h.axial ha hb ht hc hac hbc htc hA hAt hx hy hxy hm)
  have hc' := h.compact.image W.starProjection.continuous
  have hd := h.projection_pos (show 0 < Module.finrank ℝ W by omega)
  exact ⟨W,hw,fun _ _ => ⟨two_mul_le hc' hd,repeat_labels hc' hd hp⟩⟩

/-- The diagonal plane contains all three coordinate projectors. Its
exact multiplicity threshold is 3s. -/
theorem plane_three (h : ProjectorModel p) :
    ∃ W : Submodule ℝ E, Module.finrank ℝ W = 2 ∧
      ∀ s n, StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n ↔
        3*s ≤ n := by
  let e := (stdOrthonormalBasis ℂ V).reindex (finCongr h.dim)
  let a := e 0
  let b := e 1
  let c := e 2
  have ha : ‖a‖ = 1 := e.orthonormal.1 _
  have hb : ‖b‖ = 1 := e.orthonormal.1 _
  have hc : ‖c‖ = 1 := e.orthonormal.1 _
  have hab : ⟪a,b⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have hac : ⟪a,c⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have hbc : ⟪b,c⟫_ℂ = 0 := e.orthonormal.inner_eq_zero (by decide)
  have hA : ‖p a-p b‖^2 = 2 := by
    rw [← dist_eq_norm,h.dist_sq ha hb,hab,norm_zero]
    norm_num
  have hAc : ⟪p a-p b,p c⟫_ℝ = 0 := by
    rw [inner_sub_left,h.gram _ ha _ hc,h.gram _ hb _ hc,hac,hbc,sub_self]
  let W := Submodule.span ℝ ({p a-p b,p c} : Set E)
  have hw : Module.finrank ℝ W = 2 := span_two hA (h.norm_sq hc) hAc
  have hsum := h.sum_zero e
  rw [Fin.sum_univ_three] at hsum
  change p a + p b + p c = 0 at hsum
  have he : p c = -(p a + p b) := eq_neg_of_add_eq_zero_right hsum
  have hmab : p a-p b ∈ W := Submodule.subset_span (by simp)
  have hmac : p a-p c ∈ W := by
    refine Submodule.mem_span_pair.mpr ⟨1/2,-3/2,?_⟩
    rw [he]
    module
  have hmbc : p b-p c ∈ W := by
    have hm := W.sub_mem hmac hmab
    rwa [sub_sub_sub_cancel_left] at hm
  let X := W.starProjection '' (p '' sphere (0 : V) 1)
  have hm (x : V) (hx : ‖x‖ = 1) : W.starProjection (p x) ∈ X :=
    ⟨_,⟨x,by simpa using hx,rfl⟩,rfl⟩
  have hX := h.compact.image W.starProjection.continuous
  have hd := h.projection_pos (show 0 < Module.finrank ℝ W by omega)
  refine ⟨W,hw,fun s n => ⟨?_,repeat_labels hX hd (h.plane_projection hw)⟩⟩
  exact three_mul_le hX (hm _ ha) (hm _ hb) (hm _ hc)
    ((h.projection_pair_iff hw.ge ha hb).mpr ⟨hab,hmab⟩)
    ((h.projection_pair_iff hw.ge ha hc).mpr ⟨hac,hmac⟩)
    ((h.projection_pair_iff hw.ge hb hc).mpr ⟨hbc,hmbc⟩)

end BorsukParity.ProjectorModel
