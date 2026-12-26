module

public import BorsukParity.SuccessArithmetic
public import BorsukParity.SphereTrials
public import BorsukParity.LatitudeSpectrum

@[expose] public section

/-! Verification of the success probability for the balanced rows.
With r² = (t+c)/(1+t), the extra factor 1/r in the probability cancels
one power of r from the expansion of the cap area. -/

namespace BorsukParity.TrialData.CapArithmetic

open SphereLaw

variable {a : Row} {w : Witness}

private theorem B_pos : 0 < (B:ℝ) := by unfold B; positivity

private theorem parameters (ha : 40 ≤ a.d) (hw : w.valid a) :
    let c := w.c/(B:ℝ)
    let s := w.s/(B:ℝ)
    let q := w.q/(B:ℝ)
    let t := Real.sqrt (c + (1-c)/((a.d:ℝ)-1))
    9/20 ≤ c ∧ c ≤ 1/2 ∧ c ≤ 1 - (1+2*a.radiusReal)^2/2 ∧
    0 < s ∧ ((a.d:ℝ)-1)/a.d ≤ 2*s^2 ∧
    0 < q ∧ q^2 + (a.radiusReal+s)^2 ≤ 1 ∧
    (w.r/(B:ℝ))^2 ≤ (t+c)/(1+t) ∧ (w.h/(B:ℝ))^2 ≤ (1-c)/(1+t) := by
  intro c s q t
  obtain ⟨hcl,hcu,hsp,hqp,hpc,hs,hq,htl,htu,hr,hh,_⟩ := hw
  have hB := B_pos
  have hdim : (40:ℝ) ≤ a.d := by exact_mod_cast ha
  have hd : 0 < (a.d:ℝ) := by linarith
  have hm : 0 < (a.d:ℝ)-1 := by linarith
  have hc : 9/20 ≤ c := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hcl
    push_cast at h
    unfold c
    field_simp
    linarith only [h]
  have hc' : c ≤ 1/2 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hcu
    push_cast at h
    unfold c
    field_simp
    linarith only [h]
  refine ⟨hc,hc',?_,by unfold s; positivity,?_,by unfold q; positivity,?_,?_⟩
  · have h := Nat.cast_le (α := ℝ) |>.mpr hpc
    push_cast at h
    unfold c Row.radiusReal
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hs
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at h
    push_cast at h
    unfold s
    field_simp
    linarith only [h]
  · have h := Nat.cast_le (α := ℝ) |>.mpr hq
    push_cast at h
    unfold q s Row.radiusReal
    unfold B at h ⊢
    push_cast at h ⊢
    linarith only [h]
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hts : t^2 = c + (1-c)/((a.d:ℝ)-1) :=
    Real.sq_sqrt (add_nonneg (by linarith) (div_nonneg (by linarith) hm.le))
  have hbc : w.c ≤ B := by omega
  have hd₁ : 1 ≤ a.d := by omega
  have hl : w.t/(B:ℝ) ≤ t := by
    apply (sq_le_sq₀ (by positivity) ht).mp
    rw [hts]
    have h := Nat.cast_le (α := ℝ) |>.mpr htl
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hd₁, Nat.cast_sub hbc,
      Nat.cast_one] at h
    unfold c
    field_simp
    linarith only [h]
  have hu : t ≤ ((w.t:ℝ)+1)/B := by
    apply (sq_le_sq₀ ht (by positivity)).mp
    rw [hts]
    have h := Nat.cast_le (α := ℝ) |>.mpr htu
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hd₁, Nat.cast_sub hbc,
      Nat.cast_one] at h
    unfold c
    field_simp
    linarith only [h]
  constructor
  · rw [le_div_iff₀ (by positivity : 0 < 1+t)]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (sq_nonneg _)).trans
      (le_trans ?_ (add_le_add hl le_rfl))
    have h := Nat.cast_le (α := ℝ) |>.mpr hr
    push_cast at h
    unfold c
    field_simp
    linarith only [h]
  · rw [le_div_iff₀ (by positivity : 0 < 1+t)]
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hu) (sq_nonneg _)).trans ?_
    have h := Nat.cast_le (α := ℝ) |>.mpr hh
    simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_sub hbc, Nat.cast_one] at h
    unfold c
    field_simp
    linarith only [h]


/-- Both the auxiliary geometry and the cap comparison, with parameters
chosen from the integer witnesses for the six balanced rows. -/
theorem balanced_success (a : Row) (ha : a ∈ rows) (hd : 40 ≤ a.d) :
    ∃ c s q t : ℝ, 9/20 ≤ c ∧ c ≤ 1/2 ∧ c ≤ 1 - (1+2*a.radiusReal)^2/2 ∧
      0 ≤ t ∧ t^2 = c + (1-c)/((a.d:ℝ)-1) ∧
      0 < s ∧ ((a.d:ℝ)-1)/a.d ≤ 2*s^2 ∧
      0 < q ∧ q^2 + (a.radiusReal+s)^2 ≤ 1 ∧
      a.successReal/2 ≤ q / (2 * Real.sqrt ((t+c)/(1+t))) *
        balancedCap a.d (2 / mass a.d) (Real.sqrt ((1-c)/(t+c))) := by
  let w := witness a.d
  have hw : w.valid a := success_checked a ha hd
  let c := w.c/(B:ℝ)
  let s := w.s/(B:ℝ)
  let q := w.q/(B:ℝ)
  let t := Real.sqrt (c + (1-c)/((a.d:ℝ)-1))
  obtain ⟨hc,hc',hc'',hs,hs',hq,hq',hl,hh⟩ := parameters hd hw
  have hdim : (40:ℝ) ≤ a.d := by exact_mod_cast hd
  have hc₀ : 0 < c := by linarith only [hc]
  have hc₁ : 0 < 1-c := by linarith only [hc']
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have hts : t^2 = c + (1-c)/((a.d:ℝ)-1) :=
    Real.sq_sqrt (add_nonneg hc₀.le (div_nonneg hc₁.le (by linarith only [hdim])))
  refine ⟨c,s,q,t,hc,hc',hc'',ht,hts,hs,hs',hq,hq',?_⟩
  let r := Real.sqrt ((t+c)/(1+t))
  let θ := Real.sqrt ((1-c)/(1+t))
  have hr : 0 < r := by unfold r; positivity
  have hθ : 0 < θ := by unfold θ; positivity
  have hθr : θ/r = Real.sqrt ((1-c)/(t+c)) := by
    unfold θ r
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    field_simp
  have h : θ^2 + r^2 = 1 := by
    unfold θ r
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    field_simp
    ring
  have hl' : w.r/(B:ℝ) ≤ r := Real.le_sqrt_of_sq_le hl
  have hh' : w.h/(B:ℝ) ≤ θ := Real.le_sqrt_of_sq_le hh
  let n := a.d-2
  have he : a.d = n+2 := by unfold n; omega
  have he' : (a.d:ℝ) = (n:ℝ)+2 := by exact_mod_cast he
  let K := 2 / mass a.d
  have hK : normal n / (Q:ℝ) ≤ K := by unfold K; rw [he']; exact normal_bound n
  have hK₀ : 0 ≤ K := (by positivity : 0 ≤ normal n / (Q:ℝ)).trans hK
  let F := factor w.r B 245 n / (Q:ℝ)
  have hB := B_pos
  have hQ := Q_pos
  have hval : a.successReal ≤ q * (normal n / (Q:ℝ)) * (w.h/(B:ℝ)) *
      (w.r/(B:ℝ))^n * F := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hv⟩ := hw
    have hv' := Nat.cast_le (α := ℝ) |>.mpr hv
    push_cast at hv'
    have heq : q * (normal n / (Q:ℝ)) * (w.h/(B:ℝ)) * (w.r/(B:ℝ))^n * F =
        ((w.q:ℝ) * normal n * w.h * (w.r:ℝ)^n * factor w.r B 245 n) /
          ((B:ℝ)^a.d * (Q:ℝ)^2) := by
      unfold q F
      rw [he, pow_add, div_pow]
      field_simp
    rw [heq, Row.successReal, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith only [hv']
  have hval' : a.successReal ≤ q*K*θ*r^n*F := by
    have hp : 0 < q := hq
    exact hval.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hK hp.le) hh'
        (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity) hl' n)
        (by positivity) (by positivity)) (by unfold F; positivity))
  have hint : K * θ * r^(n+1) * F ≤ balancedCap a.d K (θ/r) := by
    rw [he']
    exact cap_lower w.r B 245 n hB hl' hr hθ h hK₀
  rw [← hθr]
  refine (div_le_div_of_nonneg_right hval' (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hint (div_nonneg hq.le (by positivity)))
  apply le_of_eq
  rw [pow_succ]
  field_simp
  rfl

end BorsukParity.TrialData.CapArithmetic

namespace BorsukParity.TrialData

open Set Metric Bornology MeasureTheory BorsukFormal SphereLaw

/-- For every row of the balanced method, the only analytic hypothesis
left is the spherical harmonic expansion on the tangent spheres. -/
theorem table_partition_large {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : Set E}
    (a : Row) (ha : a ∈ rows) (hl : 40 ≤ a.d) (hd : Module.finrank ℝ E = a.d)
    (hspec : ∀ p : Directions E,
      HasLatitudeSpectrum (fiberLaw p hd (row_dim a ha)) ((a.d:ℝ)-1))
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X a.pieces := by
  obtain ⟨c,s,q,t,hc,hc',hc'',ht,hts,hs,hs',hq,hq',hP⟩ :=
    CapArithmetic.balanced_success a ha hl
  have hm : 13 ≤ (a.d:ℝ)-1 := by
    have : (40:ℝ) ≤ a.d := by exact_mod_cast hl
    linarith
  have hc₀ : 0 < c := by linarith
  exact table_partition_uniform_balanced a ha hd hc₀ hc'' (add_pos_of_nonneg_of_pos ht hc₀)
    hs hs' hq hq' (fun p _ _ ma _ hu hp hz =>
      (hspec p).bound hm hc hc' ht hts ma hu hp hz) hP hb hpos

end BorsukParity.TrialData
