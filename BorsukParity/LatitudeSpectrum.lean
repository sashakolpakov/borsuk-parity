module

public import BorsukParity.LatitudeRate
public import BorsukParity.SphereMoment

@[expose] public section

/-! From orthogonal degrees to the spectral input in §14. The coefficient
for degree j is the integral representation of the normalized zonal
polynomial at −t. Only the expansion itself is an input here. The bound on
each higher degree follows from the coordinate law and its second moment. -/

open MeasureTheory Set Filter
open scoped InnerProductSpace

namespace BorsukParity

open SphereLaw

variable {m c t : ℝ}

noncomputable def latitudeEigen (m t : ℝ) (j : ℕ) : ℝ :=
  ∫ y, (balancedEigenBase t y ^ j).re ∂coordLaw (m-1)

theorem latitude_eigen_le (hm : 13 ≤ m) (hc : 9/20 ≤ c) (hc' : c ≤ 1/2)
    (ht : 0 ≤ t) (hsq : t^2 = c + (1-c)/m) {j : ℕ} (hj : 2 ≤ j) :
    latitudeEigen m t j ≤ c := by
  have hd : 2 ≤ m-1 := by linarith
  have := coord_probability hd
  let Y (y : ℝ) := if y^2 ≤ 1 then y else 0
  have hy (y) : Y y ^ 2 ≤ 1 := by unfold Y; split; assumption; norm_num
  have he : Y =ᵐ[coordLaw (m-1)] id := (coord_ae _).mono fun y h => ite_eq_left h
  have he' : (fun y => Y y^2) =ᵐ[coordLaw (m-1)] (fun y => y^2) :=
    he.mono fun _ h => congrArg (fun x : ℝ => x^2) h
  have hi := (coord_integrable hd).congr he'.symm
  have hY := (integral_congr_ae he').trans (coord_second hd)
  apply le_trans _ (balanced_eigenvalue hm hc hc' ht hsq hy hi hY hj)
  exact (integral_congr_ae (he.symm.mono fun y hy' =>
    congrArg (fun x => (balancedEigenBase t x ^ j).re) hy')).le

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : Directions E}
  {ν : Measure (TangentDirections p)} [IsProbabilityMeasure ν]

/-- Pair law at correlation q. The transverse second moment bound is
the conditional covariance on the sphere perpendicular to the first
direction, tested against a bounded vector field. -/
structure LatitudePairLaw (ν : Measure (TangentDirections p)) (m q : ℝ)
    (π : Measure (TangentDirections p × TangentDirections p)) : Prop where
  first : MeasurePreserving Prod.fst π ν
  swap : MeasurePreserving Prod.swap π π
  transverse : ∀ g : TangentDirections p → E, Measurable g → (∀ u, ‖g u‖ ≤ 3) →
    (∫ uv, ⟪(uv.2:E) - q • (uv.1:E),g uv.1⟫_ℝ ^ 2 ∂π) ≤ 9*(1-q^2)/(m-1)

/-- Required part of the spherical harmonic expansion. The weights are
the squared norms of the components. For degree one we use only that
linear projection preserves the inner product with the identity field.
The transverse moment is needed only in the variance argument. -/
def HasLatitudeSpectrum (ν : Measure (TangentDirections p)) (m : ℝ) : Prop :=
  ∀ (a : TangentDirections p → E), Measurable a → (∀ u, ‖a u‖ ≤ 3) →
    ∀ t ∈ Icc (-1:ℝ) 1, ∃ (b : ℕ → ℝ) (T : E →L[ℝ] E)
      (π : Measure (TangentDirections p × TangentDirections p)),
      IsProbabilityMeasure π ∧ LatitudePairLaw ν m (-t) π ∧
      (∀ j, 0 ≤ b j) ∧ HasSum b (∫ u, ‖a u‖^2 ∂ν) ∧
      b 0 = ‖∫ u, a u ∂ν‖^2 ∧ b 1 = (∫ u, ‖T (u : E)‖^2 ∂ν) ∧
      (∫ u, ⟪(u:E),T (u:E)⟫_ℝ ∂ν) = (∫ u, ⟪(u:E),a u⟫_ℝ ∂ν) ∧
      HasSum (fun j => latitudeEigen m t j * b j)
        (∫ uv, ⟪a uv.1, a uv.2⟫_ℝ ∂π)

private theorem linear_projection (T : E →L[ℝ] E) :
    (∫ u, ⟪(u:E),T (u:E)⟫_ℝ ∂ν)^2 ≤ ∫ u, ‖T (u : E)‖^2 ∂ν := by
  let M := ∫ u, ⟪(u:E),T (u:E)⟫_ℝ ∂ν
  have hT (u : TangentDirections p) : ‖T (u:E)‖ ≤ ‖T‖ :=
    (T.le_opNorm _).trans_eq (by rw [u.property.1,mul_one])
  have hi : Integrable (fun u : TangentDirections p => ⟪(u:E),T (u:E)⟫_ℝ) ν := by
    refine Integrable.of_bound (by fun_prop) ‖T‖ (Eventually.of_forall fun u => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) (u:E) (T (u:E))).trans
      (by rw [u.property.1,one_mul]; exact hT u)
  have hi' : Integrable (fun u : TangentDirections p => ‖T (u:E)‖^2) ν := by
    refine Integrable.of_bound (by fun_prop) (‖T‖^2) (Eventually.of_forall fun u => ?_)
    change ‖‖T (u:E)‖^2‖ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hT u) _
  have hh (u : TangentDirections p) : 2*M*⟪(u:E),T (u:E)⟫_ℝ ≤ M^2 + ‖T (u:E)‖^2 := by
    have h := sq_nonneg ‖M • (u:E) - T (u:E)‖
    rw [norm_sub_sq_real,norm_smul,Real.norm_eq_abs,real_inner_smul_left,u.property.1,
      mul_one,sq_abs] at h
    linarith only [h]
  have ht := integral_mono (hi.const_mul (2*M)) ((integrable_const (M^2)).add hi') hh
  simp only [Pi.add_apply,integral_const_mul,integral_add (integrable_const _) hi',
    integral_const,probReal_univ,one_smul] at ht
  unfold M at ht
  linarith only [ht]

/-- This form also applies to the balanced finite-set estimate of §11.
Only the integral representation and the degree expansion enter. -/
theorem HasLatitudeSpectrum.bound (hs : HasLatitudeSpectrum ν m)
    (hm : 13 ≤ m) (hc : 9/20 ≤ c) (hc' : c ≤ 1/2)
    (ht : 0 ≤ t) (hsq : t^2 = c + (1-c)/m)
    {a : TangentDirections p → E} (ma : Measurable a) (ha : ∀ u, ‖a u‖ = 1)
    (hp : ∀ u v, c ≤ ⟪a u, a v⟫_ℝ)
    {z : ℝ} (hz : (∫ u, a u ∂ν) = z • (p:E)) :
    c ≤ z^2 + c*(1-z^2) - (t+c)*(∫ u, ⟪(u:E),a u⟫_ℝ ∂ν)^2 := by
  have ht' : t ≤ 1 := by nlinarith [(balanced_constants hm hc hc' ht hsq).1]
  obtain ⟨b,T,π,prob,_,hb,hn,hb₀,hb₁,hT,hR⟩ :=
    hs a ma (fun u => by rw [ha]; norm_num) t ⟨by linarith,ht'⟩
  have hn' : HasSum b 1 := by simpa [ha] using hn
  have := coord_probability (show 2 ≤ m-1 by linarith)
  have h0 : latitudeEigen m t 0 = 1 := by simp [latitudeEigen]
  have h1 : latitudeEigen m t 1 = -t := by simp [latitudeEigen,balancedEigenBase]
  have hb₀' : b 0 = z^2 := by rw [hb₀,hz,norm_smul,p.property,mul_one,Real.norm_eq_abs,sq_abs]
  have hb₁' : (∫ u, ⟪(u:E),a u⟫_ℝ ∂ν)^2 ≤ b 1 := by
    rw [hb₁,← hT]
    exact linear_projection T
  have hi : Integrable (fun uv => ⟪a uv.1,a uv.2⟫_ℝ) π := by
    refine Integrable.of_bound (by fun_prop) 1 (Eventually.of_forall fun u => ?_)
    exact (norm_inner_le_norm (𝕜 := ℝ) (a u.1) (a u.2)).trans_eq (by rw [ha,ha,one_mul])
  apply balanced_spectral_sum (by linarith) hb hb₀' hb₁' hn' h0 h1
    (fun _ hj => latitude_eigen_le hm hc hc' ht hsq hj) hR
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono (integrable_const c) hi (fun uv => hp uv.1 uv.2)

/-- The limiting comparison with the fixed decimal used in the
large-support branch. -/
theorem HasLatitudeSpectrum.latitude_bound (hs : HasLatitudeSpectrum ν m)
    (hm : 13 ≤ m) (hc : 0.4999999 ≤ c) (hc' : c ≤ 1/2)
    {a : TangentDirections p → E} (ma : Measurable a) (ha : ∀ u, ‖a u‖ = 1)
    (hp : ∀ u v, c ≤ ⟪a u, a v⟫_ℝ)
    {z : ℝ} (hz : (∫ u, a u ∂ν) = z • (p:E)) :
    c ≤ z^2 + c*(1-z^2) - (0.7071067+c)*(∫ u, ⟪(u:E),a u⟫_ℝ ∂ν)^2 := by
  have he : 0 ≤ (1-c)/m := div_nonneg (by linarith) (by linarith)
  have hn : 0 ≤ c+(1-c)/m := by linarith
  have ht : 0.7071067 ≤ Real.sqrt (c+(1-c)/m) :=
    (Real.le_sqrt (by norm_num) hn).mpr (by linarith)
  apply le_trans (hs.bound hm (by linarith) hc' (Real.sqrt_nonneg _) (Real.sq_sqrt hn) ma ha hp hz)
  exact sub_le_sub_left (mul_le_mul_of_nonneg_right (add_le_add ht le_rfl) (sq_nonneg _)) _

end BorsukParity

/-! A variance bound for finite support functions. Take a short step
with correlation q = 1 − 1/m. On the side on which the support decreases,
the old maximizing contact bounds its decrease. The radial part of the
step has length 1/m and the transverse part has second moment of order
1/m² along that contact. The spectral gap is at least 1/m. -/

open MeasureTheory Filter Set
open scoped InnerProductSpace

namespace BorsukParity

open SphereLaw

variable {m q : ℝ}

private theorem positive_eigen (hm : 13 ≤ m) (hq : 1/2 ≤ q) (hq' : q ≤ 1)
    (j : ℕ) (hj : j ≠ 0) : latitudeEigen m (-q) j ≤ q := by
  have hd : 2 ≤ m-1 := by linarith
  have := coord_probability hd
  by_cases hj' : j = 1
  · simp [hj',latitudeEigen,balancedEigenBase]
  have hq₀ : 0 ≤ q := by linarith
  have hsq := pow_le_one₀ hq₀ hq' (n := 2)
  have hY := coord_integrable hd
  have hi := (integrable_const (μ := coordLaw (m-1)) (q^2)).fun_add (hY.const_mul (1-q^2))
  have hle (y : ℝ) (hy : y^2 ≤ 1) : ‖(balancedEigenBase (-q) y ^ j).re‖ ≤
      q^2 + (1-q^2)*y^2 := by
    have he : ‖balancedEigenBase (-q) y‖^2 = q^2 + (1-q^2)*y^2 := by
      rw [balancedEigenBase,Complex.norm_add_mul_I,Real.sq_sqrt (by positivity),
        neg_neg,neg_sq,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hsq)]
    have hn : ‖balancedEigenBase (-q) y‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hsq)]
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_pow,← he]
    exact pow_le_pow_of_le_one (norm_nonneg _) hn (by omega)
  unfold latitudeEigen
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hi ((coord_ae _).mono hle)).trans
  rw [integral_add (integrable_const _) (hY.const_mul _), integral_const,
    probReal_univ,one_smul,integral_const_mul,coord_second hd]
  have h : 1/(m-1) ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hsq),
    hq',mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr hq')]

private theorem gap_sum {b : ℕ → ℝ} {S μ R : ℝ}
    (hm : 13 ≤ m) (hq : 1/2 ≤ q) (hq' : q ≤ 1)
    (hb : ∀ j, 0 ≤ b j) (h0 : b 0 = μ^2) (hn : HasSum b S)
    (hR : HasSum (fun j => latitudeEigen m (-q) j * b j) R) :
    R ≤ q*S + (1-q)*μ^2 := by
  have := coord_probability (show 2 ≤ m-1 by linarith)
  refine hasSum_le (fun j => ?_) hR
    ((hn.mul_left q).add (hasSum_ite_eq (0:ℕ) ((1-q)*μ^2)))
  by_cases hj : j = 0
  · simp [hj,latitudeEigen,h0]
    linarith
  · simp only [ite_eq_right hj,add_zero]
    exact mul_le_mul_of_nonneg_right (positive_eigen hm hq hq' _ hj) (hb j)

private theorem variance_scale {S μ R : ℝ} (hm : 13 ≤ m) (hq : q = 1-1/m)
    (hg : R ≤ q*S + (1-q)*μ^2)
    (hl : S+S-2*R ≤ 36*(1-q)^2 + 4*(9*(1-q^2)/(m-1))) :
    S - μ^2 ≤ 72/m := by
  have hm₀ : 0 < m := by linarith
  have hm₁ : 0 < m-1 := by linarith
  have ht : (1-q^2)/(m-1) ≤ 3/m^2 := by
    rw [hq]
    field_simp
    linarith only [hm]
  have he : 9*(1-q^2)/(m-1) ≤ 27/m^2 := by
    rw [mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left ht (by norm_num : (0:ℝ) ≤ 9)).trans_eq (by ring)
  have h : 2*(1/m)*(S-μ^2) ≤ 144/m^2 := by
    rw [hq] at hg hl he
    have hr : (1 - (1-1/m))^2 = 1/m^2 := by ring
    rw [hr] at hl
    simp only [div_eq_mul_inv] at hg hl he ⊢
    linarith only [hg,hl,he]
  field_simp at h ⊢
  linarith only [h]

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {p : Directions E}
  {ν : Measure (TangentDirections p)} [IsProbabilityMeasure ν]
  {π : Measure (TangentDirections p × TangentDirections p)} [IsProbabilityMeasure π]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem support_step {h : TangentDirections p → ℝ} {g : TangentDirections p → E}
    (hb : ∀ u, |h u| ≤ 3) (he : ∀ u, h u = ⟪(u:E),g u⟫_ℝ)
    (hs : ∀ u v : TangentDirections p, ⟪(v:E),g u⟫_ℝ ≤ h v)
    (u v : TangentDirections p) (hu : h v ≤ h u) :
    (h u - h v)^2 ≤ 18*(1-q)^2 + 2*⟪(v:E) - q • (u:E),g u⟫_ℝ^2 := by
  let a := (1-q)*h u
  let b := ⟪(v:E) - q • (u:E),g u⟫_ℝ
  have h1 : h u - h v ≤ a-b := by
    unfold a b
    rw [inner_sub_left,real_inner_smul_left,← he]
    linarith only [hs u v]
  have h2 : a^2 ≤ 9*(1-q)^2 := by
    unfold a
    rw [mul_pow]
    have h' := pow_le_pow_left₀ (abs_nonneg _) (hb u) 2
    rw [sq_abs] at h'
    linarith only [mul_le_mul_of_nonneg_left h' (sq_nonneg (1-q))]
  exact (pow_le_pow_left₀ (sub_nonneg.mpr hu) h1 2).trans
    (show (a-b)^2 ≤ 18*(1-q)^2 + 2*b^2 by linarith only [sq_nonneg (a+b),h2])

private theorem pull_mean {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {η : Measure X} {ρ : Measure Y} {f : X → Y}
    (hm : MeasurePreserving f η ρ) {k : Y → ℝ} (hk : Measurable k) :
    (∫ x, k (f x) ∂η) = ∫ y, k y ∂ρ := by
  rw [← integral_map hm.measurable.aemeasurable hk.aestronglyMeasurable,hm.map_eq]

private theorem pair_difference
    (hlaw : LatitudePairLaw ν m q π) (hq : 1/2 ≤ q) (hq' : q ≤ 1)
    {h : TangentDirections p → ℝ} {g : TangentDirections p → E}
    (mh : Measurable h) (mg : Measurable g)
    (hg : ∀ u, ‖g u‖ ≤ 3) (hb : ∀ u, |h u| ≤ 3)
    (he : ∀ u, h u = ⟪(u:E),g u⟫_ℝ)
    (hs : ∀ u v : TangentDirections p, ⟪(v:E),g u⟫_ℝ ≤ h v) :
    (∫ u, h u ^ 2 ∂ν) + (∫ u, h u ^ 2 ∂ν) - 2 * (∫ uv, h uv.1 * h uv.2 ∂π) ≤
      36*(1-q)^2 + 4*(9*(1-q^2)/(m-1)) := by
  let D (uv : TangentDirections p × TangentDirections p) :=
    ⟪(uv.2:E) - q • (uv.1:E),g uv.1⟫_ℝ^2
  have md : Measurable D := by unfold D; fun_prop
  have id : Integrable D π := by
    refine Integrable.of_bound md.aestronglyMeasurable (6^2) (Eventually.of_forall fun uv => ?_)
    have hu : ‖(uv.2:E) - q • (uv.1:E)‖ ≤ 2 := by
      apply (norm_sub_le _ _).trans
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by linarith : 0 ≤ q),
        uv.1.property.1,uv.2.property.1,mul_one]
      linarith
    unfold D
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ _
    rw [← Real.norm_eq_abs]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      ((mul_le_mul hu (hg _) (norm_nonneg _) (by norm_num)).trans_eq (by norm_num))
  have id' : Integrable (fun uv => D uv.swap) π := hlaw.swap.integrable_comp_of_integrable id
  have ic : Integrable (fun uv => h uv.1 * h uv.2) π := by
    refine Integrable.of_bound (by fun_prop) 9 (Eventually.of_forall fun uv => ?_)
    change ‖h uv.1 * h uv.2‖ ≤ _
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hb _) (hb _) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hi : Integrable (fun u => h u^2) ν := by
    refine Integrable.of_bound (by fun_prop) 9 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb u) 2).trans_eq (by norm_num)
  have hsec : MeasurePreserving Prod.snd π ν := hlaw.first.comp hlaw.swap
  have i1 : Integrable (fun uv => h uv.1 ^ 2) π := hlaw.first.integrable_comp_of_integrable hi
  have i2 : Integrable (fun uv => h uv.2 ^ 2) π := hsec.integrable_comp_of_integrable hi
  have hp (uv : TangentDirections p × TangentDirections p) :
      h uv.1 ^ 2 + h uv.2 ^ 2 - 2 * (h uv.1 * h uv.2) ≤
        36*(1-q)^2 + 2*D uv + 2*D uv.swap := by
    rcases uv with ⟨u,v⟩
    change h u^2 + h v^2 - 2*(h u*h v) ≤ 36*(1-q)^2 + 2*D (u,v) + 2*D (v,u)
    have hh (u v : TangentDirections p) (h' : h v ≤ h u) :
        (h u - h v)^2 ≤ 18*(1-q)^2 + 2*D (u,v) := support_step hb he hs _ _ h'
    have hd (u v : TangentDirections p) : 0 ≤ D (u,v) := sq_nonneg _
    rcases le_total (h v) (h u) with hv | hu
    · linarith only [hh _ _ hv,hd v u,sq_nonneg (1-q)]
    · linarith only [hh _ _ hu,hd u v,sq_nonneg (1-q)]
  have mh2 : Measurable (fun u => h u^2) := by fun_prop
  have h := integral_mono ((i1.fun_add i2).sub' (ic.const_mul 2))
    (((integrable_const (36*(1-q)^2)).fun_add (id.const_mul 2)).fun_add (id'.const_mul 2)) hp
  rw [integral_sub (i1.fun_add i2) (ic.const_mul _),integral_add i1 i2,integral_const_mul,
    integral_add ((integrable_const _).fun_add (id.const_mul _)) (id'.const_mul _),
    integral_add (integrable_const _) (id.const_mul _),integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_const_mul,pull_mean hlaw.first mh2,
    pull_mean hsec mh2,pull_mean hlaw.swap md] at h
  have hd : (∫ uv, D uv ∂π) ≤ 9*(1-q^2)/(m-1) := hlaw.transverse g mg hg
  linarith only [h,hd]

/-- The variance estimate uses the same harmonic expansion as the
balanced mean, at a short positive step. No differentiability of the
support function is required. -/
theorem HasLatitudeSpectrum.variance {d : ℕ} {L : ℝ}
    (hs : HasLatitudeSpectrum ν (↑(d-1) : ℝ))
    (hm : 13 ≤ (↑(d-1) : ℝ)) (hL : 72 ≤ L) : LatitudeVariance ν d L := by
  intro k hk sel
  obtain ⟨f,mf,hf,he,hf'⟩ := sel
  let h (u : TangentDirections p) := k (u:E)
  let g (u : TangentDirections p) := f (u:E)
  let a (u : TangentDirections p) := h u • (p:E)
  have mh : Measurable h := hk.continuous.measurable.comp measurable_subtype_coe
  have mg : Measurable g := mf.comp measurable_subtype_coe
  have hg (u) : ‖g u‖ ≤ 3 := hf _
  have heq (u : TangentDirections p) : h u = ⟪(u:E),g u⟫_ℝ := he _
  have hb (u) : |h u| ≤ 3 := by
    rw [heq,← Real.norm_eq_abs]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (by rw [u.property.1,one_mul]; exact hg u)
  have ha (u) : ‖a u‖ = |h u| := by
    unfold a
    rw [norm_smul,p.property,mul_one,Real.norm_eq_abs]
  let m := (↑(d-1) : ℝ)
  let q := 1-1/m
  have hm₀ : 0 < m := by unfold m; linarith
  have hq : 1/2 ≤ q := by
    unfold q
    have h' : 1/m ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by unfold m; linarith)
    linarith
  have hq' : q ≤ 1 := sub_le_self _ (by positivity)
  obtain ⟨b,T,π,prob,hlaw,bb,bS,b0,_,_,hR⟩ :=
    hs a (mh.smul measurable_const) (fun u => (ha u).le.trans (hb u))
      (-q) ⟨by linarith, by linarith⟩
  rw [neg_neg] at hlaw
  let μ := ∫ u, h u ∂ν
  have h0 : b 0 = μ^2 := by
    rw [b0]
    unfold a
    rw [integral_smul_const,norm_smul,p.property,mul_one,Real.norm_eq_abs,sq_abs]
  have hc (u v) : ⟪a u,a v⟫_ℝ = h u * h v := by
    unfold a
    rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,p.property]
    ring
  simp_rw [hc] at hR
  simp_rw [ha,sq_abs] at bS
  have hdiff := pair_difference hlaw hq hq' mh mg hg hb heq (fun _ _ => hf' _ _)
  have hbound := variance_scale hm (show q = 1-1/m from rfl)
    (gap_sum hm hq hq' bb h0 bS hR) hdiff
  have hi : Integrable h ν := Integrable.of_bound mh.aestronglyMeasurable 3
    (Eventually.of_forall fun u => by rw [Real.norm_eq_abs]; exact hb u)
  have hi' : Integrable (fun u => h u^2) ν := by
    refine Integrable.of_bound (by fun_prop) 9 (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (hb u) 2).trans_eq (by norm_num)
  change (∫ u, (h u-μ)^2 ∂ν) ≤ L/m
  apply le_trans _ (div_le_div_of_nonneg_right hL hm₀.le)
  apply le_trans _ hbound
  have he' (u) : (h u-μ)^2 = h u^2 - 2*μ*h u + μ^2 := by ring
  simp_rw [he']
  rw [integral_add (hi'.sub' (hi.const_mul _)) (integrable_const _),
    integral_sub hi' (hi.const_mul _), integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold μ
  exact le_of_eq (by ring)

/-- The expansion on the tangent spheres needed in dimension d. -/
def LatitudeExpansion (d : ℕ) : Prop :=
  ∀ hd : 2 ≤ d,
    letI : NeZero d := ⟨by omega⟩
    ∀ p : Directions (EuclideanSpace ℝ (Fin d)),
      HasLatitudeSpectrum (fiberLaw p (by simp) hd) (↑(d-1) : ℝ)

/-- The variance and balanced spectral estimates come from two applications
of the same expansion. The contact-dependent sampling law is separate. -/
theorem latitude_hypotheses_of_spectrum
    (hs : ∀ᶠ d in atTop, LatitudeExpansion d) (hf : HasLatitudeSamplers) :
    ∀ᶠ d in atTop, LatitudeHypotheses d 72 := by
  have he : Tendsto (fun d : ℕ => retentionTolerance (d-1)) atTop (nhds 0) :=
    retentionTolerance_tendsto.comp (tendsto_sub_atTop_nat 1)
  filter_upwards [hs,eventually_ge_atTop 14,
    he.eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 0.0000001))]
    with d hspec hd hε
  have hd' : 5 ≤ d := by omega
  have hm : 13 ≤ (↑(d-1) : ℝ) := by exact_mod_cast (show 13 ≤ d-1 by omega)
  have hc := (latitude_dimension hd' rfl hε.le).2.2.1
  have hc' : latitudeCosine d ≤ 1/2 := by
    unfold latitudeCosine
    nlinarith [show 0 ≤ 1/(d:ℝ) by positivity]
  intro hd₂
  let : NeZero d := ⟨by omega⟩
  intro A hA hn hu hp p
  have h := hspec hd₂ p
  refine ⟨h.variance hm le_rfl,?_,fun z g hb => hf d hd' A p z g hA hn hu hp hc hb⟩
  intro a z ma ha hz
  exact h.latitude_bound hm hc hc' ma (fun u => hu _ (ha u))
    (fun u v => hp _ (ha u) _ (ha v)) hz

end BorsukParity
