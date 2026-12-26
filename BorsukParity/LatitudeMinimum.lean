module

public import BorsukParity.LatitudeSpectrum

@[expose] public section

/-! The lower spectral bound used for variation of the chord field in §10.
The constant term has eigenvalue one, and degree one realizes −t.
Every higher degree is bounded in absolute value by the second moment
of the complex base in the integral representation. -/

open MeasureTheory Filter
open scoped InnerProductSpace

namespace BorsukParity
open SphereLaw

variable {m t : ℝ}

theorem latitude_minimum (hm : 13 ≤ m) (ht : 0 < t) (hs : 1/3 ≤ t^2) (hs' : t^2 ≤ 2/5)
    (j : ℕ) : -t ≤ latitudeEigen m t j := by
  have hd : 2 ≤ m-1 := by linarith
  have := coord_probability hd
  by_cases hz : j = 0
  · simp only [hz,latitudeEigen,pow_zero,Complex.one_re,integral_const,probReal_univ,one_smul]
    linarith
  by_cases hj : j = 1
  · simp [hj,latitudeEigen,balancedEigenBase]
  have hsq : t^2 ≤ 1 := by linarith
  have hY := coord_integrable hd
  have hi := (integrable_const (μ := coordLaw (m-1)) (t^2)).fun_add (hY.const_mul (1-t^2))
  have hle (y : ℝ) (hy : y^2 ≤ 1) : ‖(balancedEigenBase t y ^ j).re‖ ≤
      t^2 + (1-t^2)*y^2 := by
    have he : ‖balancedEigenBase t y‖^2 = t^2 + (1-t^2)*y^2 := by
      rw [balancedEigenBase,Complex.norm_add_mul_I,Real.sq_sqrt (by positivity),
        neg_sq,mul_pow,Real.sq_sqrt (sub_nonneg.mpr hsq)]
    have hn : ‖balancedEigenBase t y‖ ≤ 1 := by
      apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
      rw [he]
      linarith only [mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hsq)]
    rw [Real.norm_eq_abs]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_pow,← he]
    exact pow_le_pow_of_le_one (norm_nonneg _) hn (by omega)
  unfold latitudeEigen
  apply (abs_le.mp (show |∫ y, (balancedEigenBase t y ^ j).re ∂coordLaw (m-1)| ≤ t from ?_)).1
  rw [← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le hi ((coord_ae _).mono hle)).trans
  rw [integral_add (integrable_const _) (hY.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,coord_second hd]
  have h : 1/(m-1) ≤ 1/12 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht' : 1/2 ≤ t := (sq_le_sq₀ (by norm_num) ht.le).mp (by linarith)
  linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hsq),ht',hs']

variable {Ω G : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
  [FiniteDimensional ℝ G] {ν : Measure Ω} [IsProbabilityMeasure ν]
  {π : Measure (Ω × Ω)} [IsProbabilityMeasure π]

/-- The lower spectral bound controls the mean squared displacement of a
field taking values in an arbitrary closed ball. -/
theorem field_displacement (hm : 13 ≤ m) (ht : 0 < t) (hs : 1/3 ≤ t^2) (hs' : t^2 ≤ 2/5)
    (h₁ : MeasurePreserving Prod.fst π ν) (h₂ : MeasurePreserving Prod.snd π ν)
    {x : Ω → G} {v : G} {r : ℝ} (hx : ∀ u, dist (x u) v ≤ r) (mx : Measurable x)
    {b : ℕ → ℝ} (hb : ∀ j, 0 ≤ b j) (hn : HasSum b (∫ u, ‖x u-v‖^2 ∂ν))
    (hR : HasSum (fun j => latitudeEigen m t j * b j)
      (∫ uv, ⟪x uv.1-v,x uv.2-v⟫_ℝ ∂π)) :
    (∫ uv, dist (x uv.1) (x uv.2)^2 ∂π) ≤ 2*(1+t)*r^2 := by
  have hcov := hasSum_le (fun j =>
    mul_le_mul_of_nonneg_right (latitude_minimum hm ht hs hs' j) (hb j)) (hn.mul_left (-t)) hR
  have hx' (u) : ‖x u - v‖ ≤ r := (dist_eq_norm (x u) v) ▸ hx u
  have hl (u) : ‖x u-v‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) (hx' u) 2
  have mf : Measurable (fun u => ‖x u-v‖^2) := by fun_prop
  have hi : Integrable (fun u => ‖x u-v‖^2) ν := by
    refine Integrable.of_bound mf.aestronglyMeasurable (r^2) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hl u
  have hi₁ : Integrable (fun uv => ‖x uv.1-v‖^2) π := h₁.integrable_comp_of_integrable hi
  have hi₂ : Integrable (fun uv => ‖x uv.2-v‖^2) π := h₂.integrable_comp_of_integrable hi
  have hi₃ : Integrable (fun uv => ⟪x uv.1-v,x uv.2-v⟫_ℝ) π := by
    refine Integrable.of_bound (by fun_prop) (r^2) (Eventually.of_forall fun uv => ?_)
    rw [sq]
    exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans (mul_le_mul (hx' _) (hx' _)
      (norm_nonneg _) ((norm_nonneg _).trans (hx' uv.1)))
  have hmean := integral_mono hi (integrable_const (r^2)) hl
  rw [integral_const,probReal_univ,one_smul] at hmean
  have pull (f : Ω × Ω → Ω) (h : MeasurePreserving f π ν) :
      (∫ uv, ‖x (f uv)-v‖^2 ∂π) = ∫ u, ‖x u-v‖^2 ∂ν := by
    rw [← integral_map h.measurable.aemeasurable mf.aestronglyMeasurable,h.map_eq]
  have hp (u w) : dist (x u) (x w)^2 =
      ‖x u-v‖^2 + ‖x w-v‖^2 - 2 * ⟪x u-v,x w-v⟫_ℝ := by
    rw [add_sub_right_comm,← norm_sub_sq_real,sub_sub_sub_cancel_right,dist_eq_norm]
  simp_rw [hp]
  rw [integral_sub (hi₁.fun_add hi₂) (hi₃.const_mul _),integral_add hi₁ hi₂,integral_const_mul,
    pull _ h₁,pull _ h₂]
  linarith only [hcov, mul_le_mul_of_nonneg_left hmean (by positivity : 0 ≤ 1+t)]

end BorsukParity
