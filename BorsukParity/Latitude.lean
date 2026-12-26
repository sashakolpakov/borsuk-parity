module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

namespace BorsukParity

/-! The scalar part of the change of latitude. All decimals are exact.
We compare two values of P in μ by factoring their difference, then
compare the quartic in y with the line through its endpoint values. -/

local notation "κ" => (0.093 : ℝ)
local notation "τ" => (0.773 : ℝ)
local notation "β" => (κ ^ 2 / (1 - τ ^ 2))
local notation "M" => (0.643595 : ℝ)
local notation "A" => (1.27 : ℝ)
local notation "B" => (1.415 : ℝ)
local notation "C" => (1.18468 : ℝ)

/-- The small-μ case and the upper endpoints used in the latitude estimate. -/
theorem latitude_constants :
    Real.sqrt (1 + 0.635 ^ 2) < C ∧ Real.sqrt (Real.sqrt 2 - 1) < M ∧
    Real.sqrt 2 < B ∧ κ * B < 1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num), sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

def latitudeH (μ y : ℝ) : ℝ := μ + κ * (1 - μ * y)

def latitudeD (μ y : ℝ) : ℝ := 1 + 2 * κ * τ * μ + κ ^ 2 * (y ^ 2 - 1)

noncomputable def latitudeG (μ y : ℝ) : ℝ := 1 + β * (y ^ 2 - 1 - μ ^ 2)

noncomputable def latitudeP (μ y : ℝ) : ℝ :=
  (C ^ 2 - latitudeG μ y) * latitudeD μ y - latitudeG μ y * latitudeH μ y ^ 2

/-- The per-contact support estimate. We bound the minimum by a weighted
average with weights 1 - κ y and κ y. Equality occurs at b = 2 μ. -/
theorem latitude_support {μ y : ℝ} (b : ℝ) (ha : A ≤ y) (hb : y ≤ B) :
    min μ (b / 2) - κ * (y * b / 2 - 1) ≤ latitudeH μ y := by
  have hlo : 0 ≤ κ * y := by linarith only [ha]
  have hhi : 0 ≤ 1 - κ * y := by linarith only [hb]
  unfold latitudeH
  linarith only [mul_le_mul_of_nonneg_left (min_le_left μ (b / 2)) hhi,
    mul_le_mul_of_nonneg_left (min_le_right μ (b / 2)) hlo]

/-- For exact limiting parameters the two sampling targets have the indicated
denominator gap and density factor, respectively. -/
theorem latitude_sampling {μ y ℓ : ℝ} (hℓ : ℓ ^ 2 = y ^ 2 - 1 - μ ^ 2) :
    latitudeD μ y - (-τ - κ * μ) ^ 2 = 1 - τ ^ 2 + κ ^ 2 * ℓ ^ 2 ∧
    1 - (-κ * ℓ / Real.sqrt (1 - τ ^ 2 + κ ^ 2 * ℓ ^ 2)) ^ 2 = (latitudeG μ y)⁻¹ := by
  constructor
  · unfold latitudeD
    rw [hℓ]
    ring
  · have hpos : 0 < 1 - τ ^ 2 + κ ^ 2 * ℓ ^ 2 :=
      add_pos_of_pos_of_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
    have hg : latitudeG μ y = (1 - τ ^ 2 + κ ^ 2 * ℓ ^ 2) / (1 - τ ^ 2) := by
      unfold latitudeG
      rw [hℓ]
      norm_num
      ring
    rw [div_pow, Real.sq_sqrt hpos.le, hg, inv_div]
    conv_lhs =>
      lhs
      rw [← div_self hpos.ne']
    rw [← sub_div]
    congr 1
    ring

private theorem latitude_ranges {μ y : ℝ}
    (hμ : 0.635 ≤ μ) (hM : μ ≤ M) (ha : A ≤ y) (hb : y ≤ B) :
    0.6 < latitudeH μ y ∧ latitudeH μ y < 0.7 ∧
    1 < latitudeD μ y ∧ latitudeD μ y < 1.2 ∧ 1 < latitudeG μ y := by
  have hμ' : 0 ≤ μ := le_trans (by norm_num) hμ
  have hy : 0 ≤ y := le_trans (by norm_num) ha
  have hya := pow_le_pow_left₀ (by norm_num) ha 2
  have hyb := pow_le_pow_left₀ hy hb 2
  unfold latitudeH latitudeD latitudeG
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · linarith only [hμ, mul_le_mul hM hb hy (by norm_num)]
  · linarith only [hM, mul_le_mul hμ ha (by norm_num) hμ']
  · linarith only [hμ, hya]
  · linarith only [hM, hyb]
  · norm_num
    linarith only [hya, pow_le_pow_left₀ hμ' hM 2]

private theorem latitude_compare {μ y : ℝ}
    (hμ : 0.635 ≤ μ) (hM : μ ≤ M) (ha : A ≤ y) (hb : y ≤ B) :
    latitudeP M y ≤ latitudeP μ y := by
  obtain ⟨hl, hu, _, hd, _⟩ := latitude_ranges hμ hM ha hb
  obtain ⟨hl', _, _, _, hg⟩ := latitude_ranges (by norm_num) (le_refl M) ha hb
  have hmain : 1 * (1 - κ * B) * (0.6 + 0.6) ≤
      latitudeG M y * (1 - κ * y) * (latitudeH μ y + latitudeH M y) := by
    have hky : 0 ≤ 1 - κ * y := by linarith only [hb]
    gcongr
  have herr : β * (M + μ) * (latitudeD μ y + latitudeH μ y ^ 2) ≤
      β * (M + M) * (1.2 + 0.7 ^ 2) := by
    have hpos : 0 ≤ latitudeH μ y := by linarith only [hl]
    have hβ : 0 ≤ β := by norm_num
    gcongr
  have hsign : 0 ≤ latitudeG M y * (1 - κ * y) * (latitudeH μ y + latitudeH M y) -
      2 * κ * τ * (C ^ 2 - latitudeG M y) -
      β * (M + μ) * (latitudeD μ y + latitudeH μ y ^ 2) := by
    norm_num at herr hmain ⊢
    linarith only [hg, hmain, herr]
  apply sub_nonneg.mp
  convert mul_nonneg (sub_nonneg.mpr hM) hsign using 1
  unfold latitudeP latitudeD latitudeH latitudeG
  ring

/-- Endpoint values of the cleared polynomial on the upper μ edge. -/
theorem latitude_endpoints :
    0.00002366 < latitudeP M A ∧ latitudeP M A < 0.00002367 ∧
    0.00003861 < latitudeP M B ∧ latitudeP M B < 0.00003862 := by
  norm_num [latitudeP, latitudeG, latitudeH, latitudeD]

private theorem latitude_chord {y : ℝ} (ha : A ≤ y) (hb : y ≤ B) :
    latitudeP M A ≤ latitudeP M y := by
  -- D + H² = u y² - v y + w, and G = r + β y² on this edge.
  let u := κ ^ 2 * (1 + M ^ 2)
  let v := 2 * κ * M * (M + κ)
  let w := 1 + 2 * κ * τ * M - κ ^ 2 + (M + κ) ^ 2
  let r := 1 - β * (1 + M ^ 2)
  let Q := β * (u * (y ^ 2 + (A + B) * y + A ^ 2 + A * B + B ^ 2) -
    v * (y + A + B) + w) + r * u - C ^ 2 * κ ^ 2
  have hQ : 0 ≤ Q := by
    dsimp only [Q, u, v, w, r]
    norm_num
    linarith only [sq_nonneg y, hb]
  have hline : latitudeP M y = latitudeP M A +
      (y - A) * ((latitudeP M B - latitudeP M A) / (B - A)) +
      (y - A) * (B - y) * Q := by
    dsimp only [Q, u, v, w, r, latitudeP, latitudeG, latitudeH, latitudeD]
    norm_num
    ring
  obtain ⟨_, hu, hl, _⟩ := latitude_endpoints
  have hdiff : 0 ≤ latitudeP M B - latitudeP M A := by linarith only [hu, hl]
  rw [hline]
  exact le_add_of_le_of_nonneg
    (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr ha) (div_nonneg hdiff (by norm_num))))
    (mul_nonneg (mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)) hQ)

/-- Uniform positive lower bound after clearing the latitude denominator. -/
theorem latitude_margin {μ y : ℝ}
    (hμ : 0.635 ≤ μ) (hM : μ ≤ M) (ha : A ≤ y) (hb : y ≤ B) :
    0.00002366 < latitudeP μ y :=
  latitude_endpoints.1.trans_le ((latitude_chord ha hb).trans (latitude_compare hμ hM ha hb))

/-- The final latitude inequality throughout the closed rectangle. -/
theorem latitude_bound {μ y : ℝ}
    (hμ : 0.635 ≤ μ) (hM : μ ≤ M) (ha : A ≤ y) (hb : y ≤ B) :
    latitudeG μ y * (1 + latitudeH μ y ^ 2 / latitudeD μ y) < C ^ 2 := by
  have hd : 0 < latitudeD μ y := zero_lt_one.trans (latitude_ranges hμ hM ha hb).2.2.1
  have hp := latitude_margin hμ hM ha hb
  unfold latitudeP at hp
  rw [mul_add, mul_one, ← mul_div_assoc, ← lt_sub_iff_add_lt', div_lt_iff₀ hd]
  linarith only [hp]

end BorsukParity
