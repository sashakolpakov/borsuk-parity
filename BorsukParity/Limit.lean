module

public import BorsukParity.LargeCovers

@[expose] public section

/-! Last column of Table 3. The printed slopes have strict slack.
We can fix a small positive radius before letting the multiplicity
grow, so the cost of rounding the pattern masses is constant in s. -/

open Set Metric Bornology MeasureTheory Filter

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (Directions E)} [IsProbabilityMeasure μ]

/-- For any slope strictly larger than the reciprocal success
probability, all sufficiently large multiplicities meet the linear
bound, uniformly over bounded sets. -/
theorem eventual_multicover {r p L : ℝ} (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1)
    (hpolar : SinglePatchBound μ r p) (hL : 1 < L*p) :
    ∀ᶠ s : ℕ in atTop, ∀ X : Set E, IsBounded X → 0 < diam X →
      StrictMultiCover X s ⌊L*s⌋₊ := by
  let B : ℕ := 2^⌊(1 + 2/r)^Module.finrank ℝ E⌋₊
  have hgap : 0 < L - 1/p := sub_pos.mpr ((div_lt_iff₀ hp).mpr hL)
  obtain ⟨N, hN⟩ := exists_nat_gt (((B:ℝ)+1)/(L - 1/p))
  filter_upwards [eventually_ge_atTop N] with s hs X hb hpos
  have hu := (div_lt_iff₀ hgap).mp (hN.trans_le (Nat.cast_le.mpr hs))
  have h : ⌈(s:ℝ)/p⌉₊ + B ≤ ⌊L*s⌋₊ := by
    apply Nat.le_floor
    rw [Nat.cast_add]
    have hceil := Nat.ceil_lt_add_one (show 0 ≤ (s:ℝ)/p by positivity)
    have he : (s:ℝ)/p = s*(1/p) := by ring
    linarith only [hu, hceil, he]
  exact (coverBelow_diam.mpr (multicover_of_polar hr hp hp' hpolar s hb hpos)).pad hpos h

namespace TrialData

structure LimitRow where
  d : ℕ
  success : ℕ
  slope : ℕ
deriving DecidableEq

def limitRows : List LimitRow := [
  ⟨14, 1974867766632250833587444841837753648363510874124, 50637⟩,
  ⟨15, 1606215277384532084114112969935369006217751568791, 62259⟩,
  ⟨16, 1308068846524116643083418579714288595932548969248, 76449⟩,
  ⟨17, 1066455689141895277467798834925602124101680928242, 93769⟩,
  ⟨18, 870320552299297064560011003218990409927824357153, 114901⟩,
  ⟨19, 710863705713653408073241168601179680939807526595, 140674⟩,
  ⟨20, 581058687520713720387936371186366330562084486345, 172100⟩,
  ⟨21, 475271949267554517408121869476601481448070840215, 210406⟩,
  ⟨22, 388976135395065388027023977038397594631641380498, 257086⟩,
  ⟨23, 318516282949030409538098257555397432969963452772, 313956⟩,
  ⟨24, 260941848223480999614209054506764414070158892250, 383228⟩]

theorem limits_valid : ∀ a ∈ limitRows,
    0 < a.success ∧ a.success ≤ 10^50 ∧ 1000*10^50 < a.slope*a.success := by
  decide +kernel

/-- The slopes are in thousandths. The success numerators, rounded
down, are computed at the fixed radius 10⁻¹². -/
theorem table_limit (a : LimitRow) (ha : a ∈ limitRows) (_hd : Module.finrank ℝ E = a.d)
    (hpolar : SinglePatchBound μ (1/10^12) (a.success/10^50)) :
    ∀ᶠ s : ℕ in atTop, ∀ X : Set E, IsBounded X → 0 < diam X →
      StrictMultiCover X s ⌊(a.slope/1000:ℝ)*s⌋₊ := by
  obtain ⟨hp, hp', hL⟩ := limits_valid a ha
  refine eventual_multicover (by norm_num) (by positivity) ?_ hpolar ?_
  · rw [div_le_iff₀ (by norm_num), one_mul]
    exact_mod_cast hp'
  · rw [div_mul_div_comm, lt_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hL

end TrialData
end BorsukParity
