module

public import BorsukParity.AdaptiveTable
public import BorsukParity.AdaptiveProbability
public import BorsukParity.SupportBound
public import BorsukParity.SphericalBounds
public import BorsukParity.Illumination
public import BorsukParity.Isodiametric

@[expose] public section

/-! The partition, multiplicity, illumination and limiting rows of Tables 2–3.
Each probability estimate is matched to the exact integers used in the
counting argument. The six largest dimensions use the balanced estimate. -/

open Set Metric Bornology MeasureTheory Filter BorsukFormal

namespace BorsukParity
open SphereLaw

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]

namespace Adaptive

private theorem radius (n : ℕ) : val (n*10^4*10^12) = (n:ℝ)/10^8 := by
  unfold val scale
  push_cast
  ring

private theorem averaging {v : Params} (hv : Geometry v) (hd : Module.finrank ℝ E = v.d) :
    ∀ p : Directions E, HasSupportAveraging (fiberLaw p hd (by have := hv.hd; omega))
      (↑(v.d-1):ℝ) (val v.t) :=
  support_averaging hd hv.hd hv.ht hv.hl hv.hu hv.hquart

theorem paired {a : TrialData.Row} (hd : Module.finrank ℝ E = a.d)
    (h : found a.d (a.radius*10^4) a.success false = true) :
    PairedPatchBound (uniform (E := E)) a.radiusReal a.successReal := by
  obtain ⟨v,⟨hv,hz⟩,hd',hr,hp,_⟩ := lookup h
  have dim := hd.trans hd'.symm
  have prob := paired_probability (geometry hv) dim hz (averaging (geometry hv) dim)
  rw [Params.r,hr,radius,hp] at prob
  exact prob

theorem single {d r p : ℕ} (hd : Module.finrank ℝ E = d)
    (h : found d r p true = true) :
    BallPatchBound (uniform (E := E)) (val (r*10^12)) ((p:ℝ)/(2*10^50)) := by
  obtain ⟨v,⟨hv,hz⟩,hd',hr,hp,hM⟩ := lookup h
  have dim := hd.trans hd'.symm
  have prob := single_probability (geometry hv) dim hz (averaging (geometry hv) dim)
    (val_mono (hM rfl))
  rwa [Params.r,hr,hp] at prob

theorem light {a : TrialData.LightRow} (ha : a ∈ TrialData.lightRows)
    (hd : Module.finrank ℝ E = a.d) :
    BallPatchBound (uniform (E := E)) a.r a.p := by
  have prob := single hd (lights a ha)
  rw [radius] at prob
  exact prob

end Adaptive

namespace TrialData

variable [SecondCountableTopology E] {X : Set E}

/-- All 24 partition bounds for positive-diameter bounded sets. -/
theorem partition_all (a : Row) (ha : a ∈ rows) (hd : Module.finrank ℝ E = a.d)
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X a.pieces := by
  rcases lt_or_ge a.d 40 with h | h
  · exact table_partition_uniform_polar a ha hd (Adaptive.paired hd (Adaptive.partitions a ha h))
      hb hpos
  exact balanced_partition a ha h hd hb hpos

/-- The four finite multiplicities in each of dimensions 14 through 24. -/
theorem multicover_all (a : Multiple) (ha : a ∈ multiRows)
    (hd : Module.finrank ℝ E = a.row.d)
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictMultiCover X a.s a.row.pieces :=
  table_multicover_uniform_polar a ha hd (Adaptive.paired hd (Adaptive.multiples a ha)) hb hpos

/-- The illumination numbers in Table 3 for compact convex bodies of constant width. -/
theorem illumination_all (a : LightRow) (ha : a ∈ lightRows) (hd : Module.finrank ℝ E = a.d)
    (hX : IsCompact X) (hcv : Convex ℝ X) (hw : HasConstantWidth X) (hpos : 0 < diam X) :
    ∃ w : Fin a.lights → Directions E,
      ∀ x ∈ frontier X, ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • (w i : E) ∈ interior X :=
  table_illumination a ha hd (euclidean_isodiametric (volume : Measure E))
    (Adaptive.light ha hd) hX hcv hw hpos

omit [SecondCountableTopology E] in
/-- All eleven limiting slopes, in units of one thousandth. -/
theorem limit_all (a : LimitRow) (ha : a ∈ limitRows) (hd : Module.finrank ℝ E = a.d) :
    ∀ᶠ s : ℕ in atTop, ∀ X : Set E, IsBounded X → 0 < diam X →
      StrictMultiCover X s ⌊(a.slope/1000:ℝ)*s⌋₊ := by
  have prob := Adaptive.single hd (Adaptive.limits a ha)
  rw [show Adaptive.val (1*10^12) = 1/10^12 by norm_num [Adaptive.val,Adaptive.scale],
    Nat.cast_mul,Nat.cast_ofNat,show 2*(a.success:ℝ)/(2*10^50) = a.success/10^50 by ring] at prob
  exact table_limit a ha hd prob

end TrialData
end BorsukParity
