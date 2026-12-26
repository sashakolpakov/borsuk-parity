module

public import BorsukParity.Asymptotic
public import BorsukParity.Extension
public import BorsukParity.Frequency

@[expose] public section

/-! Large multiplicity in §13. A finite net gives finitely many success
events. Sampling their membership patterns costs a fixed additive term
independent of the required multiplicity. -/

open Set Metric MeasureTheory Bornology
open scoped Pointwise

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {s n : ℕ}

/-- Normalize by the diameter and transfer every chosen label back. -/
theorem multicover_of_normalized [ProperSpace E]
    (h : ∀ K : Set E, IsCompact K → diam K = 1 → CoverBelow K 1 s n)
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictMultiCover X s n := by
  let D := diam X
  have hD : 0 < D := hpos
  let K := D⁻¹ • closure X
  have hK : IsCompact K := hb.isCompact_closure.smul _
  have hd : diam K = 1 := by
    unfold K
    rw [diam_smul₀, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hD), diam_closure]
    exact inv_mul_cancel₀ hD.ne'
  obtain ⟨C, hC, hc⟩ := h K hK hd
  refine coverBelow_diam.mp ((coverBelow_closure_iff hb).mp
    ⟨fun i => D • C i, fun i => ⟨?_, ?_⟩, ?_⟩)
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨x, hx, rfl⟩ := (hC i).1 hy
    change D • D⁻¹ • x ∈ closure X
    rwa [smul_inv_smul₀ hD.ne']
  · rw [diam_smul₀, Real.norm_eq_abs, abs_of_pos hD]
    exact (mul_lt_mul_of_pos_left (hC i).2 hD).trans_eq (mul_one D)
  · intro x hx
    obtain ⟨e, he⟩ := hc (D⁻¹ • x) ⟨x, hx, rfl⟩
    exact ⟨e, fun j => ⟨_, he j, smul_inv_smul₀ hD.ne' x⟩⟩

/-- Shrink all selected classes at once, keeping at least s distinct
labels at each point. Compactness gives strict diameter bounds. -/
theorem multicover_of_full_selection (hX : IsCompact X) (hpos : 0 < diam X)
    {w : Fin n → Directions E}
    (h : ∀ x ∈ X, ∃ e : Fin s ↪ Fin n, ∀ j, x ∈ selected X (w (e j))) :
    StrictMultiCover X s n := by
  obtain ⟨C, hC, hc⟩ := compact_multishrink hX (fun i => isOpen_selected hX (w i)) h
  refine ⟨C, fun i => ⟨(hC i).2.trans inter_subset_left, ?_⟩, hc⟩
  apply diam_lt_of_compact (hC i).1 hpos
  intro x hx y hy
  obtain ⟨hx₁, hx₂⟩ := (hC i).2 hx
  obtain ⟨hy₁, hy₂⟩ := (hC i).2 hy
  exact (dist_le_diam_of_mem hX.isBounded hx₁ hy₁).lt_of_ne
    (selected_no_pair (w := (w i : E)) ⟨hx₂, hx₁⟩ ⟨hy₂, hy₁⟩)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure (Directions E)} [IsProbabilityMeasure μ] {r p : ℝ}

/-- A uniform lower bound for patch polar probabilities gives an s-fold
cover with leading coefficient 1/p. The additive term depends only on
the dimension and patch radius, not on the set or the multiplicity. -/
theorem multicover_of_polar
    (hr : 0 < r) (hp : 0 < p) (hp' : p ≤ 1) (hpolar : SinglePatchBound μ r p) (s : ℕ)
    (hb : IsBounded X) (hpos : 0 < diam X) :
    StrictMultiCover X s (⌈(s:ℝ)/p⌉₊ + 2^⌊(1 + 2/r)^Module.finrank ℝ E⌋₊) := by
  refine multicover_of_normalized ?_ hb hpos
  intro K hK hd
  obtain ⟨m, hm, z, _, hnet⟩ := unit_diameter_net hK hd hr
  let A (j : Fin m) := ballContacts K (z j) r
  have hA (j : Fin m) : IsCompact (A j) := compact_ballContacts hK _ _
  have hsuccess (j : Fin m) : p ≤ μ.real (positivePolar (A j)) := by
    rcases (A j).eq_empty_or_nonempty with he | hne
    · simpa [he, positivePolar] using hp'
    refine hpolar _ (hA j) hne ?_ (ballContacts_dist hK hd _ _)
    rintro _ ⟨⟨x,y⟩, ⟨_, hxy⟩, rfl⟩
    exact (dist_eq_norm x y).symm.trans hxy
  obtain ⟨w, hw⟩ := frequent_sample (fun j => positivePolar (A j))
    (fun j => (isOpen_positivePolar (hA j)).measurableSet) hp hsuccess s
  have hsel (x) (hx : x ∈ K) :
      ∃ e : Fin s ↪ Fin (⌈(s:ℝ)/p⌉₊ + 2^m), ∀ i, x ∈ selected K (w (e i)) := by
    obtain ⟨j, hj⟩ := hnet x hx
    obtain ⟨e, he⟩ := hw j
    refine ⟨e, fun i y hy hxy => he i (x-y) ?_⟩
    exact ⟨(x,y), ⟨⟨⟨hx, mem_closedBall.mpr hj⟩, hy⟩, hxy.trans hd⟩, rfl⟩
  have hcov := coverBelow_diam.mpr
    (multicover_of_full_selection (w := w) hK (hd.symm ▸ zero_lt_one) hsel)
  rw [hd] at hcov
  exact hcov.pad zero_lt_one (Nat.add_le_add_left
    (Nat.pow_le_pow_right (by decide) (Nat.le_floor hm)) _)

end BorsukParity
