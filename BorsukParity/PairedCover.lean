module

public import BorsukParity.SampledCover
public import BorsukParity.Pairing
public import BorsukParity.RankBound
public import BorsukParity.Threshold

@[expose] public section

/-! The paired bound in the selection proposition of §8. The rank
estimate counts endpoints, while the pairing step counts chords. -/

open Metric Set Bornology MeasureTheory BorsukFormal

namespace BorsukParity

noncomputable def repairDelta (r : ℝ) : ℝ :=
  let a := (1-4*r)^2
  (1-a)^2 / (4*a)

noncomputable def unpairedLimit (d : ℕ) (r : ℝ) : ℕ :=
  ⌊((d : ℝ)+1)/(2*(1-d*repairDelta r))⌋₊

/-- If B chords were packed, and at most D remain after pairing,
there are at most (B+D)/2 groups. -/
def repairCost (B D : ℕ) : ℕ := min B ((B+D)/2)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X : Set E} {r c : ℝ} {d m n B : ℕ}

/-- Two endpoints from every remaining chord form a nearly equidistant
set. Indexing them by pairs also handles the empty family. -/
theorem unpaired_chord_bound (hd : Module.finrank ℝ E = d) (hd' : 0 < d)
    (hX : IsCompact X) (hdiam : diam X = 1)
    (hr : 0 < r) (hr' : r < 1/4) (hδ : d * repairDelta r < 1)
    (p : Fin m → Bool → E) (hp : ∀ i b, p i b ∈ X)
    (hu : ∀ i, dist (p i false) (p i true) = 1)
    (S : Finset (Fin m)) (hsep : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      ∀ a b, 1-4*r ≤ dist (p i a) (p j b)) :
    S.card ≤ unpairedLimit d r := by
  let e := (Fintype.equivFin (↥S × Bool)).symm
  let z (a : ↥S × Bool) := p a.1.val a.2
  have hlo (a b : ↥S × Bool) (hne : a ≠ b) : 1-4*r ≤ dist (z a) (z b) := by
    rcases a with ⟨i, a⟩
    rcases b with ⟨j, b⟩
    by_cases hij : i.val = j.val
    · obtain rfl := Subtype.ext hij
      cases a <;> cases b
      · exact (hne rfl).elim
      · change 1-4*r ≤ dist (p _ false) (p _ true)
        rw [hu]
        linarith
      · change 1-4*r ≤ dist (p _ true) (p _ false)
        rw [dist_comm, hu]
        linarith
      · exact (hne rfl).elim
    · exact hsep i i.property j j.property hij a b
  have hpos : 0 < 1-4*r := by linarith
  have he := near_equidistant_bound hd hd' (pow_pos hpos 2) hδ (fun i => z (e i))
    (fun i j hij => ⟨pow_le_pow_left₀ hpos.le (hlo (e i) (e j) (e.injective.ne hij)) 2,
      (pow_le_pow_left₀ dist_nonneg
        ((dist_le_diam_of_mem hX.isBounded (hp (e i).1 (e i).2)
          (hp (e j).1 (e j).2)).trans_eq hdiam) 2).trans_eq (one_pow _)⟩)
  simp only [Fintype.card_prod, Fintype.card_coe, Fintype.card_bool, Nat.cast_mul,
    Nat.cast_ofNat] at he
  apply Nat.le_floor
  have hden := sub_pos.mpr hδ
  rw [le_div_iff₀ (by positivity)]
  change (S.card : ℝ)*2 ≤ ((d : ℝ)+1)/(1-d*repairDelta r) at he
  rw [le_div_iff₀ hden, mul_assoc] at he
  exact he

/-- Repair any specified family of diameter chords. -/
theorem paired_family {R : E → E → Prop} (hd : Module.finrank ℝ E = d) (hd' : 0 < d)
    (hX : IsCompact X) (hdiam : diam X = 1)
    (hr : 0 < r) (hr' : r < 1/4) (hδ : d * repairDelta r < 1)
    (hR : ∀ x y, R x y → x ∈ X ∧ y ∈ X ∧ dist x y = 1)
    (hpack : PackingBound R r B) :
    ∃ m ≤ repairCost B (unpairedLimit d r), ∃ C : Fin m → Set E,
      (∀ i, C i ⊆ X ∧ diam (C i) < 1) ∧ ∀ u v, R u v → ∃ i, u ∈ C i ∨ v ∈ C i := by
  obtain ⟨l, hl, x, y, hxy, hall⟩ := repair_family hX hdiam hR hpack
  let p (i : Fin l) (b : Bool) := if b then y i else x i
  have hp (i b) : p i b ∈ X := by
    cases b
    · exact (hR _ _ (hxy i)).1
    · exact (hR _ _ (hxy i)).2.1
  have hu (i) : dist (p i false) (p i true) = 1 := (hR _ _ (hxy i)).2.2
  obtain ⟨C, hC, hc⟩ := paired_patches hX hr hr' p hp
    (unpaired_chord_bound hd hd' hX hdiam hr hr' hδ p hp hu)
  refine ⟨repairCost l (unpairedLimit d r), by unfold repairCost; omega, C, hC, ?_⟩
  intro u v hmiss
  obtain ⟨hu, hv, _⟩ := hR u v hmiss
  obtain ⟨i, hi, hi'⟩ := hall u v hmiss
  obtain ⟨b, j, hj⟩ := hc i
  have hdir : dist u (p i b) ≤ 2*r ∨ dist v (p i b) ≤ 2*r := by
    cases b
    · exact hi
    · exact hi'
  exact ⟨j, hdir.imp (fun h => hj ⟨hu, h⟩) (fun h => hj ⟨hv, h⟩)⟩

/-- Deterministic step, including the exceptional unpaired chords. -/
theorem paired_partition_of_packing (hd : Module.finrank ℝ E = d) (hd' : 0 < d)
    (hX : IsCompact X) (hdiam : diam X = 1)
    (hr : 0 < r) (hr' : r < 1/4) (hδ : d * repairDelta r < 1)
    {w : Fin n → E} (hpack : UnhitPackingBound X w r B) :
    StrictPartition X (n + repairCost B (unpairedLimit d r) + 1) := by
  obtain ⟨l, hl, C, hC, hall⟩ := paired_family hd hd' hX hdiam hr hr' hδ
    (R := Unhit X w) (fun _ _ h => ⟨h.1,h.2.1,h.2.2.1⟩) hpack
  have hpos : 0 < diam X := hdiam.symm ▸ zero_lt_one
  have hpart : StrictPartition X (n + l + 1) := by
    refine partition_of_selection_and_repairs (w := w) (C := C) hX hpos
      (fun i => ⟨(hC i).1, (hC i).2.trans_eq hdiam.symm⟩) ?_
    intro u hu v hv he
    by_cases h : ∃ i, u ∈ selected X (w i) ∨ v ∈ selected X (w i)
    · exact Or.inl h
    have hmiss : Unhit X w u v := ⟨hu, hv, he.trans hdiam, fun i =>
      ⟨fun h' => h ⟨i, Or.inl h'⟩, fun h' => h ⟨i, Or.inr h'⟩⟩⟩
    exact Or.inr (hall u v hmiss)
  rw [← strictMultiCover_one_iff hX.isBounded, ← coverBelow_diam] at hpart ⊢
  exact hpart.pad hpos (by omega)

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ ν : Measure (Directions E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {P C : ℝ}

/-- The paired conclusion of the selection proposition. The hypotheses
are the one-trial patch failure bound and the opposite cap-pair mass. -/
theorem borsuk_of_paired_probability (hd : Module.finrank ℝ E = d) (hd' : 0 < d)
    (hr : 0 < r) (hr' : r < 1/4) (hδ : d * repairDelta r < 1)
    (hp : 0 ≤ P) (hp' : P ≤ 1) (hC : 0 < C)
    (hgood : ∀ K : Set E, IsCompact K → diam K = 1 →
      ∀ e, μ.real {w | badPatch K c r w e} ≤ 1 - P)
    (hcap : ∀ u : E, ‖u‖ = 1 → C ≤ ν.real (capPair c r u))
    (n : ℕ) (hb : IsBounded X) (hpos : 0 < diam X) :
    StrictPartition X (n + repairCost ⌊(1-P)^n / C⌋₊ (unpairedLimit d r) + 1) := by
  refine partition_of_normalized_partition ?_ hb hpos
  intro K hK hdiam
  obtain ⟨_, hw⟩ := packing_of_patch_probability hK hp hp' hC (hgood K hK hdiam) hcap n
  exact paired_partition_of_packing hd hd' hK hdiam hr hr' hδ hw

end BorsukParity
