module

public import BorsukParity.MultiRepair
public import BorsukParity.MultiSample

@[expose] public section

/-! Application of the simultaneous sampling estimate to diameter chords.
We assign a trial that succeeds on both sides to the first side. This
convention also handles empty patches. -/

open Metric Set Bornology MeasureTheory
open scoped Classical

namespace BorsukParity
noncomputable section
namespace Multi

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {X : Set E} {r c : ℝ} {n s j : ℕ}

def firstSide (X : Set E) (c r : ℝ) (e : Directions E) : Set (Directions E) :=
  {w | ¬ missesSide X r w (c • (e : E))}

def secondSide (X : Set E) (c r : ℝ) (e : Directions E) : Set (Directions E) :=
  {w | missesSide X r w (c • (e : E)) ∧ ¬ missesSide X r w (-(c • (e : E)))}

def patches (X : Set E) (w : Fin n → Directions E) := fun i => selected X (w i : E)

theorem cap_bad {w : Fin n → Directions E} {x y : E}
    (h : needs X (patches X w) s j x y) :
    capPair c r (x-y) ⊆ badCenters (firstSide X c r) (secondSide X c r) s j w := by
  obtain ⟨hx, hy, hxy, hx', hy', hsum⟩ := h
  intro e he
  have hits_le {a b z : E} (ha : a ∈ X) (hb : b ∈ X) (hab : dist a b = 1)
      (hz : dist (a-b) z < r) {A : Set (Directions E)}
      (hA : ∀ v ∈ A, ¬missesSide X r v z) :
      hits A w ≤ count (patches X w) a := by
    apply Finset.sum_le_sum
    intro i _
    split
    · have hsel : a ∈ patches X w i := by
        by_contra hno
        exact hA _ ‹w i ∈ A› (miss_of_unselected ha hb hab hno hz)
      simp only [hsel, ↓reduceIte, le_refl]
    · exact Nat.zero_le _
  have h₁ : ∀ v ∈ firstSide X c r e, ¬missesSide X r v (c • (e : E)) := fun _ hv => hv
  have h₂ : ∀ v ∈ secondSide X c r e, ¬missesSide X r v (-(c • (e : E))) :=
    fun _ hv => hv.2
  have hyx := (dist_comm y x).trans hxy
  change short s j _ _
  rcases he with he | he
  · have ha := hits_le hx hy hxy he h₁
    have hb := hits_le hy hx hyx (by rw [← neg_sub x y, dist_neg_neg]; exact he) h₂
    exact ⟨ha.trans_lt hx', hb.trans_lt hy', (add_le_add ha hb).trans hsum⟩
  · rw [neg_sub] at he
    have ha := hits_le hy hx hyx he h₁
    have hb := hits_le hx hy hxy (by rw [← neg_sub y x, dist_neg_neg]; exact he) h₂
    exact ⟨ha.trans_lt hy', hb.trans_lt hx', (add_le_add ha hb).trans ((add_comm _ _).le.trans hsum)⟩

theorem repair_le {d D : ℕ} (hd : d ≤ D) {u : ℝ} (hu : 0 ≤ u) :
    (repairCost ⌊u⌋₊ d : ℝ) ≤ charge D u := by
  have h := Nat.floor_le hu
  have h₁ : (repairCost ⌊u⌋₊ d : ℝ) ≤ (⌊u⌋₊ : ℝ) := by
    exact_mod_cast (min_le_left ⌊u⌋₊ ((⌊u⌋₊+d)/2))
  have h₂ : (repairCost ⌊u⌋₊ d : ℝ) * 2 ≤ (⌊u⌋₊ : ℝ) + D := by
    exact_mod_cast (show repairCost ⌊u⌋₊ d * 2 ≤ ⌊u⌋₊ + D by unfold repairCost; omega)
  exact le_min (h₁.trans h) (by linarith)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure (Directions E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {d D b : ℕ} {p C : ℝ}

/-- General finite-multiplicity selection theorem with paired repairs. -/
theorem cover (hd : Module.finrank ℝ E = d) (hd' : 0 < d)
    (hr : 0 < r) (hr' : r < 1/4) (hδ : d * repairDelta r < 1)
    (hD : unpairedLimit d r ≤ D) (hp : p ∈ Icc (0:ℝ) 1) (hC : 0 < C)
    (hgood : ∀ e, μ.real {w | badPatch X c r w e} ≤ 1-p)
    (hcap : ∀ u : E, ‖u‖ = 1 → C ≤ ν.real (capPair c r u))
    (hs : 0 < s) (hb : budget n s D p C (2*s-1) < (b:ℝ)+1)
    (hX : IsCompact X) (hdiam : diam X = 1) : CoverBelow X 1 s (n+s+b) := by
  let A := firstSide X c r
  let B := secondSide X c r
  have hw : Continuous (fun p : Directions E × Directions E => (p.1 : E)) := by fun_prop
  have he : Continuous (fun p : Directions E × Directions E => c • (p.2 : E)) := by fun_prop
  have ha : MeasurableSet {q : Directions E × Directions E | q.1 ∈ A q.2} :=
    (closed_missesSide hX hw he).measurableSet.compl
  have ha' : MeasurableSet {q : Directions E × Directions E | q.1 ∈ B q.2} :=
    (closed_missesSide hX hw he).measurableSet.inter
      (closed_missesSide hX hw he.neg).measurableSet.compl
  have hdis : ∀ v, Disjoint (A v) (B v) :=
    fun _ => Set.disjoint_left.mpr fun _ hu hv => hu hv.1
  have hg (v) : μ.real (A v ∪ B v)ᶜ ≤ 1-p := by
    rw [show (A v ∪ B v)ᶜ = {w | badPatch X c r w v} by
      ext w; simp [A,B,firstSide,secondSide,badPatch]; tauto]
    exact hgood v
  obtain ⟨w, hw'⟩ := sample_budget (ν := ν) ha ha' hdis hp hg hC hs n D
  let Z (j : ℕ) := badCenters A B s j w
  let u (j : ℕ) := ν.real (Z j) / C
  let R (j : ℕ) := needs X (patches X w) s j
  have hR (j x y) (h : R j x y) : x ∈ X ∧ y ∈ X ∧ dist x y = 1 :=
    ⟨h.1, h.2.1, h.2.2.1⟩
  have pack (j : ℕ) : PackingBound (R j) r ⌊u j⌋₊ :=
    packing_of_caps (Z := Z j) hC hcap (fun x y h => (hR j x y h).2.2)
      (fun _ _ h => cap_bad h) le_rfl
  choose m hm T ht hall using fun j : Fin (2*s-1) =>
    paired_family hd hd' hX hdiam hr hr' hδ (hR j.val) (pack j.val)
  have hcount : (∑ j, m j) ≤ b := by
    have hml (j : Fin (2*s-1)) : (m j : ℝ) ≤ charge D (u j.val) :=
      (Nat.cast_le.mpr (hm j)).trans
        (repair_le hD (div_nonneg measureReal_nonneg hC.le))
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hml j)
    rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range (fun j => charge D (u j))] at hsum
    have hlt := hsum.trans_lt (hw'.trans_lt hb)
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  have hf (i) : ∀ x ∈ patches X w i ∩ X, ∀ y ∈ patches X w i ∩ X, dist x y ≠ 1 :=
    fun _ hx _ hy h => selected_no_pair hx hy (h.trans hdiam.symm)
  exact (assemble hX hdiam (fun i => isOpen_selected hX (w i)) hf m T ht hall).pad
    zero_lt_one (by omega)

end Multi

namespace TrialData

/-- All 44 entries with 1 < s < ∞. The same two probability inputs as
for a single cover suffice. -/
theorem table_multicover {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {μ ν : Measure (Directions E)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {X : Set E} {c : ℝ} (a : Multiple) (ha : a ∈ multiRows) (hd : Module.finrank ℝ E = a.row.d)
    (hgood : ∀ K : Set E, IsCompact K → diam K = 1 →
      ∀ e, μ.real {w | badPatch K c a.row.radiusReal w e} ≤ 1 - a.row.successReal)
    (hcap : ∀ u : E, ‖u‖ = 1 → a.row.capReal ≤ ν.real (capPair c a.row.radiusReal u))
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictMultiCover X a.s a.row.pieces := by
  have hbudget := a.budget_bound (multi_valid a ha)
  obtain ⟨hs, _, hd', hr, hr', hp, hc, h₁, h₂, _, hm⟩ := multi_valid a ha
  obtain ⟨hr₀,hr₁,hδ,hD⟩ := Row.rank_bound (r := a.row) hr hr' h₁ h₂
  have hp' : a.row.successReal ∈ Icc (0:ℝ) 1 := by
    constructor
    · unfold Row.successReal; positivity
    · rw [Row.successReal, div_le_iff₀ (by norm_num), one_mul]
      exact_mod_cast hp.le
  have hc' : 0 < a.row.capReal := div_pos (Nat.cast_pos.mpr hc) scale_pos
  refine multicover_of_normalized ?_ hb hpos
  intro K hK hdiam
  exact (Multi.cover hd hd' hr₀ hr₁ hδ hD hp' hc' (hgood K hK hdiam) hcap hs hbudget
    hK hdiam).pad zero_lt_one hm

end TrialData
end
end BorsukParity
