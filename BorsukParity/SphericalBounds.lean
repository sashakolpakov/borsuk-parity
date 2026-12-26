module

public import BorsukParity.SphereExpansion
public import BorsukParity.LatitudeSampler
public import BorsukParity.SuccessBounds

@[expose] public section

/-! The exponential rates in §14 and the six numerical rows using a
balanced pole. All latitude and spectral estimates are discharged here. -/

open Set Filter Metric Bornology BorsukFormal

namespace BorsukParity

/-- Theorem 15. For every base above 1.18468, one threshold in dimension
suffices for partitions, subexponential multiple covers and illumination. -/
theorem theorem15 {b : ℝ}
    (hb : 1.18468 < b) {s : ℕ → ℕ}
    (hs : (fun d => Real.log (s d)) =o[atTop] (fun d => (d : ℝ))) :
    ∀ᶠ d : ℕ in atTop,
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsBounded X → 0 < diam X → StrictPartition X n) ∧
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsBounded X → 0 < diam X →
          StrictMultiCover X (s d) n) ∧
      (∃ n : ℕ, (n : ℝ) ≤ b ^ d ∧
        ∀ X : Set (EuclideanSpace ℝ (Fin d)), IsCompact X → Convex ℝ X →
          HasConstantWidth X → 0 < diam X →
          ∃ w : Fin n → Directions (EuclideanSpace ℝ (Fin d)), ∀ x ∈ frontier X,
            ∃ i, ∃ t : ℝ, 0 < t ∧ x + t • (w i : EuclideanSpace ℝ (Fin d)) ∈ interior X) :=
  theorem15_of_spectrum ((eventually_ge_atTop 14).mono fun _ hd => latitude_expansion hd) hb hs

namespace TrialData

/-- The balanced partition rows, with the tangent expansion proved. -/
theorem balanced_partition {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {X : Set E}
    (a : Row) (ha : a ∈ rows) (hl : 40 ≤ a.d) (hd : Module.finrank ℝ E = a.d)
    (hb : IsBounded X) (hpos : 0 < diam X) : StrictPartition X a.pieces := by
  refine table_partition_large a ha hl hd ?_ hb hpos
  intro p
  have h := fiber_expansion p hd (by omega)
  rwa [Nat.cast_sub (by omega : 1 ≤ a.d),Nat.cast_one] at h

/-- Explicit dimension and piece counts for the balanced rows. -/
def balancedCounts : List (ℕ × ℕ) :=
  [(40,1071800), (50,8816339), (62,101002496), (75,1318673724),
   (100,161610572906), (200,16951645546783382268)]

theorem balanced_counts_eq :
    balancedCounts = (rows.filter (fun a => 40 ≤ a.d)).map (fun a => (a.d,a.pieces)) := by
  decide +kernel

/-- Each of the six indicated numerical bounds holds for every bounded
set of positive diameter in its dimension. -/
theorem large_partition {d n : ℕ} (hr : (d,n) ∈ balancedCounts)
    {X : Set (EuclideanSpace ℝ (Fin d))} (hb : IsBounded X) (hpos : 0 < diam X) :
    StrictPartition X n := by
  rw [balanced_counts_eq,List.mem_map] at hr
  obtain ⟨a,ha,he⟩ := hr
  obtain ⟨hm,hl⟩ := List.mem_filter.mp ha
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  have h : 40 ≤ a.d := of_decide_eq_true hl
  let : NeZero a.d := ⟨by omega⟩
  exact balanced_partition a hm h (by simp) hb hpos

end TrialData
end BorsukParity
