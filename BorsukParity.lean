module

public import BorsukParity.AffineRatio
public import BorsukParity.AffineSix
public import BorsukParity.AffineTop
public import BorsukParity.BalancedTrials
public import BorsukParity.Branching
public import BorsukParity.CertifiedBounds
public import BorsukParity.Contractions
public import BorsukParity.Cover
public import BorsukParity.DefectRank
public import BorsukParity.HighProjections
public import BorsukParity.Hulls
public import BorsukParity.Illumination
public import BorsukParity.Latitude
public import BorsukParity.LatitudeSampler
public import BorsukParity.Limit
public import BorsukParity.Middle
public import BorsukParity.PatchAveraging
public import BorsukParity.Polars
public import BorsukParity.ProjectionExamples
public import BorsukParity.ProjectorGeometry
public import BorsukParity.ProjectorRanks
public import BorsukParity.RateLimsup
public import BorsukParity.Retention
public import BorsukParity.SphericalBounds
public import BorsukParity.Strata
public import BorsukParity.SuccessBounds
public import BorsukParity.SupportDisplacement
public import BorsukParity.Targets
public import BorsukParity.TriangleMesh
public import BorsukFormal.Reduction
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

@[expose] public section

/-! The Euclidean conclusion uses Chen Zhisui's formal reduction for
arbitrary bounded sets, pinned in the project's Lake manifest. -/

open Metric Bornology BorsukFormal

namespace BorsukParity

open Set
open scoped RealInnerProductSpace

/-- Theorem 3 in the spherical formulation, with the dimension as in the paper. -/
theorem sphere_parity {n : ℕ} (hn : 7 ≤ n) :
    ∃ C : Fin (2^(n-1) + 2*n) → Set (Space n),
      (∀ i, IsClosed (C i)) ∧ (∀ i, ∀ x ∈ C i, ∀ y ∈ C i, 0 ≤ ⟪x, y⟫) ∧
      ⋃ i, C i = sphere (0 : Space n) 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k+1 := ⟨n-1, by omega⟩
  rw [Nat.add_sub_cancel]
  obtain ⟨D⟩ := cover_parity (k := k) (by omega)
  refine ⟨fun i => D.cone i ∩ sphere 0 1, fun i => (D.closed i).inter isClosed_sphere,
    fun i x hx y hy => D.acute i x hx.1 y hy.1,
    Subset.antisymm (iUnion_subset fun _ => inter_subset_right) ?_⟩
  intro x hx
  obtain ⟨i, hi⟩ := D.cover x
  exact mem_iUnion.mpr ⟨i, hi, hx⟩

/-- With d = k+3, the bound is 2^(d−3) + 2d − 2. -/
theorem borsuk_parity {k : ℕ} (hk : 6 ≤ k) {s : Set (Space (k+3))}
    (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s (2^k + 2*(k+1) + 2) := by
  obtain ⟨C⟩ := cover_parity hk
  exact borsuk_of_acuteConeCover (d := k+3) (by omega) C hs hpos

/-- Theorem 1 with its original dimension parameter and count. -/
theorem borsuk_bound {d : ℕ} (hd : 9 ≤ d) {s : Set (Space d)}
    (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s (2^(d-3) + 2*d - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k+3 := ⟨d-3, by omega⟩
  rw [Nat.add_sub_cancel, Nat.add_sub_assoc (show 2 ≤ 2*(k+3) by omega),
    show 2*(k+3) - 2 = 2*(k+1) + 2 by omega, ← Nat.add_assoc]
  exact borsuk_parity (by omega) hs hpos

theorem borsuk_nine {s : Set (Space 9)} (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s 80 :=
  borsuk_parity (k := 6) (by decide) hs hpos

theorem borsuk_ten {s : Set (Space 10)} (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s 146 :=
  borsuk_parity (k := 7) (by decide) hs hpos

theorem borsuk_eleven {s : Set (Space 11)} (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s 276 :=
  borsuk_parity (k := 8) (by decide) hs hpos

end BorsukParity
