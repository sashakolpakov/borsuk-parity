module

public import BorsukParity.Cover
public import BorsukParity.Middle
public import BorsukFormal.Reduction

@[expose] public section

/-! The Euclidean conclusion uses Chen Zhisui's formal reduction for
arbitrary bounded sets, pinned in the project's Lake manifest. -/

open Metric Bornology BorsukFormal

namespace BorsukParity

/-- With d = k+3, the bound is 2^(d−3) + 2d − 2. -/
theorem borsuk_parity {k : ℕ} (hk : 6 ≤ k) {s : Set (Space (k+3))}
    (hs : IsBounded s) (hpos : 0 < diam s) :
    StrictPartition s (2^k + 2*(k+1) + 2) := by
  obtain ⟨C⟩ := cover_parity hk
  exact borsuk_of_acuteConeCover (d := k+3) (by omega) C hs hpos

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
