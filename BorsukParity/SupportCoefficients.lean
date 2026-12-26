module

public import BorsukParity.SupportLow
public import BorsukParity.LatitudeRecurrence

@[expose] public section

/-! The bound Rₖ ≤ m of §10 after clearing the positive denominator
2k+m−2. The recurrence settles the first six coefficients. From degree
seven on, a pair of consecutive integer moments bounds two degrees at a time. -/

namespace BorsukParity

theorem support_coeff_bound {m t : ℝ} (hm : 13 ≤ m) (ht : 0 < t)
    (hl : 1/3 ≤ t^2) (hu : t^2 ≤ 2/5) (hc : 4*t^4+(3*m-6)*t^2 ≤ m)
    (k : ℕ) (hk : 1 ≤ k) :
    (k:ℝ)*(k+m-1:ℝ)^2*latitudeEigen m t (k-1) +
      ((k:ℝ)-1)^2*(k+m-2:ℝ)*latitudeEigen m t (k+1) ≤ m*(2*k+m-2:ℝ) := by
  rcases lt_or_ge k 7 with h | h
  · exact Support.coeff_low hm ht hl hu hc (latitude_recurrence hm (by linarith)) k hk h
  · exact Support.coeff_high hm hu k h

end BorsukParity
