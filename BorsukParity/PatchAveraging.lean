module

public import BorsukParity.ContactEnergy
public import BorsukParity.SupportAveraging

@[expose] public section

/-! Applying the estimates of §10 to a finite patch. The chord
displacement gives an averaged contact bound. Its pointwise counterpart
comes directly from the patch diameter. -/

open Set MeasureTheory Metric
open scoped InnerProductSpace

namespace BorsukParity.PolarField
open SphereLaw

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {d n : ℕ} (hd : Module.finrank ℝ E = d) (hd' : 2 ≤ d)
    {q M H r s P m c cStar t α R step : ℝ} {z : ℕ → ℝ}

/-- The two spectral inequalities and the scalar mesh certificate
suffice for the finite two-sided success bound. -/
theorem pairedPatchBound_of_averaging
    (hr : 0 < r) (hr' : (1+2*r)^2 < 2)
    (haux : 0 < s) (haux' : ((d:ℝ)-1)/d ≤ 2*s^2) (hq : 0 < q)
    (hq' : q^2 + (r+s)^2 ≤ 1) (hM : 1+2*r ≤ 2*M)
    (hm : 0 ≤ m) (hc : 0 ≤ c) (ht : 0 < t) (hα : 0 ≤ α) (hR : 0 ≤ R)
    (hc' : c ≤ 1-(1+2*r)^2/2) (hstar : cStar ≤ 1-(1+Real.sqrt (2+2*t)*r)^2/2)
    (hH : 1/2 + mass d/mass ((d:ℝ)+1)*r/Real.sqrt 2 ≤ H)
    (hn : 0 < n) (hs : 0 < step) (hspan : (n:ℝ)*step = 2*M)
    (hz : PolarMesh (meshCap d q M (mass d)) m c t H α R z n step)
    (hp : P ≤ area d q (2*M) +
      2*(α*(c-q^2+q^2*(cStar-c)+t*H^2) + (meshScan z n n).2/2) / mass d)
    (ha : ∀ p : Directions E, HasSupportAveraging (fiberLaw p hd hd') m t) :
    PairedPatchBound (uniform (E := E)) r P := by
  apply pairedPatchBound_of_variation hd hd' hr hr' haux haux' hq hq' hM hm hc ht.le hα hR
    hH hn hs hspan hz hp
  intro Y hy hdiam v _ F
  apply F.variation_of_contact hd hd' hc _ (ha F.p)
  · intro π hπ hx
    exact hstar.trans (F.contact_energy hd hd' hy hdiam (π := π) hr ht
      (fun x => hx x v r))
  · intro u w
    have h := pow_le_pow_left₀ dist_nonneg
      (patchContacts_dist hy.isCompact hdiam _ (F.mem u) _ (F.mem w)) 2
    rw [dist_eq_norm,norm_sub_sq_real,F.unit _ (F.mem u),F.unit _ (F.mem w)] at h
    linarith only [h,hc']

end BorsukParity.PolarField
