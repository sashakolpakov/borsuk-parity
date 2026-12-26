module

public import BorsukParity.AdaptiveRows0
public import BorsukParity.AdaptiveRows1
public import BorsukParity.AdaptiveRows2
public import BorsukParity.AdaptiveRows3
public import BorsukParity.AdaptiveRows4
public import BorsukParity.AdaptiveRows5
public import BorsukParity.LightData
public import BorsukParity.Limit

@[expose] public section

/-! Match a checked mesh to each published triple of dimension, radius
and probability. For a single patch the same calculation counts that
patch twice. The limit rows use a positive radius of one trillionth. -/

namespace BorsukParity.Adaptive

def tickets : List Ticket := batch0 ++ batch1 ++ batch2 ++ batch3 ++ batch4 ++ batch5

def found (d r p : ℕ) (single : Bool) : Bool :=
  tickets.any fun u => u.val.d == d && u.val.radius == r && u.val.success == p &&
    (!single || decide (u.val.M ≤ u.val.H))

theorem lookup {d r p : ℕ} {single : Bool} (h : found d r p single = true) :
    ∃ v : Params, Ready v ∧ v.d = d ∧ v.radius = r ∧ v.success = p ∧
      (single = true → v.M ≤ v.H) := by
  obtain ⟨u,_,hu⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true,beq_iff_eq] at hu
  obtain ⟨⟨⟨hd,hr⟩,hp⟩,hm⟩ := hu
  exact ⟨u.val,u.property,hd,hr,hp,fun hs => by simpa [hs] using hm⟩

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

theorem partitions : ∀ a ∈ TrialData.rows, a.d < 40 →
    found a.d (a.radius*10^4) a.success false = true := by decide +kernel

theorem multiples : ∀ a ∈ TrialData.multiRows,
    found a.row.d (a.row.radius*10^4) a.row.success false = true := by decide +kernel

theorem lights : ∀ a ∈ TrialData.lightRows,
    found a.d (a.radius*10^4) a.success true = true := by decide +kernel

theorem limits : ∀ a ∈ TrialData.limitRows,
    found a.d 1 (2*a.success) true = true := by decide +kernel

end BorsukParity.Adaptive
