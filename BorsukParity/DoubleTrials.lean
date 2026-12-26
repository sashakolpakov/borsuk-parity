module

public import BorsukParity.Split
public import BorsukParity.Sampling
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

/-! The law of the two endpoint counts. A hit has probability q and
is on the first side with conditional probability z. We compare lower
tails by induction, so no auxiliary random thinning is required. -/

open Set MeasureTheory Finset
open scoped Classical

namespace BorsukParity.Multi
noncomputable section

variable {p q z : ℝ} {n : ℕ}

def mean (q z : ℝ) (n : ℕ) (F : Payoff) : ℝ :=
  toss q n fun i _ => toss z i F

private theorem toss_mix (q z : ℝ) (n : ℕ) (F G : Payoff) :
    toss q n (fun i j => z * F i j + (1-z) * G i j) =
      z * toss q n F + (1-z) * toss q n G := by
  induction n generalizing F G with
  | zero => rfl
  | succ n ih =>
    rw [toss, toss, toss]
    unfold left right
    rw [ih (fun i j => F (i+1) j) (fun i j => G (i+1) j),
      ih (fun i j => F i (j+1)) (fun i j => G i (j+1))]
    ring

theorem mean_succ (q z : ℝ) (n : ℕ) (F : Payoff) :
    mean q z (n+1) F =
      q * (z * mean q z n (left F) + (1-z) * mean q z n (right F)) +
        (1-q) * mean q z n F := by
  unfold mean
  rw [toss]
  unfold left right
  simp only [toss]
  rw [toss_mix q z n (fun i _ => toss z i (left F)) (fun i _ => toss z i (right F))]
  rfl

def Decreasing (F : Payoff) : Prop :=
  ∀ a b u v, a ≤ u → b ≤ v → F u v ≤ F a b

private theorem mean_mono (hp : p ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    {F G : Payoff} (h : ∀ a b, F a b ≤ G a b) (n : ℕ) : mean p z n F ≤ mean p z n G :=
  toss_mono hp n (fun i _ => toss_mono hz i h)

theorem mean_thin (hp : p ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hpq : p ≤ q) (hq : q ≤ 1) (n : ℕ) {F : Payoff} (h : Decreasing F) :
    mean q z n F ≤ mean p z n F := by
  induction n generalizing F with
  | zero => exact le_rfl
  | succ n ih =>
    have hl : Decreasing (left F) :=
      fun _ _ _ _ ha hb => h _ _ _ _ (Nat.succ_le_succ ha) hb
    have hr : Decreasing (right F) :=
      fun _ _ _ _ ha hb => h _ _ _ _ ha (Nat.succ_le_succ hb)
    rw [mean_succ, mean_succ]
    have hn := sub_nonneg.mpr hz.2
    refine (add_le_add (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (ih hl) hz.1)
      (mul_le_mul_of_nonneg_left (ih hr) hn)) (hp.1.trans hpq))
      (mul_le_mul_of_nonneg_left (ih h) (sub_nonneg.mpr hq))).trans ?_
    have h₁ : mean p z n (left F) ≤ mean p z n F :=
      mean_mono hp hz (fun a b => h a b (a+1) b (Nat.le_succ _) le_rfl) n
    have h₂ : mean p z n (right F) ≤ mean p z n F :=
      mean_mono hp hz (fun a b => h a b a (b+1) le_rfl (Nat.le_succ _)) n
    have h₃ := (add_le_add (mul_le_mul_of_nonneg_left h₁ hz.1)
      (mul_le_mul_of_nonneg_left h₂ hn)).trans_eq
        (show z * mean p z n F + (1-z)*mean p z n F = mean p z n F by ring)
    linarith only [mul_le_mul_of_nonneg_left h₃ (sub_nonneg.mpr hpq)]

def short (s j a b : ℕ) : Prop := a < s ∧ b < s ∧ a+b ≤ j

def reward (P : ℕ → ℕ → Prop) : Payoff := fun a b => if P a b then 1 else 0

theorem short_decreasing (s j : ℕ) : Decreasing (reward (short s j)) := by
  intro a b u v hu hv
  unfold reward short
  split_ifs <;> first | exact le_rfl | exact zero_le_one | omega

theorem short_mean (hp : p ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1)
    (hs : 0 < s) (hj : j ≤ 2*s-2) (n : ℕ) :
    mean p z n (reward (short s j)) ≤
      ∑ i ∈ range (j+1), mass p n i * splitMass s i (1/2) := by
  have he (i : ℕ) :
      toss z i (reward (short s j)) = if i ≤ j then splitMass s i z else 0 := by
    split
    · apply toss_congr
      intro a b hab
      simp [reward, short, window, hab, ‹i ≤ j›]
    · have hzero : toss z i (fun _ _ => 0) = 0 := by simpa using toss_point z i 0 0
      rw [← hzero]
      apply toss_congr
      intro a b hab
      simp [reward, short, hab, ‹¬ i ≤ j›]
  unfold mean
  simp_rw [he]
  rw [toss_range p n j (fun i => splitMass s i z)]
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
    (split_le_half hs ((Nat.le_of_lt_succ (mem_range.mp hi)).trans hj) hz) (mass_nonneg hp n i)

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsProbabilityMeasure μ]

/-- The number of trials in a measurable event. -/
def hits (A : Set U) (w : Fin n → U) : ℕ := ∑ i, if w i ∈ A then 1 else 0

theorem hits_measurable {A : Set U} (ha : MeasurableSet A) (n : ℕ) :
    Measurable (hits (n := n) A) :=
  Finset.measurable_fun_sum _ fun i _ =>
    Measurable.ite (ha.preimage (measurable_pi_apply i)) measurable_const measurable_const

omit [MeasurableSpace U] in
theorem hits_succ (A : Set U) (w : Fin (n+1) → U) :
    hits A w = hits A (fun j => w j.succ) + if w 0 ∈ A then 1 else 0 := by
  unfold hits
  rw [Fin.sum_univ_succ, add_comm]

def event (A B : Set U) (n : ℕ) (P : ℕ → ℕ → Prop) : Set (Fin n → U) :=
  {w | P (hits A w) (hits B w)}

theorem event_measurable {A B : Set U} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (n : ℕ) (P : ℕ → ℕ → Prop) : MeasurableSet (event A B n P) :=
  (Set.to_countable {p : ℕ × ℕ | P p.1 p.2}).measurableSet.preimage
    ((hits_measurable ha n).prodMk (hits_measurable hb n))

/-- Independent trials with three outcomes, evaluated by splitting off
the first coordinate of the product measure. -/
theorem event_law {A B : Set U} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hdis : Disjoint A B) (h₁ : μ.real A = q*z) (h₂ : μ.real B = q*(1-z))
    (n : ℕ) (P : ℕ → ℕ → Prop) :
    (Measure.pi fun _ : Fin n => μ).real (event A B n P) = mean q z n (reward P) := by
  induction n generalizing P with
  | zero =>
    have he : event A B 0 P = if P 0 0 then univ else ∅ := by
      ext w
      split <;> simp [event, hits, *]
    rw [he]
    split <;> simp [mean, toss, reward, *]
  | succ n ih =>
    let PA (a b : ℕ) := P (a+1) b
    let PB (a b : ℕ) := P a (b+1)
    let C := (A ∪ B)ᶜ
    let D := event A B n
    let T := (A ×ˢ D PA) ∪ (B ×ˢ D PB) ∪ (C ×ˢ D P)
    have hc : MeasurableSet C := (ha.union hb).compl
    have hd (Q) : MeasurableSet (D Q) := event_measurable ha hb n Q
    have hm : MeasurableSet T := ((ha.prod (hd PA)).union (hb.prod (hd PB))).union (hc.prod (hd P))
    have hdis' : Disjoint (A ×ˢ D PA) (B ×ˢ D PB) :=
      Set.disjoint_left.mpr fun _ hu hv => Set.disjoint_left.mp hdis hu.1 hv.1
    have hdis'' : Disjoint (A ×ˢ D PA ∪ B ×ˢ D PB) (C ×ˢ D P) :=
      Set.disjoint_left.mpr fun _ hu hv => hv.1 (hu.imp And.left And.left)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => U) 0
    have he : event A B (n+1) P = e ⁻¹' T := by
      ext w
      have he' : e w = (w 0, fun i : Fin n => w i.succ) := by
        change (w 0, fun i => w ((0 : Fin (n+1)).succAbove i)) = _
        simp
      simp only [event, mem_ofPred_eq, hits_succ, Set.mem_preimage, he', T, Set.mem_union, Set.mem_prod,
        D, PA, PB, C, mem_compl_iff]
      by_cases h : w 0 ∈ A
      · simp [h, Set.disjoint_left.mp hdis h]
      · by_cases h' : w 0 ∈ B <;> simp [h,h']
    have hcomp : μ.real C = 1-q := by
      rw [show C = _ from rfl, measureReal_compl (ha.union hb), probReal_univ,
        measureReal_union hdis hb, h₁, h₂]
      ring
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => μ) 0
    rw [he, measureReal_def, hmp.measure_preimage hm.nullMeasurableSet]
    change (μ.prod (Measure.pi fun _ : Fin n => μ)).real T = _
    rw [measureReal_union hdis'' (hc.prod (hd P)), measureReal_union hdis' (hb.prod (hd PB)),
      measureReal_prod_prod, measureReal_prod_prod, measureReal_prod_prod, hcomp, h₁, h₂,
      show D = event A B n from rfl, ih, ih, ih, mean_succ]
    change q*z*mean q z n (left (reward P)) + q*(1-z)*mean q z n (right (reward P)) + _ = _
    ring

theorem event_bound {A B : Set U} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (hdis : Disjoint A B) (hp : p ∈ Icc (0:ℝ) 1)
    (hg : μ.real (A ∪ B)ᶜ ≤ 1-p) (hs : 0 < s) (hj : j ≤ 2*s-2) (n : ℕ) :
    (Measure.pi fun _ : Fin n => μ).real (event A B n (short s j)) ≤
      ∑ i ∈ range (j+1), mass p n i * splitMass s i (1/2) := by
  let q := μ.real A + μ.real B
  let z := μ.real A / q
  have h₀ : 0 ≤ μ.real (A ∪ B)ᶜ := measureReal_nonneg
  rw [measureReal_compl (ha.union hb), probReal_univ, measureReal_union hdis hb] at hg h₀
  have hpq : p ≤ q := by unfold q; linarith only [hg]
  have hq : q ≤ 1 := by unfold q; linarith only [h₀]
  have haq : μ.real A ≤ q := le_add_of_nonneg_right measureReal_nonneg
  have ha₀ : 0 ≤ μ.real A := measureReal_nonneg
  have hz : z ∈ Icc (0:ℝ) 1 := by
    refine ⟨div_nonneg ha₀ (hp.1.trans hpq), ?_⟩
    rcases (hp.1.trans hpq).eq_or_lt with he|he
    · simp [z, ← he]
    · exact (div_le_one he).mpr haq
  have h₁ : μ.real A = q*z := by
    rcases (hp.1.trans hpq).eq_or_lt with he|he
    · rw [← he, zero_mul]
      exact le_antisymm (haq.trans_eq he.symm) ha₀
    · exact (mul_div_cancel₀ _ he.ne').symm
  have h₂ : μ.real B = q*(1-z) := by rw [mul_sub, ← h₁, mul_one, show q = _ from rfl]; unfold q; ring
  rw [event_law ha hb hdis h₁ h₂]
  exact (mean_thin hp hz hpq hq n (short_decreasing s j)).trans (short_mean hp hz hs hj n)

end
end BorsukParity.Multi
