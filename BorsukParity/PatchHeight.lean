module

public import BorsukParity.PatchPolars
public import BorsukParity.Variance
public import Mathlib.Analysis.Convex.Topology

@[expose] public section

/-! The choice of q in §9, for finite contacts in a chord patch or a ball.
Only the closest point of the hull needs the sharp support size d. -/

open Finset Metric Set
open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {d : ℕ} {X A : Set E} {z : E} {r s q : ℝ}

/-- A closest point in a convex hull admitting a positive height is
supported on a linearly independent family. -/
private theorem supporting_family {ι : Type*} [Fintype ι] {a : ι → E}
    (hi : AffineIndependent ℝ a) {w : ι → ℝ} (hp : ∀ i, 0 < w i)
    (hw : ∑ i, w i = 1) {v : E} (hm : ∑ i, w i • a i = v) (hv : v ≠ 0)
    (h : ∀ i, ‖v‖^2 ≤ ⟪v, a i⟫_ℝ) :
    LinearIndependent ℝ a := by
  have ht : ∑ i, w i * (⟪v, a i⟫_ℝ - ‖v‖^2) = 0 := by
    simp_rw [mul_sub, sum_sub_distrib, ← real_inner_smul_right, ← inner_sum, hm,
      real_inner_self_eq_norm_sq, ← sum_mul, hw, one_mul, sub_self]
  have he (i : ι) : ⟪v, a i⟫_ℝ = ‖v‖^2 := by
    have hz := (sum_eq_zero_iff_of_nonneg (fun j _ =>
      mul_nonneg (hp j).le (sub_nonneg.mpr (h j)))).mp ht i (mem_univ i)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (hp i).ne')
  apply Fintype.linearIndependent_iff.mpr
  intro u hu
  have hs : ∑ i, u i = 0 := by
    have h' := congrArg (fun x => ⟪v, x⟫_ℝ) hu
    simp only [inner_sum, real_inner_smul_right, he, ← sum_mul, inner_zero_right] at h'
    exact (mul_eq_zero.mp h').resolve_right (pow_ne_zero _ (norm_ne_zero_iff.mpr hv))
  exact (affineIndependent_iff_of_fintype ℝ a).mp hi u hs (by
    rw [Finset.weightedVSub_eq_linear_combination _ hs]
    exact hu)

/-- Realize each unit contact as a difference x−b. The motion of x
is controlled by that of a point y in the prescribed ball. In a chord
patch y is the witnessing chord, whereas for a ball we can take y=x. -/
def ContactWitness (A : Set E) (z : E) (r : ℝ) : Prop :=
  (∀ a ∈ A, ‖a‖ = 1) ∧
  ∃ x y b : A → E, (∀ i, x i - b i = (i:E)) ∧ (∀ i, dist (y i) z ≤ r) ∧
    (∀ i j, dist (x i) (x j) ≤ dist (y i) (y j)) ∧ (∀ i j, dist (b i) (b j) ≤ 1)

theorem patch_witness (hX : IsCompact X) (hdiam : diam X = 1)
    (hsub : A ⊆ patchContacts X z r) : ContactWitness A z r := by
  have hall (i : A) : ∃ x y b : X, dist (x : E) y = 1 ∧ dist ((x : E) - y) z ≤ r ∧
      dist (x : E) b = 1 ∧ (x : E) - b = i.val := hsub i.property
  choose x y b hxy hz _ ha using hall
  have hm (u v : X) := (dist_le_diam_of_mem hX.isBounded u.property v.property).trans_eq hdiam
  refine ⟨fun a h => patchContacts_unit a (hsub h),fun i => x i,fun i => (x i:E) - y i,
    fun i => b i,ha,hz,?_,fun i j => hm (b i) (b j)⟩
  intro i j
  have h := (chord_contraction (hxy i) (hxy j) (hm (x i) (y j)) (hm (x j) (y i))).1
  exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp ((le_add_of_nonneg_right (sq_nonneg _)).trans h)

omit [InnerProductSpace ℝ E] in
theorem ballContacts_unit : ∀ a ∈ ballContacts X z r, ‖a‖ = 1 := by
  rintro _ ⟨⟨x,y⟩,⟨_,hxy⟩,rfl⟩
  exact (dist_eq_norm x y).symm.trans hxy

omit [InnerProductSpace ℝ E] in
theorem ball_witness (hX : IsCompact X) (hdiam : diam X = 1)
    (hsub : A ⊆ ballContacts X z r) : ContactWitness A z r := by
  have hall (i : A) : ∃ x b : E, x - b = (i:E) ∧ dist x z ≤ r ∧ b ∈ X := by
    obtain ⟨⟨x,b⟩,⟨⟨⟨_,hx⟩,hb⟩,_⟩,he⟩ := hsub i.property
    exact ⟨x,b,he,mem_closedBall.mp hx,hb⟩
  choose x b he hx hb using hall
  exact ⟨fun a ha => ballContacts_unit a (hsub ha),x,x,b,he,hx,fun _ _ => le_rfl,
    fun i j => (dist_le_diam_of_mem hX.isBounded (hb i) (hb j)).trans_eq hdiam⟩

private theorem ContactWitness.energy {ι : Type*} [Fintype ι] {a : ι → E}
    (hwit : ContactWitness A z r) (hsub : Set.range a ⊆ A)
    {w : ι → ℝ} (hp : ∀ i, 0 ≤ w i) (hw : ∑ i, w i = 1)
    (hd : 0 < d) (hn : Fintype.card ι ≤ d) (hr : 0 < r) (hs : 0 < s)
    (hs' : ((d : ℝ)-1)/d ≤ 2*s^2) :
    pairEnergy w a ≤ 2*(r+s)^2 := by
  obtain ⟨x,y,b,he,hz,hcon,hm⟩ := hwit.2
  let g (i : ι) : A := ⟨a i,hsub ⟨i,rfl⟩⟩
  have h₁ : pairEnergy w (fun i => x (g i)) ≤ 2*r^2 :=
    pairEnergy_ball (y := fun i => y (g i)) hw hp
      (fun i j => hcon (g i) (g j)) (fun i => hz (g i))
  have h₂ : pairEnergy w (fun i => b (g i)) ≤ 2*s^2 :=
    (pairEnergy_diam hw hp hd hn (fun i j => hm (g i) (g j))).trans hs'
  rw [show a = fun i => x (g i) - b (g i) from funext fun i => (he (g i)).symm]
  exact pairEnergy_sub hp hr hs h₁ h₂

/-- Only the closest point of the convex hull needs a small support. -/
theorem ContactWitness.height [FiniteDimensional ℝ E] (hwit : ContactWitness A z r)
    (hA : A.Finite) (hpair : ∀ a ∈ A, ∀ b ∈ A, 0 < ⟪a, b⟫_ℝ)
    (hd : Module.finrank ℝ E = d) (hd' : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (hs' : ((d : ℝ)-1)/d ≤ 2*s^2) (hq : q^2 + (r+s)^2 ≤ 1) :
    ∀ x ∈ convexHull ℝ A, q ≤ ‖x‖ := by
  intro x hx
  have hconv := convex_convexHull ℝ A
  obtain ⟨v, hv, he⟩ := exists_norm_eq_iInf_of_complete_convex
    ⟨x,hx⟩ (hA.isCompact_convexHull ℝ).isComplete hconv 0
  have hmin : ‖v‖ ≤ ‖x‖ := by
    have hl := he.trans_le (ciInf_le ⟨0, Set.forall_mem_range.mpr fun _ => norm_nonneg _⟩
      (⟨x,hx⟩ : convexHull ℝ A))
    simpa using hl
  obtain ⟨ι, inst, a, w, ha, hi, hp, hw, hm⟩ := eq_pos_convex_span_of_mem_convexHull hv
  have hne : v ≠ 0 := by
    have hne : Nonempty ι := by
      by_contra! h
      simp at hw
    let i := Classical.choice hne
    have hn : 0 < ⟪a i, v⟫_ℝ := by
      have hsub' : A ⊆ {b | 0 < innerₗ E (a i) b} := fun b hb => hpair _ (ha ⟨i,rfl⟩) b hb
      exact convexHull_min hsub' (convex_halfSpace_gt (innerₗ E (a i)).isLinear 0) hv
    intro h
    simp [h] at hn
  have hsup : ∀ i, ‖v‖^2 ≤ ⟪v, a i⟫_ℝ := by
    intro i
    have h := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).mp he (a i)
      (subset_convexHull ℝ A (ha ⟨i,rfl⟩))
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h
    linarith
  have hn := (supporting_family hi hp hw hm hne hsup).fintype_card_le_finrank.trans_eq hd
  have hu (i) : ‖a i‖ = 1 := hwit.1 _ (ha ⟨i,rfl⟩)
  have h := hwit.energy ha (fun i => (hp i).le) hw hd' hn hr hs hs'
  rw [pairEnergy_eq hw, hm] at h
  simp only [hu, one_pow, mul_one, hw] at h
  exact le_trans (by nlinarith [norm_nonneg v] : q ≤ ‖v‖) hmin

/-- Height of the convex hull for patch contacts. In the paper
s = √((d−1)/(2d)) and q = √(1−(r+s)²). -/
theorem patch_height [FiniteDimensional ℝ E] (hX : IsCompact X) (hdiam : diam X = 1) (hA : A.Finite)
    (hsub : A ⊆ patchContacts X z r) (hpair : ∀ a ∈ A, ∀ b ∈ A, 0 < ⟪a, b⟫_ℝ)
    (hd : Module.finrank ℝ E = d) (hd' : 0 < d) (hr : 0 < r) (hs : 0 < s)
    (hs' : ((d : ℝ)-1)/d ≤ 2*s^2) (hq : q^2 + (r+s)^2 ≤ 1) :
    ∀ x ∈ convexHull ℝ A, q ≤ ‖x‖ := by
  exact (patch_witness hX hdiam hsub).height hA hpair hd hd' hr hs hs' hq

end BorsukParity
