module

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Mathlib.MeasureTheory.Measure.Haar.Disintegration
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped MeasureTheory NNReal

namespace BorsukParity

/-- Countably many Lipschitz charts from subsets of q-dimensional space.
The domains may be unbounded, since each is a countable union of bounded pieces. -/
def AdmitsParameters {E : Type*} [MetricSpace E] (S : Set E) (q : ℕ) : Prop :=
  ∃ (D : ℕ → Set (Fin q → ℝ)) (g : ℕ → (Fin q → ℝ) → E),
    (∀ i, ∃ L, LipschitzOnWith L (g i) (D i)) ∧ S ⊆ ⋃ i, g i '' D i

variable {n m k q : ℕ}

private def offsetProjection (e : Fin m ↪ Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun a i := a (e i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Projecting onto distinct labels is surjective, so the inverse image of
a null set is null. No measurability of the set itself is required. -/
private theorem offset_null (e : Fin m ↪ Fin n) {B : Set (Fin m → ℝ)}
    (hB : μH[Module.finrank ℝ (Fin m → ℝ)] B = 0) :
    ∀ᵐ a ∂volume, offsetProjection e a ∉ B := by
  have hsurj : Function.Surjective (offsetProjection e) := by
    intro b
    refine ⟨Function.extend e b (fun _ => 0), ?_⟩
    funext i
    exact e.injective.extend_apply b (fun _ => 0) i
  obtain ⟨c, _, hc⟩ := (offsetProjection e).exists_map_addHaar_eq_smul_addHaar
    volume μH[Module.finrank ℝ (Fin m → ℝ)] hsurj
  have hm : volume.map (offsetProjection e) B = 0 := by
    rw [hc, Measure.smul_apply, hB, smul_zero]
  have hz := preimage_null_of_map_null
    (offsetProjection e).continuous_of_finiteDimensional.aemeasurable hm
  simp only [ae_iff, not_not]
  exact hz

variable {E : Type*} [MetricSpace E]

/-- The q chart parameters and the k thresholds determine the required
offsets on all the chosen labels. -/
private def tiedOffsets (f : Fin n → E → ℝ) (e : Fin m ↪ Fin n)
    (σ : Fin m → Fin k) (g : (Fin q → ℝ) → Fin k → E)
    (z : (Fin q → ℝ) × (Fin k → ℝ)) (i : Fin m) : ℝ :=
  z.2 (σ i) - f (e i) (g z.1 (σ i))

private theorem tiedOffsets_lipschitz (f : Fin n → E → ℝ) (hf : ∀ i, LipschitzWith 1 (f i))
    (e : Fin m ↪ Fin n) (σ : Fin m → Fin k) {g : (Fin q → ℝ) → Fin k → E}
    {D : Set (Fin q → ℝ)} {L : ℝ≥0} (hg : LipschitzOnWith L g D) :
    LipschitzOnWith (1+L) (tiedOffsets f e σ g) (D ×ˢ univ) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  apply (dist_pi_le_iff (by positivity)).mpr
  intro i
  have ht : dist (x.2 (σ i)) (y.2 (σ i)) ≤ dist x y :=
    (dist_le_pi_dist _ _ _).trans (le_max_right _ _)
  have hp : dist (g x.1 (σ i)) (g y.1 (σ i)) ≤ L * dist x y :=
    (dist_le_pi_dist _ _ _).trans ((hg.dist_le_mul _ hx.1 _ hy.1).trans
      (mul_le_mul_of_nonneg_left (le_max_left _ _) L.coe_nonneg))
  have hs := (hf (e i)).dist_le_mul (g x.1 (σ i)) (g y.1 (σ i))
  simp only [NNReal.coe_one, one_mul] at hs
  unfold tiedOffsets
  rw [dist_eq_norm, sub_sub_sub_comm, NNReal.coe_add, NNReal.coe_one, add_mul, one_mul]
  apply (norm_sub_le _ _).trans
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact add_le_add ht (hs.trans hp)

private theorem tuple_ae (S : Set (Fin k → E)) (hp : AdmitsParameters S q)
    (f : Fin n → E → ℝ) (hf : ∀ i, LipschitzWith 1 (f i))
    (e : Fin (q+k+1) ↪ Fin n) (σ : Fin (q+k+1) → Fin k) :
    ∀ᵐ a : Fin n → ℝ ∂volume, ∀ y ∈ S, ∀ t : Fin k → ℝ,
      ¬ ∀ i, f (e i) (y (σ i)) + a (e i) = t (σ i) := by
  obtain ⟨D, g, hg, hS⟩ := hp
  have ha : ∀ᵐ a ∂volume, ∀ j : ℕ,
      offsetProjection e a ∉ tiedOffsets f e σ (g j) '' (D j ×ˢ univ) := by
    refine ae_all_iff.mpr fun j => offset_null e ?_
    obtain ⟨L, hL⟩ := hg j
    let d := Module.finrank ℝ (Fin (q+k+1) → ℝ)
    have hdim : (Module.finrank ℝ ((Fin q → ℝ) × (Fin k → ℝ)) : ℝ) < d := by
      simp [d, Module.finrank_prod]
    have hz := Real.hausdorffMeasure_of_finrank_lt hdim
    apply nonpos_iff_eq_zero.mp
    exact ((tiedOffsets_lipschitz f hf e σ hL).hausdorffMeasure_image_le
      (Nat.cast_nonneg d)).trans_eq (by rw [hz, Measure.coe_zero, Pi.zero_apply, mul_zero])
  filter_upwards [ha] with a h
  intro y hy t he
  obtain ⟨j, hj⟩ := mem_iUnion.mp (hS hy)
  obtain ⟨u, hu, rfl⟩ := hj
  apply h j
  refine ⟨(u,t), ⟨hu, mem_univ _⟩, ?_⟩
  funext i
  change t (σ i) - f (e i) (g j u (σ i)) = a (e i)
  exact sub_eq_iff_eq_add'.mpr (he i).symm

/-- Arbitrarily small constant offsets prevent q(k)+k+1 distinct labels
from attaining assigned thresholds at the members of any allowed k-tuple.
The same offsets work for every tuple length and every assignment. -/
theorem perturb_tuple_ties (S : ∀ k : ℕ, Set (Fin k → E)) (q : ℕ → ℕ)
    (hp : ∀ k, 0 < k → (S k).Nonempty → AdmitsParameters (S k) (q k))
    (f : Fin n → E → ℝ) (hf : ∀ i, LipschitzWith 1 (f i)) {ε : ℝ} (he : 0 < ε) :
    ∃ a : Fin n → ℝ, (∀ i, |a i| < ε) ∧ ∀ k : ℕ, 0 < k → ∀ y ∈ S k,
      ∀ (e : Fin (q k + k + 1) ↪ Fin n) (σ : Fin (q k + k + 1) → Fin k) (t : Fin k → ℝ),
        ¬ ∀ i, f (e i) (y (σ i)) + a (e i) = t (σ i) := by
  have hall : ∀ᵐ a : Fin n → ℝ ∂volume, ∀ k : ℕ, 0 < k →
      ∀ (e : Fin (q k + k + 1) ↪ Fin n) (σ : Fin (q k + k + 1) → Fin k),
      ∀ y ∈ S k, ∀ t : Fin k → ℝ,
        ¬ ∀ i, f (e i) (y (σ i)) + a (e i) = t (σ i) := by
    refine ae_all_iff.mpr fun k => ?_
    by_cases hk : 0 < k
    · rcases (S k).eq_empty_or_nonempty with hempty | hne
      · simp [hempty]
      simp only [hk, true_implies]
      exact ae_all_iff.mpr fun e => ae_all_iff.mpr fun σ =>
        tuple_ae (S k) (hp k hk hne) f hf e σ
    · simp [hk]
  obtain ⟨a, ha, hε⟩ := (dense_of_ae hall).exists_dist_lt 0 he
  rw [dist_zero_left, pi_norm_lt_iff he] at hε
  exact ⟨a, fun i => by simpa only [Real.norm_eq_abs] using hε i,
    fun k hk y hy e σ t => ha k hk e σ y hy t⟩

end BorsukParity
