module

public import BorsukParity.Chords
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Tactic.Choose

@[expose] public section

open Set Metric MeasureTheory MeasureTheory.Measure
open scoped MeasureTheory

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {X H : Set E} {D ε : ℝ} {n d : ℕ}

/-- Endpoints of diameter chords have zero ambient Hausdorff measure.
The first endpoint is a contraction on the set of oriented chord vectors,
which is contained in the sphere of radius D. -/
theorem diameter_endpoints_null [MeasurableSpace E] [BorelSpace E]
    (hD : 0 < D) (hX : IsCompact X) (hdiam : diam X ≤ D)
    (hsub : H ⊆ X) (hend : ∀ x ∈ H, ∃ y ∈ X, dist x y = D) :
    μH[Module.finrank ℝ E] H = 0 := by
  let T : Set E := {u | ∃ x y : E, x ∈ H ∧ y ∈ X ∧ dist x y = D ∧ x - y = u}
  have hT (u : E) (hu : u ∈ T) :
      ∃ x y : E, x ∈ H ∧ y ∈ X ∧ dist x y = D ∧ x - y = u := hu
  choose! x y hx hy hxy hvec using hT
  have hdist {a b : E} (ha : a ∈ H) (hb : b ∈ X) : dist a b ≤ D :=
    (dist_le_diam_of_mem hX.isBounded (hsub ha) hb).trans hdiam
  have hLip : LipschitzOnWith 1 x T := by
    apply LipschitzOnWith.of_dist_le_mul
    intro u hu v hv
    have h := (chord_contraction (hxy u hu) (hxy v hv)
      (hdist (hx u hu) (hy v hv)) (hdist (hx v hv) (hy u hu))).1
    rw [hvec u hu, hvec v hv] at h
    simpa using (sq_le_sq₀ dist_nonneg dist_nonneg).mp
      ((le_add_of_nonneg_right (sq_nonneg _)).trans h)
  have him : H ⊆ x '' T := by
    intro a ha
    obtain ⟨b, hb, hab⟩ := hend a ha
    have ht : a - b ∈ T := ⟨a, b, ha, hb, hab, rfl⟩
    exact ⟨a - b, ht, (chord_unique (hxy _ ht) hab (hdist (hx _ ht) hb)
      (hdist ha (hy _ ht)) (hvec _ ht)).1⟩
  have hs : T ⊆ sphere (0 : E) D := by
    rintro _ ⟨a, b, _, _, hab, rfl⟩
    rw [mem_sphere, dist_zero_right, ← dist_eq_norm, hab]
  have hz := measure_mono_null hs
    (addHaar_sphere_of_ne_zero μH[Module.finrank ℝ E] 0 hD.ne')
  apply measure_mono_null him
  exact nonpos_iff_eq_zero.mp ((hLip.hausdorffMeasure_image_le
    (by positivity : (0 : ℝ) ≤ Module.finrank ℝ E)).trans_eq (by rw [hz, mul_zero]))

/-- The differences on a tuple of distinct labels can be prescribed freely. -/
private def differenceMap (e : Fin (d+1) ↪ Fin n) : (Fin n → ℝ) →ₗ[ℝ] (Fin d → ℝ) where
  toFun a j := a (e j.succ) - a (e 0)
  map_add' a b := by
    funext j
    simp only [Pi.add_apply]
    ring
  map_smul' t a := by
    funext j
    simp [mul_sub]

private theorem differenceMap_surjective (e : Fin (d+1) ↪ Fin n) :
    Function.Surjective (differenceMap e) := by
  intro b
  let v : Fin (d+1) → ℝ := Fin.cases 0 b
  let a := Function.extend e v (fun _ => 0)
  refine ⟨a, ?_⟩
  funext j
  change a (e j.succ) - a (e 0) = b j
  simp [a, e.injective.extend_apply, v]

/-- Arbitrarily small constant perturbations avoid every simultaneous
tie among d+1 distinct labels on a compact set of diameter endpoints. -/
theorem perturb_ties (hd : Module.finrank ℝ E = d) (hD : 0 < D)
    (hX : IsCompact X) (hdiam : diam X ≤ D) (hH : IsCompact H) (hsub : H ⊆ X)
    (hend : ∀ x ∈ H, ∃ y ∈ X, dist x y = D)
    (f : Fin n → E → ℝ) (hf : ∀ i, LipschitzWith 1 (f i)) (he : 0 < ε) :
    ∃ a : Fin n → ℝ, (∀ i, |a i| < ε) ∧ ∀ x ∈ H, ∀ e : Fin (d+1) ↪ Fin n,
      ¬ ∀ j, f (e j) x + a (e j) = f (e 0) x + a (e 0) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hnull := diameter_endpoints_null hD hX hdiam hsub hend
  rw [hd] at hnull
  let g := fun (e : Fin (d+1) ↪ Fin n) (x : E) (j : Fin d) => f (e 0) x - f (e j.succ) x
  have hg (e) : LipschitzWith (1+1) (g e) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    apply (dist_pi_le_iff (by positivity)).mpr
    exact fun j => ((hf (e 0)).sub (hf (e j.succ))).dist_le_mul x y
  let U := fun e => (differenceMap e) ⁻¹' (g e '' H)ᶜ
  have hopen (e) : IsOpen (U e) :=
    (hH.image (hg e).continuous).isClosed.isOpen_compl.preimage
      (differenceMap e).continuous_of_finiteDimensional
  have hdense (e) : Dense (U e) := by
    have hz : μH[Module.finrank ℝ (Fin d → ℝ)] (g e '' H) = 0 := by
      rw [Module.finrank_pi, Fintype.card_fin]
      exact nonpos_iff_eq_zero.mp (((hg e).hausdorffMeasure_image_le
        (by positivity : (0 : ℝ) ≤ d) H).trans_eq (by rw [hnull, mul_zero]))
    have h := interior_eq_empty_iff_dense_compl.mp (interior_eq_empty_of_null hz)
    exact h.preimage ((differenceMap e).isOpenMap_of_finiteDimensional
      (differenceMap_surjective e))
  obtain ⟨a, ha, hε⟩ := (dense_iInter_of_isOpen hopen hdense).exists_dist_lt 0 he
  rw [dist_zero_left, pi_norm_lt_iff he] at hε
  refine ⟨a, fun i => by simpa only [Real.norm_eq_abs] using hε i, ?_⟩
  intro x hx e ht
  apply (mem_iInter.mp ha e)
  refine ⟨x, hx, ?_⟩
  funext j
  change f (e 0) x - f (e j.succ) x = a (e j.succ) - a (e 0)
  linarith only [ht j.succ]

end BorsukParity
