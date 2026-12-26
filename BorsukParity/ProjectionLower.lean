module

public import BorsukParity.BalancedLower
public import BorsukParity.Chords
public import BasicResults.BorsukUlam

@[expose] public section

/-! The multiple lower bound of §24, using Borsuk–Ulam. We use
distance to the set of chord vectors starting in a given piece. This
defines the test functions on the entire space without having to extend
the two extreme projectors away from balanced directions. -/

open Set Metric BorsukFormal

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} {s n k : ℕ}

/-- Use the orthonormal coordinates of W to apply Ullrich's proof
of Borsuk–Ulam on Euclidean space. -/
theorem odd_zero [FiniteDimensional ℝ E] (W : Submodule ℝ E) (k : ℕ)
    (hk : k < Module.finrank ℝ W) (f : Fin k → W → ℝ)
    (cf : ∀ i, Continuous (f i)) (of' : ∀ i u, f i (-u) = -f i u) :
    ∃ u : W, ‖u‖ = 1 ∧ ∀ i, f i u = 0 := by
  let e := (stdOrthonormalBasis ℝ W).repr.symm
  let F (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ W))) (i : Fin k) := f i (e x)
  have hc : Continuous F := continuous_pi fun i => (cf i).comp e.continuous
  have ho : Function.Odd F := by
    intro x
    ext i
    simp [F,of']
  obtain ⟨u,hu,he⟩ := borsukUlam hk F hc.continuousOn ho
  exact ⟨e u,by simpa using hu,fun i => congrFun he i⟩

/-- For a diameter chord, the sign of an odd test separates the pieces
meeting one endpoint from the pieces meeting the other. -/
private theorem piece_test (hc : IsCompact X) {A : Set E}
    (hA : A ⊆ X) (hD : diam A < diam X) :
    ∃ f : E → ℝ, Continuous f ∧ (∀ u, f (-u) = -f u) ∧
      ∀ x ∈ X, ∀ y ∈ X, dist x y = diam X → f (x-y) = 0 → x ∉ A := by
  let S := (fun z : E × E => z.1 - z.2) '' (closure A ×ˢ X)
  have ha : closure A ⊆ X := closure_minimal hA hc.isClosed
  have hs : IsCompact S :=
    ((hc.of_isClosed_subset isClosed_closure ha).prod hc).image
      (continuous_fst.sub continuous_snd)
  refine ⟨fun u => infDist u S - infDist (-u) S,
    (continuous_infDist_pt S).sub ((continuous_infDist_pt S).comp continuous_neg),
    fun u => by simp, ?_⟩
  intro x hx y hy hd he hxa
  have hmem : x-y ∈ S := ⟨(x,y), ⟨subset_closure hxa,hy⟩,rfl⟩
  have hz : infDist (-(x-y)) S = 0 :=
    (sub_eq_zero.mp he).symm.trans (infDist_zero_of_mem hmem)
  obtain ⟨⟨v,w⟩,⟨hv,hw⟩,heq⟩ := (hs.isClosed.mem_iff_infDist_zero ⟨_,hmem⟩).mpr hz
  change v-w = -(x-y) at heq
  rw [neg_sub] at heq
  have hd' : dist v w = diam X := by rw [dist_eq_norm,heq,← dist_eq_norm,dist_comm,hd]
  have hyv := (chord_unique hd' (by rw [dist_comm]; exact hd : dist y x = diam X)
    (dist_le_diam_of_mem hc.isBounded (ha hv) hx)
    (dist_le_diam_of_mem hc.isBounded hy hw) heq).1
  have hle := dist_le_diam_of_mem (hc.isBounded.subset ha) (subset_closure hxa)
    (show y ∈ closure A from hyv ▸ hv)
  rw [diam_closure,hd] at hle
  exact hD.not_ge hle

omit [InnerProductSpace ℝ E] in
/-- A diameter pair avoiding the first k labels needs at least 2s
distinct labels among those that remain. -/
theorem lower_of_skipped_labels (hc : IsCompact X) (hs : 1 ≤ s)
    (hcov : StrictMultiCover X s n)
    (hskip : ∀ A : Fin n → Set E, (∀ i, A i ⊆ X ∧ diam (A i) < diam X) →
      ∃ x ∈ X, ∃ y ∈ X, dist x y = diam X ∧
        ∀ i : Fin n, i.val < k → x ∉ A i ∧ y ∉ A i) :
    2*s+k ≤ n := by
  obtain ⟨A,ha,hh⟩ := hcov
  obtain ⟨x,hx,y,hy,hd,skip⟩ := hskip A ha
  obtain ⟨e,he'⟩ := hh x hx
  obtain ⟨g,hg⟩ := hh y hy
  have heq (i j) : e i ≠ g j := by
    intro h
    have hle := dist_le_diam_of_mem (hc.isBounded.subset (ha (g j)).1)
      (show x ∈ A (g j) from h ▸ he' i) (hg j)
    exact (hle.trans_lt (ha _).2).ne hd
  let b := Sum.elim e g
  have hb : Function.Injective b := e.injective.sumElim g.injective heq
  have hl (i) : k ≤ (b i).val := by
    apply le_of_not_gt
    cases i with
    | inl j => exact fun h => (skip _ h).1 (he' j)
    | inr j => exact fun h => (skip _ h).2 (hg j)
  let b' (i) : Fin (n-k) := ⟨(b i).val-k, by have := hl i; omega⟩
  have hi : Function.Injective b' := by
    intro i j hij
    have h : (b i).val-k = (b j).val-k := congrArg Fin.val hij
    apply hb
    apply Fin.ext
    have := hl i
    have := hl j
    omega
  have hle := Fintype.card_le_of_injective b' hi
  simp only [Fintype.card_sum,Fintype.card_fin] at hle
  omega

/-- If any k odd tests can vanish together on a diameter chord, then the
first k pieces can be avoided simultaneously at both endpoints. -/
theorem lower_of_chord_zeros (hc : IsCompact X) (hs : 1 ≤ s)
    (hcov : StrictMultiCover X s n)
    (hz : ∀ f : Fin k → E → ℝ, (∀ i, Continuous (f i)) →
      (∀ i u, f i (-u) = -f i u) →
      ∃ x ∈ X, ∃ y ∈ X, dist x y = diam X ∧ ∀ i, f i (x-y) = 0) :
    2*s+k ≤ n := by
  apply lower_of_skipped_labels hc hs hcov
  intro A ha
  choose f cf odd avoid using fun i => piece_test hc (ha i).1 (ha i).2
  let F (i : Fin k) : E → ℝ := if h : i.val < n then f ⟨i.val,h⟩ else fun _ => 0
  obtain ⟨x,hx,y,hy,hd,he⟩ := hz F
    (fun i => by unfold F; split; exact cf _; exact continuous_const)
    (fun i u => by unfold F; split; exact odd _ _; simp)
  have skip (i : Fin n) (hi : i.val < k) : x ∉ A i ∧ y ∉ A i := by
    have h : f i (x-y) = 0 := by simpa [F,i.isLt] using he ⟨i,hi⟩
    exact ⟨avoid i x hx y hy hd h, avoid i y hy x hx ((dist_comm _ _).trans hd)
      (by rw [← neg_sub,odd,h,neg_zero])⟩
  exact ⟨x,hx,y,hy,hd,skip⟩

namespace ProjectorModel

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [FiniteDimensional ℂ V] [FiniteDimensional ℝ E] {p : V → E} {W : Submodule ℝ E}

private theorem projected_lower (h : ProjectorModel p)
    (hw : 2 ≤ Module.finrank ℝ W) (hs : 1 ≤ s)
    (hcov : StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n)
    (hz : ∀ f : Fin k → W → ℝ, (∀ i, Continuous (f i)) →
      (∀ i u, f i (-u) = -f i u) →
      ∃ u : W, ‖u‖ = 1 ∧ BalancedScore (p '' sphere (0 : V) 1) (u:E) ∧
        ∀ i, f i u = 0) : 2*s+k ≤ n := by
  let C := p '' sphere (0 : V) 1
  apply lower_of_chord_zeros (h.compact.image W.starProjection.continuous) hs hcov
  intro f cf of'
  obtain ⟨u,hu,hb,hf⟩ := hz (fun i u => f i (diam C • (u:E)))
    (fun i => (cf i).comp (continuous_const.smul continuous_subtype_val))
    (fun i u => by simp [of'])
  have hn : (u:E) ≠ 0 := norm_ne_zero_iff.mp ((show ‖(u:E)‖ = 1 from hu).trans_ne one_ne_zero)
  obtain ⟨x,hx,y,hy,hd,a,he⟩ := h.balanced_chord hn hb
  have ha : a ≠ 0 := fun h => hn (by rw [he,h,zero_smul])
  have hm := (W.smul_mem_iff ha).mp (show a • (x-y) ∈ W by rw [← he]; exact u.property)
  have hp : W.starProjection x - W.starProjection y = x-y :=
    (map_sub W.starProjection x y).symm.trans (Submodule.starProjection_eq_self_iff.mpr hm)
  refine ⟨_,mem_image_of_mem _ hx,_,mem_image_of_mem _ hy,?_,?_⟩
  · rw [dist_eq_norm,hp,← dist_eq_norm,hd,h.projection_diam hw]
  have hh := congrArg norm he
  rw [norm_smul,Real.norm_eq_abs,← dist_eq_norm,hd,show ‖(u:E)‖ = 1 from hu] at hh
  intro i
  have hi := hf i
  rw [hp]
  rw [he,smul_smul] at hi
  rcases lt_or_gt_of_ne ha with hl|hl
  · rw [abs_of_neg hl] at hh
    rw [show diam C * a = -1 by unfold C; linarith, neg_one_smul,of'] at hi
    exact neg_eq_zero.mp hi
  · rw [abs_of_pos hl] at hh
    rwa [show diam C * a = 1 by unfold C; linarith,one_smul] at hi

/-- One odd coordinate balances the support. All others exclude labels. -/
theorem projection_lower (h : ProjectorModel p)
    (hw : 2 ≤ Module.finrank ℝ W) (hs : 1 ≤ s)
    (hcov : StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n) :
    2*s + Module.finrank ℝ W - 2 ≤ n := by
  let k := Module.finrank ℝ W - 2
  suffices 2*s+k ≤ n by unfold k at this; omega
  apply h.projected_lower hw hs hcov
  intro f cf odd
  obtain ⟨g,cg,og,bg⟩ := h.imbalance
  let F : Fin (k+1) → W → ℝ := Fin.cons (fun u : W => g u) f
  have cF : ∀ i, Continuous (F i) := by
    intro i
    cases i using Fin.cases with
    | zero => simpa [F, Function.comp_def] using cg.comp (continuous_subtype_val (p := fun x => x ∈ W))
    | succ i => simpa [F] using cf i
  have oF : ∀ i u, F i (-u) = -F i u := by
    intro i u
    cases i using Fin.cases with
    | zero => simp [F,og]
    | succ i => simp [F,odd]
  obtain ⟨u,hu,hz⟩ := odd_zero W _ (by unfold k; omega : k+1 < Module.finrank ℝ W) F cF oF
  exact ⟨u,hu,bg _ (by simpa [F] using hz 0),fun i => by simpa [F] using hz i.succ⟩

/-- Balanced projections admit one more test, giving the matching lower
bound for the balanced cover. -/
theorem balanced_iff (h : ProjectorModel p)
    (hb : ∀ u ∈ W, BalancedScore (p '' sphere (0 : V) 1) u)
    (hw : 2 ≤ Module.finrank ℝ W) (hs : 1 ≤ s) :
    StrictMultiCover (W.starProjection '' (p '' sphere (0 : V) 1)) s n ↔
      2*s + Module.finrank ℝ W - 1 ≤ n := by
  constructor
  · intro hcov
    have hh := h.projected_lower (k := Module.finrank ℝ W - 1) hw hs hcov
      (fun f cf of' => by
        obtain ⟨u,hu,hf⟩ := odd_zero W _ (by omega) f cf of'
        exact ⟨u,hu,hb _ u.property,hf⟩)
    omega
  · intro hn
    have hp : 0 < diam (p '' sphere (0 : V) 1) := by
      nlinarith [h.diam_sq, diam_nonneg (s := p '' sphere (0 : V) 1)]
    rw [← coverBelow_diam, h.projection_diam hw]
    exact (balanced_cover h.compact hp hb hs).pad hp (by omega)

end ProjectorModel
end BorsukParity
