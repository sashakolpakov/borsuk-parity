module

public import BorsukParity.ProjectionLower

@[expose] public section

open Set Metric

namespace BorsukParity

/-- At each unit direction choose any representative from a compact relation.
If opposite fibres are a diameter apart, the usual Borsuk–Ulam counting
argument applies even when the representatives have no continuous selection. -/
theorem lower_of_antipodal_labels {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (W : Submodule ℝ E)
    {X : Set E} {s n : ℕ} (hc : IsCompact X) (hs : 1 ≤ s)
    (hw : 1 ≤ Module.finrank ℝ W) (hcov : StrictMultiCover X s n)
    (S : Set (W × E)) (hS : IsCompact S)
    (hex : ∀ u : W, ‖u‖ = 1 → ∃ x ∈ X, (u,x) ∈ S)
    (hsep : ∀ (u : W) (x y : E), (u,x) ∈ S → (-u,y) ∈ S → dist x y = diam X) :
    2*s + Module.finrank ℝ W - 1 ≤ n := by
  let k := Module.finrank ℝ W - 1
  suffices 2*s+k ≤ n by unfold k at this; omega
  apply lower_of_skipped_labels hc hs hcov
  intro A ha
  -- A label occurs at u when some representative is in the closed piece.
  let L (i : Fin n) := Prod.fst '' (S ∩ Prod.snd ⁻¹' closure (A i))
  have hL (i) : IsCompact (L i) :=
    (hS.inter_right (isClosed_closure.preimage continuous_snd)).image continuous_fst
  let f (i : Fin n) (u : W) := infDist u (L i) - infDist (-u) (L i)
  have cf (i) : Continuous (f i) :=
    (continuous_infDist_pt _).sub ((continuous_infDist_pt _).comp continuous_neg)
  have odd (i u) : f i (-u) = -f i u := by simp [f]
  -- At a zero, presence of this label on either side forces it on both.
  have avoid (i u x) (hx : (u,x) ∈ S) (he : f i u = 0) : x ∉ A i := by
    intro hxa
    have hu : u ∈ L i := ⟨(u,x),⟨hx,subset_closure hxa⟩,rfl⟩
    have hz : infDist (-u) (L i) = 0 :=
      (sub_eq_zero.mp he).symm.trans (infDist_zero_of_mem hu)
    obtain ⟨⟨v,y⟩,⟨hy,hyc⟩,hv⟩ := ((hL i).isClosed.mem_iff_infDist_zero ⟨_,hu⟩).mpr hz
    change v = -u at hv
    subst v
    have hb := hc.isBounded.subset (closure_minimal (ha i).1 hc.isClosed)
    have hle := dist_le_diam_of_mem hb (subset_closure hxa) (show y ∈ closure (A i) from hyc)
    rw [diam_closure,hsep u x y hx hy] at hle
    exact (ha i).2.not_ge hle
  let F (i : Fin k) : W → ℝ := if h : i.val < n then f ⟨i.val,h⟩ else fun _ => 0
  obtain ⟨u,hu,he⟩ := odd_zero W k (by unfold k; omega) F
    (fun i => by unfold F; split; exact cf _; exact continuous_const)
    (fun i u => by unfold F; split; exact odd _ _; simp)
  obtain ⟨x,hx,hxu⟩ := hex u hu
  obtain ⟨y,hy,hyu⟩ := hex (-u) (by simpa using hu)
  refine ⟨x,hx,y,hy,hsep u x y hxu hyu,?_⟩
  intro i hi
  have hz : f i u = 0 := by simpa [F,i.isLt] using he ⟨i,hi⟩
  exact ⟨avoid i u x hxu hz, avoid i (-u) y hyu (by rw [odd,hz,neg_zero])⟩

end BorsukParity
