module

public import BorsukParity.CompactPolar
public import BorsukParity.PatchPolars

@[expose] public section

/-! Passing a joint estimate on two opposite patches from finite sets
to compact sets. Both families of sampled contacts can be realized in a
single finite subset containing all their defining diameter chords. -/

open Set Metric MeasureTheory
open scoped InnerProductSpace

namespace BorsukParity

variable {E : Type*} [NormedAddCommGroup E] {A B X Y : Set E} {z : E} {r P : ℝ}

theorem patchContacts_mono (h : X ⊆ Y) : patchContacts X z r ⊆ patchContacts Y z r := by
  rintro _ ⟨x,y,a,hxy,hz,ha,rfl⟩
  exact ⟨⟨x,h x.property⟩,⟨y,h y.property⟩,⟨a,h a.property⟩,hxy,hz,ha,rfl⟩

theorem realize_finite_contacts (hA : A.Finite) (h : A ⊆ patchContacts X z r) :
    ∃ Y ⊆ X, Y.Finite ∧ A ⊆ patchContacts Y z r := by
  have : Finite A := hA.to_subtype
  have hw (u : A) : ∃ x y a : X, dist (x:E) y = 1 ∧ dist ((x:E)-y) z ≤ r ∧
      dist (x:E) a = 1 ∧ (x:E)-a = (u:E) := h u.property
  choose x y a H using hw
  let D (g : A → X) := Set.range (fun u => (g u:E))
  let Y := D x ∪ D y ∪ D a
  have hd (g : A → X) : D g ⊆ X := by rintro _ ⟨u,rfl⟩; exact (g u).property
  refine ⟨Y, union_subset (union_subset (hd x) (hd y)) (hd a),
    ((finite_range _).union (finite_range _)).union (finite_range _), ?_⟩
  intro u hu
  let i : A := ⟨u,hu⟩
  exact ⟨⟨x i,Or.inl (Or.inl ⟨i,rfl⟩)⟩, ⟨y i,Or.inl (Or.inr ⟨i,rfl⟩)⟩,
    ⟨a i,Or.inr ⟨i,rfl⟩⟩, H i⟩

variable [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {μ : Measure (Directions E)} [IsProbabilityMeasure μ]
  {ν : ∀ p : Directions E, Measure (TangentDirections p)} {d K : ℝ}

/-- The lower bound applies to the sum. Each end can contribute a
different amount as the two finite samples vary independently. -/
theorem polar_pair_bound_of_finite (hd : 1 < d) (hK : 0 ≤ K)
    (hlaw : ∀ p, HasCotangentLaw μ p (ν p) d K)
    (hA : IsCompact A) (hB : IsCompact B) (na : A.Nonempty) (nb : B.Nonempty)
    (p q : Directions E) (hp : ∀ a ∈ A, 0 < ⟪(p:E),a⟫_ℝ) (hq : ∀ b ∈ B, 0 < ⟪(q:E),b⟫_ℝ)
    (hf : ∀ F ⊆ A, F.Finite → F.Nonempty → ∀ G ⊆ B, G.Finite → G.Nonempty →
      P ≤ μ.real (positivePolar F) + μ.real (positivePolar G)) :
    P ≤ μ.real (positivePolar A) + μ.real (positivePolar B) := by
  rw [← sub_le_iff_le_add]
  apply polar_bound_of_finite hd hK (hlaw p) hA na hp
  intro F hF fF nF
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply polar_bound_of_finite hd hK (hlaw q) hB nb hq
  intro G hG fG nG
  rw [sub_le_iff_le_add']
  exact hf F hF fF nF G hG fG nG

/-- The finite-set estimate required for the paired probability. -/
def PairedPatchBound (μ : Measure (Directions E)) (r P : ℝ) : Prop :=
  ∀ Y : Set E, Y.Finite → diam Y = 1 → ∀ z : E, ‖z‖^2 + r^2 = 1 →
    (patchContacts Y z r).Nonempty →
    P ≤ μ.real (positivePolar (patchContacts Y z r)) +
        μ.real (positivePolar (patchContacts Y (-z) r))

theorem compact_pair_of_finite (hd : 1 < d) (hK : 0 ≤ K)
    (hlaw : ∀ p, HasCotangentLaw μ p (ν p) d K)
    (hr : r ≤ 1/8) (hp : PairedPatchBound μ r P)
    (hX : IsCompact X) (hdiam : diam X = 1) (hz : ‖z‖^2 + r^2 = 1)
    (hne : (patchContacts X z r).Nonempty) :
    P ≤ μ.real (positivePolar (patchContacts X z r)) +
        μ.real (positivePolar (patchContacts X (-z) r)) := by
  have hpos {y : E} (u v : E) (hu : u ∈ patchContacts X y r)
      (hv : v ∈ patchContacts X y r) : 0 < ⟪u,v⟫_ℝ := by
    have hs := pow_le_pow_left₀ dist_nonneg
      ((patchContacts_dist hX hdiam u hu v hv).trans (show 1+2*r ≤ 5/4 by linarith)) 2
    rw [dist_eq_norm,norm_sub_sq_real,patchContacts_unit _ hu,patchContacts_unit _ hv] at hs
    linarith
  obtain ⟨u,hu,hu'⟩ := common_patch_chord hne
  refine polar_pair_bound_of_finite hd hK hlaw (compact_patchContacts hX _ _)
    (compact_patchContacts hX _ _) hne ⟨-u,hu'⟩ ⟨u,patchContacts_unit _ hu⟩
    ⟨-u,patchContacts_unit _ hu'⟩ (fun _ hv => hpos _ _ hu hv) (fun _ hv => hpos _ _ hu' hv) ?_
  intro F hF fF nF G hG fG _
  obtain ⟨U,hU,fU,iU⟩ := realize_finite_contacts fF hF
  obtain ⟨V,hV,fV,iV⟩ := realize_finite_contacts fG hG
  have iF := iU.trans (patchContacts_mono (subset_union_left (s := U) (t := V)))
  have iG := iV.trans (patchContacts_mono (subset_union_right (s := U) (t := V)))
  have hn := nF.mono iF
  have hd' : diam (U ∪ V) = 1 := by
    obtain ⟨_,x,y,_,hxy,_⟩ := hn
    exact le_antisymm ((diam_mono (union_subset hU hV) hX.isBounded).trans_eq hdiam)
      (hxy ▸ dist_le_diam_of_mem (fU.union fV).isBounded x.property y.property)
  exact (hp _ (fU.union fV) hd' z hz hn).trans (add_le_add
    (measureReal_mono fun _ hw v hv => hw v (iF hv))
    (measureReal_mono fun _ hw v hv => hw v (iG hv)))

theorem patch_probability_of_finite_pair (hd : 1 < d) (hK : 0 ≤ K)
    (hlaw : ∀ p, HasCotangentLaw μ p (ν p) d K)
    (hr : r ≤ 1/8) (hp : PairedPatchBound μ r P) (hp' : P ≤ 1)
    {θ : ℝ} (hθ : θ^2+r^2 = 1)
    (hX : IsCompact X) (hdiam : diam X = 1) (e : Directions E) :
    μ.real {w | badPatch X θ r w e} ≤ 1-P := by
  by_cases hne : (patchContacts X (θ • (e:E)) r).Nonempty
  · rw [badPatch_probability μ hX hdiam e hne]
    exact sub_le_sub_left (compact_pair_of_finite hd hK hlaw hr hp hX hdiam
      (by rw [norm_smul,Real.norm_eq_abs,e.property,mul_one,sq_abs]; exact hθ) hne) _
  · have he : {w | badPatch X θ r w e} = ∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro w ⟨⟨x,y,a,hxy,hz,ha,_⟩,_⟩
      exact hne ⟨_,x,y,a,hxy,hz,ha.trans hdiam,rfl⟩
    rw [he, measureReal_empty]
    exact sub_nonneg.mpr hp'

end BorsukParity
