/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FibreDimension/DegreeStratification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.SpreadingOut.FlatModel.Packaged
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Finite
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Relative
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import SchemeTheory.MoreOnFlatness.SubschemeLimitQcqs
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Finrank
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcLocalAtTarget
public import SchemeTheory.MoreOnMorphisms.EtaleLocalizationQuasiFinite.Decomposition
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.Degree
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings

/-!
# Stratification of the base by the degree of a flat locally quasi-finite morphism

Let `f : X ⟶ S` be separated, flat, locally of finite presentation and locally quasi-finite, with
universally bounded fibres. There are closed subsets `∅ = Z₋₁ ⊆ Z₀ ⊆ … ⊆ Zₙ = S` such that, for a
morphism `T ⟶ S`, the projection `X ×_S T ⟶ T` is finite locally free of degree `r` if and only if
the image of `T` lies in `Zᵣ ∖ Zᵣ₋₁` (Tag 07RY). If `f` is quasi-finite, possibly with unbounded
degrees, there is such an infinite filtration, and the strata are subschemes of `S` with
quasi-compact inclusion (Tag 07RZ).

## Main results

* `AlgebraicGeometry.isClosed_fiber_rank_lt`: the degree of the fibres is lower semicontinuous.
* `AlgebraicGeometry.existsUnique_rank_of_bounded_fiber`: a bounded fibre has a unique degree.
* `AlgebraicGeometry.finite_open_rank_le_of_field`: the degree of an open subscheme of a finite
  scheme over a field is at most the degree of the scheme.
* `AlgebraicGeometry.finiteLocallyFreeOfRank_residueFiber_baseChange` and
  `AlgebraicGeometry.rank_of_constant_fiber_rank`: degrees of a morphism, its base changes and its
  fibres.

## References

* [Stacks Project, Definition 29.49.1 (Tag 02KA)](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Lemma 29.49.2 (Tag 02KB)](https://stacks.math.columbia.edu/tag/02KB)
* [Stacks Project, Lemma 35.23.20 (Tag 02L5)](https://stacks.math.columbia.edu/tag/02L5)
* [Stacks Project, Definition 37.35.1 (Tag 02LE)](https://stacks.math.columbia.edu/tag/02LE)
* [Stacks Project, Lemma 37.41.6 (Tag 02LP)](https://stacks.math.columbia.edu/tag/02LP)
* [Stacks Project, Definition 29.58.1 (Tag 03J4)](https://stacks.math.columbia.edu/tag/03J4)
* [Stacks Project, Lemma 29.58.5 (Tag 03J7)](https://stacks.math.columbia.edu/tag/03J7)
* [Stacks Project, Lemma 29.58.9 (Tag 03JA)](https://stacks.math.columbia.edu/tag/03JA)
* [Stacks Project, Lemma 29.49.5 (Tag 04MH)](https://stacks.math.columbia.edu/tag/04MH)
* [Stacks Project, Lemma 29.23.2 (Tag 054J)](https://stacks.math.columbia.edu/tag/054J)
* [Stacks Project, Lemma 32.8.8 (Tag 06AC)](https://stacks.math.columbia.edu/tag/06AC)
* [Stacks Project, Lemma 37.45.3 (Tag 07RY)](https://stacks.math.columbia.edu/tag/07RY)
* [Stacks Project, Lemma 37.45.4 (Tag 07RZ)](https://stacks.math.columbia.edu/tag/07RZ)
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Morphisms AlgebraicGeometry.ConnectedComponentSection

universe u

namespace AlgebraicGeometry

/-- Precomposition with an isomorphism does not change the rank of a finite locally free
morphism. -/
public lemma rank_comp_iso {X Y S : Scheme.{u}} (e : X ≅ Y) (f : Y ⟶ S) (r : ℕ) :
    IsFiniteLocallyFreeOfRank f r ↔ IsFiniteLocallyFreeOfRank (e.hom ≫ f) r :=
  (MorphismProperty.cancel_left_of_respectsIso
    (P := IsFiniteLocallyFreeOfRank.property.{u} r) e.hom f).symm

/-- A property invariant under isomorphisms does not distinguish the two projections of a fibre
product. -/
private lemma prop_pullback_symm_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) :
    P (pullback.fst g f) ↔ P (pullback.snd f g) := by
  have he : (pullbackSymmetry f g).hom ≫ pullback.fst g f = pullback.snd f g := by simp
  rw [← he]
  exact (MorphismProperty.cancel_left_of_respectsIso (P := P)
    (pullbackSymmetry f g).hom (pullback.fst g f)).symm

/-- The rank of a restriction to an open of the base is the rank of the base change along the
inclusion of that open. -/
private lemma rank_pullback_snd_ι_of_restrict {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens)
    (r : ℕ) (h : IsFiniteLocallyFreeOfRank (f ∣_ U) r) :
    IsFiniteLocallyFreeOfRank (pullback.snd f U.ι) r := by
  have he : (pullbackRestrictIsoRestrict f U).hom ≫ (f ∣_ U) = pullback.snd f U.ι := by simp
  rw [← he]
  exact (rank_comp_iso (pullbackRestrictIsoRestrict f U) (f ∣_ U) r).mp h

/-- The two projections of a fibre product carry the same rank data. -/
public lemma rank_pullback_symmetry {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (r : ℕ) :
    IsFiniteLocallyFreeOfRank (pullback.fst g f) r ↔
      IsFiniteLocallyFreeOfRank (pullback.snd f g) r :=
  prop_pullback_symm_iff (IsFiniteLocallyFreeOfRank.property.{u} r) f g

/-- The rank of a finite locally free morphism is inherited by its base changes. -/
private lemma rank_pullback_snd {X S T : Scheme.{u}} {f : X ⟶ S} (g : T ⟶ S) {r : ℕ}
    (h : IsFiniteLocallyFreeOfRank f r) : IsFiniteLocallyFreeOfRank (pullback.snd f g) r := by
  let := h
  exact IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback f g)

/-- Fixed ranks over a field agree, as both are the dimension of global sections. -/
public lemma finiteLocallyFree_rank_unique
    {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (r t : ℕ)
    (hr : IsFiniteLocallyFreeOfRank f r)
    (ht : IsFiniteLocallyFreeOfRank f t) : r = t := by
  have : IsFiniteLocallyFreeOfRank f r := hr
  have : IsFiniteLocallyFreeOfRank f t := ht
  exact (finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank f r).2.symm.trans
    (finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank f t).2

/-- For a closed immersion between finite locally free schemes over a field, the surjection on
global sections forces `n ≤ m` for the degrees, and if moreover `m ≤ n` the dimensions agree, so the
surjection is injective and the closed immersion is an isomorphism. -/
private lemma closedImmersion_rank_le_and_isIso
    {k : Type u} [Field k] {Z V : Scheme.{u}}
    (p : Z ⟶ Spec (.of k)) (i : V ⟶ Z) (m n : ℕ)
    (hm : IsFiniteLocallyFreeOfRank p m)
    (hn : IsFiniteLocallyFreeOfRank (i ≫ p) n)
    (hclosed : IsClosedImmersion i) : n ≤ m ∧ (m ≤ n → IsIso i) := by
  have : IsFiniteLocallyFreeOfRank p m := hm
  have : IsFiniteLocallyFreeOfRank (i ≫ p) n := hn
  have : IsAffine Z := isAffine_of_isAffineHom p
  have : IsAffine V := isAffine_of_isAffineHom (i ≫ p)
  have : IsClosedImmersion i := hclosed
  let : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop).hom.toAlgebra
  let : Algebra k Γ(V, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ (i ≫ p).appTop).hom.toAlgebra
  let φ : Γ(Z, ⊤) →ₐ[k] Γ(V, ⊤) := {
    toRingHom := i.appTop.hom
    commutes' := fun x ↦ rfl }
  have hsurj : Function.Surjective φ := (IsClosedImmersion.isAffine_surjective_of_isAffine i).2
  obtain ⟨_, hm⟩ := finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank (k := k) p m
  obtain ⟨_, hn⟩ := finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank (k := k) (i ≫ p) n
  have hle := φ.toLinearMap.finrank_le_finrank_of_surjective hsurj
  exact ⟨hn ▸ hm ▸ hle, fun hmn ↦ IsClosedImmersion.isIso_of_injective_of_isAffine
    ((φ.toLinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (le_antisymm (hm.trans_le (hmn.trans_eq hn.symm)) hle)).mpr hsurj)⟩

/-- An open immersion into a finite scheme over a field has degree at most that of the ambient
scheme: the ambient scheme is discrete, so the open immersion is also closed, and its map on global
sections is surjective. -/
public lemma finite_open_rank_le_of_field
    {k : Type u} [Field k] {A B : Scheme.{u}} (i : B ⟶ A)
    (p : A ⟶ Spec (.of k)) (r s : ℕ)
    [IsOpenImmersion i] [IsFinite p]
    (hr : IsFiniteLocallyFreeOfRank p r)
    (hs : IsFiniteLocallyFreeOfRank (i ≫ p) s) : s ≤ r := by
  have : IsFiniteLocallyFreeOfRank p r := hr
  have : IsFiniteLocallyFreeOfRank (i ≫ p) s := hs
  have : IsArtinianScheme A := {
    toIsLocallyArtinian := IsLocallyArtinian.of_locallyQuasiFinite p
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace p
  }
  have : DiscreteTopology A :=
    IsArtinianScheme.iff_isNoetherian_and_discreteTopology.mp inferInstance |>.2
  have hclosed : IsClosedImmersion i := .of_isPreimmersion i
    (isClosed_discrete (Set.range i.base))
  exact (closedImmersion_rank_le_and_isIso p i r s hr hs hclosed).1

/-- The spectrum of the residue field at a point of an open subscheme maps into that open subscheme,
compatibly with the canonical morphism to the whole scheme, with the point as image. -/
private lemma residueField_lift_to_open
    {S : Scheme.{u}} (U : S.Opens) (s : S) (hs : s ∈ U) :
    ∃ (g : Spec (S.residueField s) ⟶ U),
      g ≫ U.ι = S.fromSpecResidueField s ∧
        Set.range g.base = {⟨s, hs⟩} := by
  have hsub : Set.range (S.fromSpecResidueField s).base ⊆ Set.range U.ι.base := by
    rw [Scheme.range_fromSpecResidueField, Scheme.Opens.range_ι]
    exact Set.singleton_subset_iff.mpr hs
  let g := IsOpenImmersion.lift U.ι (S.fromSpecResidueField s) hsub
  refine ⟨g, IsOpenImmersion.lift_fac U.ι (S.fromSpecResidueField s) hsub, ?_⟩
  have hg (t : Spec (S.residueField s)) : g t = ⟨s, hs⟩ := by
    apply U.ι.isEmbedding.injective
    rw [← Scheme.Hom.comp_apply, IsOpenImmersion.lift_fac U.ι
      (S.fromSpecResidueField s) hsub]
    simp
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact hg t
  · intro hx
    have ht : Nonempty (Spec (S.residueField s)) := by
      have hne : (Set.range (S.fromSpecResidueField s).base).Nonempty := by
        rw [Scheme.range_fromSpecResidueField]
        exact Set.singleton_nonempty _
      obtain ⟨_, t, _⟩ := hne
      exact ⟨t⟩
    exact ⟨Classical.choice ht, by simpa [hg] using hx.symm⟩

/-- Complementary opens have complementary underlying sets. -/
private lemma isCompl_coe_of_isCompl {Y : Scheme.{u}} {W V : Y.Opens} (hc : IsCompl W V) :
    IsCompl (W : Set Y) (V : Set Y) :=
  ⟨Opens.coe_disjoint.mpr hc.disjoint, codisjoint_iff.mpr (by
    change (W : Set Y) ∪ V = Set.univ
    simpa only [Opens.coe_sup, Opens.coe_top] using
      congrArg (fun a : Y.Opens ↦ (a : Set Y)) hc.sup_eq_top)⟩

/-- For a complementary pair of opens, the inclusion of either one is a closed immersion: its range
is the complement of the other, which is closed. -/
private lemma isClosedImmersion_ι_of_isCompl {Y : Scheme.{u}} {W V : Y.Opens}
    (hc : IsCompl W V) : IsClosedImmersion V.ι := by
  refine .of_isPreimmersion V.ι ?_
  rw [Scheme.Opens.range_ι, ← (isCompl_coe_of_isCompl hc).compl_eq]
  exact W.isOpen.isClosed_compl

/-- If a complementary pair of opens of the source has the first one with empty fibre over a point,
the fibre of the second one over that point is the whole fibre. -/
private theorem fiberMapOfCompl_isIso {B S : Scheme.{u}} (g : B ⟶ S) (s : S)
    (W V : B.Opens) (hcompl : IsCompl W V)
    (hW : IsEmpty ((W.ι ≫ g).fiber s)) :
    IsIso (fiberMapOfSourceHom V.ι g s) := by
  have hcover : (W : Set B) ∪ (V : Set B) = Set.univ :=
    (isCompl_coe_of_isCompl hcompl).sup_eq_top
  have hsurj : Function.Surjective (fiberMapOfSourceHom V.ι g s).base := by
    intro z
    let b := (g.fiberHomeo s z).1
    have hgb : g b = s := (g.fiberHomeo s z).2
    have hb : b ∈ (W : Set B) ∪ (V : Set B) := by rw [hcover]; simp
    rcases hb with hWb | hVb
    · exact (hW.false (((W.ι ≫ g).fiberHomeo s).symm ⟨⟨b, hWb⟩, hgb⟩)).elim
    · let zV : (V.ι ≫ g).fiber s := ((V.ι ≫ g).fiberHomeo s).symm ⟨⟨b, hVb⟩, hgb⟩
      refine ⟨zV, ?_⟩
      apply (g.fiberHomeo s).injective
      apply Subtype.ext
      change g.fiberι s ((fiberMapOfSourceHom V.ι g s).base zV) = g.fiberι s z
      have hmap := congrArg (fun k : _ ⟶ B ↦ k.base zV)
        (fiberMapOfSourceHom_fiberι V.ι g s)
      calc
        g.fiberι s ((fiberMapOfSourceHom V.ι g s).base zV) =
            V.ι ((V.ι ≫ g).fiberι s zV) := by
              simpa only [Scheme.Hom.comp_apply] using hmap
        _ = b := congrArg V.ι (Scheme.Hom.fiberι_fiberHomeo_symm _ _ _)
        _ = g.fiberι s z := by simp [b, Scheme.Hom.fiberHomeo_apply]
  have : IsOpenImmersion (fiberMapOfSourceHom V.ι g s) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (fiberMapOfSourceHom_isPullback V.ι g s).flip inferInstance
  have : Epi (fiberMapOfSourceHom V.ι g s).base :=
    (TopCat.epi_iff_surjective _).2 hsurj
  exact IsOpenImmersion.isIso _

/-- The residue-field fibre degree is inherited by a base change at every point lying over a point
of the original base. -/
private lemma rank_on_basechanged_fiber
    {X S B T : Scheme.{u}} {f : X ⟶ S} {g : T ⟶ S}
    {k : B ⟶ X} {p : B ⟶ T} (sq : IsPullback k p f g) (t : T) (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField (g t)) r) :
    IsFiniteLocallyFreeOfRank (p.fiberToSpecResidueField t) r := by
  let := h
  exact IsFiniteLocallyFreeOfRank.of_isPullback
    (f := f.fiberToSpecResidueField (g t))
    (f' := p.fiberToSpecResidueField t)
    (g := Spec.map (g.residueFieldMap t))
    (isPullback_fiberToSpecResidueField_of_isPullback sq t)

/-- The residue-field fibre of a base change is the base change of the residue-field fibre, so it
has the same degree. -/
public lemma finiteLocallyFreeOfRank_residueFiber_baseChange
    {X S T : Scheme.{u}} (f : X ⟶ S) (a : T ⟶ S) (t : T) (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField (a t)) r) :
    IsFiniteLocallyFreeOfRank
      ((pullback.snd f a).fiberToSpecResidueField t) r :=
  rank_on_basechanged_fiber (IsPullback.of_hasPullback f a) t r h

/-- With a complementary pair of opens whose first member has empty fibre, the degree of the fibre
is carried by the second member alone. -/
private lemma finiteLocallyFreeOfRank_fiber_of_compl
    {B S : Scheme.{u}} (g : B ⟶ S) (s : S) (W V : B.Opens)
    (hcompl : IsCompl W V) (hW : IsEmpty ((W.ι ≫ g).fiber s)) (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank (g.fiberToSpecResidueField s) r) :
    IsFiniteLocallyFreeOfRank
      ((V.ι ≫ g).fiberToSpecResidueField s) r := by
  have : IsIso (fiberMapOfSourceHom V.ι g s) :=
    fiberMapOfCompl_isIso g s W V hcompl hW
  let e : (V.ι ≫ g).fiber s ≅ g.fiber s := asIso (fiberMapOfSourceHom V.ι g s)
  have he : e.hom ≫ g.fiberToSpecResidueField s =
      (V.ι ≫ g).fiberToSpecResidueField s := by
    change fiberMapOfSourceHom V.ι g s ≫ g.fiberToSpecResidueField s =
      (V.ι ≫ g).fiberToSpecResidueField s
    dsimp [fiberMapOfSourceHom, Scheme.Hom.fiber,
      Scheme.Hom.fiberToSpecResidueField]
    exact pullback.lift_snd _ _ _
  simpa only [he] using (rank_comp_iso e (g.fiberToSpecResidueField s) r).mp h

/-- A rank on a restriction to an open of the base determines the residue-field rank at every point
of that open. -/
private lemma finiteLocallyFreeOfRank_residueFiber_of_open_restriction
    {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) (s : S) (hs : s ∈ U)
    (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank (f ∣_ U) r) :
    IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField s) r := by
  obtain ⟨g, hfac, -⟩ := residueField_lift_to_open U s hs
  have hfst : IsFiniteLocallyFreeOfRank (pullback.fst g (pullback.fst U.ι f)) r :=
    (rank_pullback_symmetry _ g r).mpr (rank_pullback_snd g
      ((rank_pullback_symmetry f U.ι r).mpr (rank_pullback_snd_ι_of_restrict f U r h)))
  have hsource : IsFiniteLocallyFreeOfRank (pullback.fst (g ≫ U.ι) f) r :=
    (rank_comp_iso (pullbackRightPullbackFstIso U.ι f g) _ r).mpr (by
      rwa [pullbackRightPullbackFstIso_hom_fst])
  exact (rank_pullback_symmetry f (S.fromSpecResidueField s) r).mp (hfac ▸ hsource)

/-- A universally bounded fibre has finitely many underlying points. -/
private lemma finite_underlying_points_of_bounded_fiber
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hbounded : HasUniversallyBoundedFibers f) (s : S) :
    Finite (Scheme.Hom.fiber f s) := by
  obtain ⟨n, hn⟩ := hbounded
  obtain ⟨r, -, hrank⟩ := hn s
  let p := f.fiberToSpecResidueField s
  have : IsFiniteLocallyFreeOfRank p r := hrank
  have : IsFiniteLocallyFree p :=
    IsFiniteLocallyFreeOfRank.isFiniteLocallyFree p r
  have : IsFinite p :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation p).mp
      inferInstance |>.1
  let y : Spec (S.residueField s) := default
  have hpoints : (p ⁻¹' {y}).Finite :=
    (locallyQuasiFinite_iff_finite_preimage_singleton (f := p)).mp inferInstance _
  have : Finite (p ⁻¹' {y}) := hpoints.to_subtype
  let e : Scheme.Hom.fiber f s → (p ⁻¹' {y}) := fun x ↦
    ⟨x, by change p x = y; exact Subsingleton.elim _ _⟩
  exact Finite.of_injective e (fun x x' h ↦ congrArg Subtype.val h)

/-- A bounded residue-field fiber has finitely many isolated points. -/
private lemma finite_isolated_points_of_bounded_fiber
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hbounded : HasUniversallyBoundedFibers f) (s : S) :
    {x : f.fiber s | IsIsolatedPoint x}.Finite := by
  let := finite_underlying_points_of_bounded_fiber f hbounded s
  exact Set.toFinite _

/-- If the fibre is finite, the complementary piece of the decomposition over an étale neighbourhood
has empty fibre over the distinguished point. -/
private lemma exists_etale_split_with_empty_fiber_of_bounded
    {X S : Scheme.{u}} (f : X ⟶ S) [LocallyOfFinitePresentation f]
    [IsSeparated f] (hbounded : HasUniversallyBoundedFibers f) (s : S) :
    ∃ (U : EtaleNeighborhood S s), U.IsElementary ∧
      ∃ (W V : (pullback f U.toBase).Opens), IsCompl W V ∧
        IsFinite (V.ι ≫ pullback.snd f U.toBase) ∧
        IsEmpty ((W.ι ≫ pullback.snd f U.toBase).fiber U.point) := by
  obtain ⟨U, hU, W, V, hWV, hVfinite, hW, hEmptyIfFinite⟩ :=
    exists_elementaryEtaleNeighborhood_isCompl f s
      (finite_isolated_points_of_bounded_fiber f hbounded s)
  have hpreimage : (f ⁻¹' {s}).Finite :=
    (f.fiberHomeo s).finite_iff.mp
      (finite_underlying_points_of_bounded_fiber f hbounded s)
  exact ⟨U, hU, W, V, hWV, hVfinite, hEmptyIfFinite hpreimage⟩

/-- The finite summand in the étale splitting is finite locally free. -/
private lemma finite_part_isFiniteLocallyFree
    {X S : Scheme.{u}} (s : S) (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] (U : EtaleNeighborhood S s)
    (V : (pullback f U.toBase).Opens)
    (hfinite : IsFinite (V.ι ≫ pullback.snd f U.toBase)) :
    IsFiniteLocallyFree (V.ι ≫ pullback.snd f U.toBase) :=
  (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation _).2
    ⟨hfinite, inferInstance, inferInstance⟩

/-- If one piece of the clopen decomposition by the degree is everything, `f` has that degree. -/
private lemma rank_of_clopen_piece_eq_top {X S : Scheme.{u}} {f : X ⟶ S} {R : ℕ → S.Opens}
    (hrank : ∀ d, IsFiniteLocallyFreeOfRank (f ∣_ R d) d) {r : ℕ} (hR : R r = ⊤) :
    IsFiniteLocallyFreeOfRank f r :=
  IsZariskiLocalAtTarget.of_iSup_eq_top
    (P := IsFiniteLocallyFreeOfRank.property.{u} r) (fun _ : Unit ↦ R r) (by simpa using hR)
    fun _ ↦ hrank r

/-- A finite locally free morphism has a fixed rank on an open around any target point. -/
private lemma exists_open_fixed_rank_neighborhood
    {X S : Scheme.{u}} (f : X ⟶ S) [IsFiniteLocallyFree f] (s : S) :
    ∃ (r : ℕ) (U : S.Opens), s ∈ U ∧ IsFiniteLocallyFreeOfRank (f ∣_ U) r := by
  obtain ⟨R, hdec, hrank⟩ := exists_isClopenDecomposition_isFiniteLocallyFreeOfRank f
  obtain ⟨r, hrs⟩ := hdec.exists_mem s
  exact ⟨r, R r, hrs, hrank r⟩

/-- The degree of a bounded residue-field fibre is uniquely determined. -/
public lemma existsUnique_rank_of_bounded_fiber
    {X S : Scheme.{u}} (f : X ⟶ S)
    (hbounded : HasUniversallyBoundedFibers f) (s : S) :
    ∃! r : ℕ, IsFiniteLocallyFreeOfRank
      (f.fiberToSpecResidueField s) r := by
  obtain ⟨n, hn⟩ := hbounded
  obtain ⟨r, -, hrank⟩ := hn s
  exact ⟨r, hrank, fun t ht ↦ (finiteLocallyFree_rank_unique _ r t hrank ht).symm⟩

/-- A finite locally free morphism of degree `r` has every residue-field fibre of degree `r`. -/
private lemma rank_on_fiber {X S : Scheme.{u}} (f : X ⟶ S) (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank f r) (s : S) :
    IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField s) r :=
  rank_pullback_snd (S.fromSpecResidueField s) h

/-- The degree of a chosen fibre product transfers to any cartesian square over the same pair of
morphisms. -/
private lemma rank_of_pullback_square {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} {i : X' ⟶ X} {p : X' ⟶ S'}
    (sq : IsPullback i p f g) (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank (pullback.snd f g) r) :
    IsFiniteLocallyFreeOfRank p r := by
  simpa using (rank_comp_iso sq.isoPullback (pullback.snd f g) r).mp h

/-- A morphism which is both an open and a closed immersion is an isomorphism as soon as the
composite with a finite locally free morphism already attains the fibre-degree bound: each fibre
comparison map is then an isomorphism, so the morphism is surjective. -/
private lemma open_closed_immersion_isIso_of_rank_bound
    {A B S : Scheme.{u}} (i : A ⟶ B) (p : B ⟶ S) [IsOpenImmersion i]
    [IsClosedImmersion i] (n : ℕ)
    (hb : BoundsFiberDegrees p (n : ℤ))
    (ha : IsFiniteLocallyFreeOfRank (i ≫ p) n) : IsIso i := by
  have hi (s : S) : IsIso (fiberMapOfSourceHom i p s) := by
    obtain ⟨m, hm, hr⟩ := hb s
    have hn := rank_on_fiber (i ≫ p) n ha s
    rw [← fiberMapOfSourceHom_fiberToSpecResidueField] at hn
    have hc : IsClosedImmersion (fiberMapOfSourceHom i p s) :=
      MorphismProperty.IsStableUnderBaseChange.of_isPullback
        (fiberMapOfSourceHom_isPullback i p s).flip inferInstance
    exact (closedImmersion_rank_le_and_isIso _ _ m n hr hn hc).2 (by lia)
  have hsurj : Function.Surjective i := by
    intro b
    let z := (p.fiberHomeo (p b)).symm ⟨b, rfl⟩
    let := hi (p b)
    obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
      (fiberMapOfSourceHom i p (p b)).base).surjective z
    refine ⟨(i ≫ p).fiberι (p b) a, ?_⟩
    have he := congrArg (fun k : _ ⟶ B ↦ k a)
      (fiberMapOfSourceHom_fiberι i p (p b))
    simpa only [Scheme.Hom.comp_apply, ha, z, Scheme.Hom.fiberι_fiberHomeo_symm] using he.symm
  have : Epi i.base := (TopCat.epi_iff_surjective _).2 hsurj
  exact IsOpenImmersion.isIso i

/-- The degree of the composite of an open immersion with a finite locally free morphism is at most
the degree of the residue-field fibre. -/
private lemma rank_le_of_open_immersion
    {A B S : Scheme.{u}} (i : A ⟶ B) (p : B ⟶ S) [IsOpenImmersion i]
    (n : ℕ) (ha : IsFiniteLocallyFreeOfRank (i ≫ p) n)
    (s : S) (m : ℕ)
    (hm : IsFiniteLocallyFreeOfRank (p.fiberToSpecResidueField s) m) :
    n ≤ m := by
  have hn := rank_on_fiber (i ≫ p) n ha s
  rw [← fiberMapOfSourceHom_fiberToSpecResidueField] at hn
  let j := fiberMapOfSourceHom i p s
  let q : p.fiber s ⟶ Spec (.of (S.residueField s)) := p.fiberToSpecResidueField s
  have : IsOpenImmersion j := MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (fiberMapOfSourceHom_isPullback i p s).flip inferInstance
  have : IsFiniteLocallyFreeOfRank q m := hm
  have : IsFiniteLocallyFreeOfRank (j ≫ q) n := hn
  have : IsFinite q :=
    (isFiniteLocallyFree_iff_isFinite_flat_locallyOfFinitePresentation q).mp
      (IsFiniteLocallyFreeOfRank.isFiniteLocallyFree q m) |>.1
  exact finite_open_rank_le_of_field j q m n hm hn

/-- The finite summand can be given the rank of the original fibre after shrinking an étale
neighbourhood. -/
private lemma exists_etale_finite_rank_part
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated f] (hb : HasUniversallyBoundedFibers f)
    (s : S) (n : ℕ)
    (hn : IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField s) n) :
    ∃ (T : Scheme.{u}) (g : T ⟶ S) (t : T), Etale g ∧ g t = s ∧
      ∃ (B : Scheme.{u}) (p : B ⟶ T) (k : B ⟶ X), IsPullback k p f g ∧
        ∃ (A : Scheme.{u}) (i : A ⟶ B), IsOpenImmersion i ∧ IsClosedImmersion i ∧
          IsFiniteLocallyFreeOfRank (i ≫ p) n := by
  obtain ⟨U, hU, W, V, hc, hf, he⟩ :=
    exists_etale_split_with_empty_fiber_of_bounded f hb s
  let q := pullback.snd f U.toBase
  have : IsFiniteLocallyFree (V.ι ≫ q) :=
    finite_part_isFiniteLocallyFree s f U V hf
  obtain ⟨r, O, ht, hr⟩ := exists_open_fixed_rank_neighborhood (V.ι ≫ q) U.point
  have hn' : IsFiniteLocallyFreeOfRank (q.fiberToSpecResidueField U.point) n :=
    finiteLocallyFreeOfRank_residueFiber_baseChange f U.toBase U.point n (by rwa [U.map_point])
  have hnV := finiteLocallyFreeOfRank_fiber_of_compl q U.point W V hc he n hn'
  have hrV := finiteLocallyFreeOfRank_residueFiber_of_open_restriction
    (V.ι ≫ q) O U.point ht r hr
  have hrn := finiteLocallyFree_rank_unique _ r n hrV hnV
  subst r
  let B := pullback q O.ι
  let p : B ⟶ O := pullback.snd q O.ι
  let b : B ⟶ pullback f U.toBase := pullback.fst q O.ι
  let A := pullback V.ι b
  let i : A ⟶ B := pullback.snd V.ι b
  have sq : IsPullback (b ≫ pullback.fst f U.toBase) p f (O.ι ≫ U.toBase) :=
    (IsPullback.of_hasPullback q O.ι).paste_horiz (IsPullback.of_hasPullback f U.toBase)
  have sqV : IsPullback (pullback.fst V.ι b) (i ≫ p) (V.ι ≫ q) O.ι :=
    (IsPullback.of_hasPullback V.ι b).paste_vert (IsPullback.of_hasPullback q O.ι)
  have : IsClosedImmersion V.ι := isClosedImmersion_ι_of_isCompl hc
  refine ⟨O, O.ι ≫ U.toBase, ⟨U.point, ht⟩, inferInstance, ?_,
    B, p, b ≫ pullback.fst f U.toBase, sq, A, i, inferInstance, inferInstance, ?_⟩
  · change U.toBase U.point = s
    exact U.map_point
  · exact rank_of_pullback_square sqV n (rank_pullback_snd_ι_of_restrict _ O n hr)

/-- The degree carried by one side of a cartesian square transfers to the chosen fibre product. -/
private lemma rank_to_pullback_square {X S X' S' : Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} {i : X' ⟶ X} {p : X' ⟶ S'}
    (sq : IsPullback i p f g) (r : ℕ)
    (h : IsFiniteLocallyFreeOfRank p r) :
    IsFiniteLocallyFreeOfRank (pullback.snd f g) r := by
  simpa using (rank_comp_iso sq.isoPullback.symm p r).mp h

/-- If all fibres have degree `r`, then at each point `s` some étale base change is finite locally
free of rank `r`. -/
private lemma exists_etale_rank_pullback {X S : Scheme.{u}} (f : X ⟶ S) [Flat f]
    [LocallyOfFinitePresentation f] [IsSeparated f] (r : ℕ)
    (hr : ∀ s, IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField s) r) (s : S) :
    ∃ (T : Scheme.{u}) (g : T ⟶ S) (t : T),
      Etale g ∧ g t = s ∧ IsFiniteLocallyFreeOfRank (pullback.snd f g) r := by
  have hb : BoundsFiberDegrees f (r : ℤ) := fun s ↦ ⟨r, le_rfl, hr s⟩
  obtain ⟨T, g, t, he, ht, B, p, k, sq, A, i, _, _, hi⟩ :=
    exists_etale_finite_rank_part f ⟨r, hb⟩ s r (hr s)
  have hb' : BoundsFiberDegrees p (r : ℤ) :=
    (boundsFiberDegrees_isStableUnderBaseChange (r : ℤ)).of_isPullback sq hb
  have : IsIso i := open_closed_immersion_isIso_of_rank_bound i p r hb' hi
  exact ⟨T, g, t, he, ht, rank_to_pullback_square sq r ((rank_comp_iso (asIso i) p r).mpr hi)⟩

/-- If all fibres have degree `r`, the morphism is finite locally free of rank `r`. -/
public lemma rank_of_constant_fiber_rank
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated f] (r : ℕ)
    (hr : ∀ s, IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField s) r) :
    IsFiniteLocallyFreeOfRank f r := by
  classical
  choose T g t he ht hlocal using exists_etale_rank_pullback f r hr
  have hcover : Presieve.ofArrows T g ∈ Scheme.etalePrecoverage S :=
    (Scheme.ofArrows_mem_precoverage_iff _).2 ⟨fun s ↦ ⟨s, t s, ht s⟩, he⟩
  have hfpqc : MorphismProperty.IsLocalAtTarget
      (@IsFiniteLocallyFree : MorphismProperty Scheme.{u}) Scheme.fpqcPrecoverage :=
    isFiniteLocallyFree_isLocalAtTarget_fpqc
  have : IsFiniteLocallyFree f := by
    apply MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (P := @IsFiniteLocallyFree)
      (Scheme.etalePrecoverage_le_fpqcPrecoverage _ hcover)
    intro T' g' _ hg'
    cases hg' with
    | mk s =>
      have := hlocal s
      exact IsFiniteLocallyFreeOfRank.isFiniteLocallyFree (pullback.snd f (g s)) r
  obtain ⟨R, hdec, hrank⟩ := exists_isClopenDecomposition_isFiniteLocallyFreeOfRank f
  have hRr : R r = ⊤ := by
    refine eq_top_iff.mpr fun s _ ↦ ?_
    obtain ⟨d, hd⟩ := hdec.exists_mem s
    have hfib := finiteLocallyFreeOfRank_residueFiber_of_open_restriction f (R d) s hd d (hrank d)
    exact finiteLocallyFree_rank_unique _ d r hfib (hr s) ▸ hd
  exact rank_of_clopen_piece_eq_top hrank hRr

/-- The degree function is lower semicontinuous. -/
public lemma isClosed_fiber_rank_lt
    {X S : Scheme.{u}} (f : X ⟶ S) [Flat f] [LocallyOfFinitePresentation f]
    [IsSeparated f] (hb : HasUniversallyBoundedFibers f) (d : ℕ) :
    IsClosed {s : S | ∃ r < d,
      IsFiniteLocallyFreeOfRank (f.fiberToSpecResidueField s) r} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_forall_mem_open.mpr
  intro s hs
  obtain ⟨r, hr, -⟩ := existsUnique_rank_of_bounded_fiber f hb s
  have hdr : d ≤ r := by
    by_contra h
    exact hs ⟨r, by lia, hr⟩
  obtain ⟨T, g, t, he, ht, B, p, k, sq, A, i, ho, hc, hi⟩ :=
    exists_etale_finite_rank_part f hb s r hr
  let := he
  let := ho
  refine ⟨Set.range g, ?_, g.isOpenMap.isOpen_range, ⟨t, ht⟩⟩
  rintro y ⟨t', rfl⟩ ⟨m, hmd, hm⟩
  have hm' := rank_on_basechanged_fiber sq t' m hm
  have hrm := rank_le_of_open_immersion i p r hi t' m hm'
  lia

end AlgebraicGeometry
