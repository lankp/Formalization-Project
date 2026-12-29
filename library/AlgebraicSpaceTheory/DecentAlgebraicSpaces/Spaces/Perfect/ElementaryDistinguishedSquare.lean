/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ElementaryDistinguishedSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Groupoids.More.FinitePart.Smallness
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.PointsRelocalized
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Mathlib.CategoryTheory.Subfunctor.Image
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionCriteria
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation

/-!
# Elementary distinguished squares of algebraic spaces

An *elementary distinguished square* on an algebraic space `W` over a scheme `S` consists of
an open subspace `U` of `W` and an étale morphism `f : V ⟶ W` which restricts to an
isomorphism over the reduced closed complement of `U`. Such squares are the induction data
for algebraic spaces: a property of quasi-compact and quasi-separated algebraic spaces which
holds on affine schemes and descends along elementary distinguished squares holds in general.

## Main definitions

* `AlgebraicGeometry.Space.IsElementaryDistinguishedSquare` is the elementary
  distinguished square condition for an open subspace and a morphism of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.isElementaryDistinguishedSquare_openRestriction` restricts a
  square to an open subspace of the source and a larger open subspace of the target: the
  union of the two is an open subspace over which the restricted square is again elementary
  distinguished.
* `AlgebraicGeometry.Space.isElementaryDistinguishedSquare_preimage` base changes a square
  along a morphism of algebraic spaces.

The last three are the three parts of Stacks 08GN.

## Implementation notes

The open subspace is a `CategoryTheory.Subfunctor`, so its inclusion is `U.ι` and its point
set is the range of `AlgebraicGeometry.Space.pointsMap` on that inclusion. The complement
`T = W \ U` of the source is the set-theoretic complement of that range; the field
`isClosedComplement` records that it is closed in the point topology, which is what allows
the reduced closed subspace `AlgebraicGeometry.Space.reducedClosedSubspace` on it to be
formed. The restriction `f^{-1}(T) ⟶ T` of the source is the canonical morphism
`CategoryTheory.Subfunctor.fromPreimage` out of the preimage subspace, and the last field
asks exactly that it be an isomorphism. The square `U ×_W V` of the source is the preimage
of `U` along `f`; it is not part of the data, since it is determined by `U` and `f`.

Each of the three parts of Stacks 08GN produces a morphism into the reduced closed subspace on
the complement from a containment of point sets. That is the factorization criterion of Stacks
03JJ, which for a general closed subspace needs the subspace to be *closed* — the inclusion to
be representable by closed immersions. At the reduced closed subspace it does not:
`AlgebraicGeometry.Space.exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset` proves it
with no descent hypothesis, and
`AlgebraicGeometry.Space.isAlgebraicSpace_reducedClosedSubspace` supplies the algebraic-space
structure of the source of the lift, also unconditionally.

The ambient presheaf `W` is required to be an algebraic space, because the reduced closed
subspace is only constructed for one; `V` is required to be an algebraic space by a field of
the structure rather than by a binder, so that the condition can be stated for an arbitrary
morphism of presheaves into `W`.

## References

* [Stacks Project, Tag 08GM](https://stacks.math.columbia.edu/tag/08GM)
* [Stacks Project, Tag 08GN](https://stacks.math.columbia.edu/tag/08GN)
* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 03JJ](https://stacks.math.columbia.edu/tag/03JJ)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-- **Stacks 08GM.** An open subspace `U` of an algebraic space `W` together with an étale
morphism `f : V ⟶ W` which is an isomorphism over the reduced closed subspace on the
complement of `U` form an *elementary distinguished square*. -/
@[stacks 08GM]
structure IsElementaryDistinguishedSquare (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hW : IsAlgebraicSpace B S hS W) (U : Subfunctor W) (f : V ⟶ W) : Prop where
  /-- The source of the étale morphism is an algebraic space over `S`. -/
  isAlgebraicSpace : IsAlgebraicSpace B S hS V
  /-- The subfunctor `U` is an open subspace of `W`. -/
  isOpenSubspace : IsOpenSubspace B S hS U
  /-- The morphism `f` is étale. -/
  isEtale : IsEtale B S hS f
  /-- The complement of the point set of `U` is closed, so it carries a reduced closed
  subspace. -/
  isClosedComplement : IsClosed (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ
  /-- The morphism `f` restricts to an isomorphism over the reduced closed complement
  of `U`. -/
  isIsoOverComplement :
    IsIso ((reducedClosedSubspace B S hS W hW
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ isClosedComplement).fromPreimage f)

/-! ### Base change -/

/-- Points over a pullback square of algebraic spaces with a common image lift to the
pullback. -/
private theorem exists_point_of_isPullback_of_isAlgebraicSpace (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) {P X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback p q f g)
    (x : points B S hS X) (y : points B S hS Y)
    (h : pointsMap B S hS X f x = pointsMap B S hS Y g y) :
    ∃ w : points B S hS P, pointsMap B S hS P p w = x ∧ pointsMap B S hS P q w = y :=
  exists_point_of_isPullback B S hS (W := ⟨P, hP⟩) (Z := ⟨X, hX⟩) (X := ⟨Y, hY⟩)
    (Y := ⟨Z, hZ⟩) (IsPullback.of_map_of_faithful
      (ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u =>
        IsAlgebraicSpace B S hS F)) sq) x y h

/-- Étaleness is stable under base change along a pullback square of algebraic spaces. -/
private theorem isEtale_of_isPullback_of_isAlgebraicSpace (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) {P X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hZ : IsAlgebraicSpace B S hS Z)
    {p : P ⟶ X} {q : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z} (sq : IsPullback p q f g)
    (hf : IsEtale B S hS f) : IsEtale B S hS q :=
  isEtale_of_isPullback B S hS (X' := ⟨P, hP⟩) (X := ⟨X, hX⟩) (Z := ⟨Y, hY⟩) (Y := ⟨Z, hZ⟩)
    (ObjectProperty.homMk p) (ObjectProperty.homMk q) (ObjectProperty.homMk f)
    (ObjectProperty.homMk g) (IsPullback.of_map_of_faithful
      (ObjectProperty.ι (fun F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u =>
        IsAlgebraicSpace B S hS F)) sq) hf

/-- **Stacks 08GN, part (2).** An elementary distinguished square stays elementary
distinguished after base change along any morphism of algebraic spaces: the open subspace is
replaced by its preimage and the étale morphism by its base change. -/
@[stacks 08GN "base_change"]
theorem isElementaryDistinguishedSquare_preimage (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    {W V W' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
    (hW' : IsAlgebraicSpace B S hS W') (U : Subfunctor W) (f : V ⟶ W)
    (h : IsElementaryDistinguishedSquare B S hS hW U f) (p : W' ⟶ W) :
    IsElementaryDistinguishedSquare B S hS hW' (U.preimage p) (Limits.pullback.snd f p) := by
  classical
  have hUalg : IsAlgebraicSpace B S hS U.toFunctor := h.isOpenSubspace.1
  have hVAlg : IsAlgebraicSpace B S hS (Limits.pullback f p) :=
    isAlgebraicSpace_pullback B S hS f p h.isAlgebraicSpace hW' hW
  have hsqU : IsPullback (U.fromPreimage p) (U.preimage p).ι U.ι p :=
    Subfunctor.isPullback_preimage p U
  have hPreOpen : IsOpenSubspace B S hS (U.preimage p) :=
    isOpenSubspace_preimage B S hS p U hW hW' h.isOpenSubspace
  have hPreAlg : IsAlgebraicSpace B S hS (U.preimage p).toFunctor := hPreOpen.1
  have hEtale : IsEtale B S hS (Limits.pullback.snd f p) :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS hVAlg h.isAlgebraicSpace hW' hW
      (IsPullback.of_hasPullback f p) h.isEtale
  -- The point set of the preimage is the preimage of the point set.
  have hSupport : Set.range (pointsMap B S hS (U.preimage p).toFunctor (U.preimage p).ι) =
      pointsMap B S hS W' p ⁻¹' Set.range (pointsMap B S hS U.toFunctor U.ι) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      refine ⟨pointsMap B S hS _ (U.fromPreimage p) z, ?_⟩
      rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, U.fromPreimage_ι p]
    · rintro ⟨z, hz⟩
      obtain ⟨w, _, hw⟩ := exists_point_of_isPullback_of_isAlgebraicSpace B S hS hPreAlg hUalg
        hW' hW hsqU z x hz
      exact ⟨w, hw⟩
  have hComplementClosed :
      IsClosed (Set.range (pointsMap B S hS (U.preimage p).toFunctor (U.preimage p).ι))ᶜ := by
    simpa only [hSupport, Set.preimage_compl] using
      h.isClosedComplement.preimage (continuous_pointsMap B S hS p)
  refine ⟨hVAlg, hPreOpen, hEtale, hComplementClosed, ?_⟩
  -- The two reduced closed complements, and the lift of the new one into the old one.
  set T : Subfunctor W :=
    reducedClosedSubspace B S hS W hW (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ
      h.isClosedComplement with hT
  set T' : Subfunctor W' := reducedClosedSubspace B S hS W' hW'
    (Set.range (pointsMap B S hS (U.preimage p).toFunctor (U.preimage p).ι))ᶜ
    hComplementClosed with hT'
  have hT'alg : IsAlgebraicSpace B S hS T'.toFunctor :=
    isAlgebraicSpace_reducedClosedSubspace B S hS W' hW' _ _
  have hT'red : HasEtaleLocalProperty B S hS T'.toFunctor (fun Y : Scheme.{u} => IsReduced Y) :=
    hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS W' hW' _ _
  have hTsupp : Set.range (pointsMap B S hS T.toFunctor T.ι) =
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ :=
    range_pointsMap_ι_reducedClosedSubspace B S hS W hW _ _
  have hT'supp : Set.range (pointsMap B S hS T'.toFunctor T'.ι) =
      (Set.range (pointsMap B S hS (U.preimage p).toFunctor (U.preimage p).ι))ᶜ :=
    range_pointsMap_ι_reducedClosedSubspace B S hS W' hW' _ _
  have hfactorPoints : Set.range (pointsMap B S hS T'.toFunctor (T'.ι ≫ p)) ⊆
      Set.range (pointsMap B S hS T.toFunctor T.ι) := by
    rw [pointsMap_comp, Set.range_comp, hT'supp, hTsupp, hSupport, ← Set.preimage_compl]
    exact Set.image_preimage_subset _ _
  obtain ⟨g, hg⟩ : ∃ g : T'.toFunctor ⟶ T.toFunctor, g ≫ T.ι = T'.ι ≫ p :=
    (exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset B S hS W hW
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ h.isClosedComplement hT'alg hT'red
      (T'.ι ≫ p)).2 (hTsupp ▸ hfactorPoints)
  -- The restriction of the base-changed morphism over the new complement is a base change of
  -- the restriction of `f` over the old one, hence an isomorphism.
  have hTiso : IsIso (T.fromPreimage f) := by rw [hT]; exact h.isIsoOverComplement
  have h1 : T'.fromPreimage (Limits.pullback.snd f p) ≫ T'.ι =
      (T'.preimage (Limits.pullback.snd f p)).ι ≫ Limits.pullback.snd f p :=
    Subfunctor.fromPreimage_ι T' (Limits.pullback.snd f p)
  have htf : ((T'.preimage (Limits.pullback.snd f p)).ι ≫ Limits.pullback.fst f p) ≫ f =
      (T'.fromPreimage (Limits.pullback.snd f p) ≫ g) ≫ T.ι :=
    calc ((T'.preimage (Limits.pullback.snd f p)).ι ≫ Limits.pullback.fst f p) ≫ f
        = (T'.preimage (Limits.pullback.snd f p)).ι ≫ Limits.pullback.snd f p ≫ p := by
          rw [Category.assoc, Limits.pullback.condition]
      _ = (T'.fromPreimage (Limits.pullback.snd f p) ≫ T'.ι) ≫ p := by
          rw [← Category.assoc, h1]
      _ = (T'.fromPreimage (Limits.pullback.snd f p) ≫ g) ≫ T.ι := by
          rw [Category.assoc, Category.assoc, hg]
  have sqT : IsPullback (T.fromPreimage f) (T.preimage f).ι T.ι f :=
    Subfunctor.isPullback_preimage f T
  have hOuter : IsPullback ((T'.preimage (Limits.pullback.snd f p)).ι ≫ Limits.pullback.fst f p)
      (T'.fromPreimage (Limits.pullback.snd f p)) f (g ≫ T.ι) := by
    simpa only [hg] using
      (Subfunctor.isPullback_preimage (Limits.pullback.snd f p) T').flip.paste_horiz
        (IsPullback.of_hasPullback f p)
  have hSmall : IsPullback
      (sqT.lift (T'.fromPreimage (Limits.pullback.snd f p) ≫ g)
        ((T'.preimage (Limits.pullback.snd f p)).ι ≫ Limits.pullback.fst f p) htf.symm)
      (T'.fromPreimage (Limits.pullback.snd f p)) (T.fromPreimage f) g := by
    refine IsPullback.of_right ?_ (sqT.lift_fst _ _ htf.symm) sqT.flip
    simpa only [sqT.lift_snd _ _ htf.symm] using hOuter
  exact hSmall.isIso_snd_of_isIso

/-! ### Restriction to open subspaces -/

/-- **Stacks 08GN, restriction to open subspaces.** Let `U ⊆ U'` be open subspaces of `W` and
let `V'` be an open subspace of `V`. The union of the point set of `U'` with the image of the
point set of `V'` is the point set of an open subspace `W'` of `W`; the morphism `V' ⟶ W`
factors through `W'`, and the square formed by `U'` inside `W'` and that factorisation is
again elementary distinguished.

The union is described by its set of points rather than as the range of `V'.ι ≫ f`, which
need not be an open subspace, and `U'` is presented inside `W'` as the range of the canonical
inclusion `U' ⟶ W'`. -/
@[stacks 08GN "open_restriction"]
theorem isElementaryDistinguishedSquare_openRestriction (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S)
    {W V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hW : IsAlgebraicSpace B S hS W)
    (U : Subfunctor W) (f : V ⟶ W)
    (hsq : IsElementaryDistinguishedSquare B S hS hW U f)
    (V' : Subfunctor V) (hV' : IsOpenSubspace B S hS V')
    (U' : Subfunctor W) (hU' : IsOpenSubspace B S hS U') (hUU' : U ≤ U') :
    ∃ (W' : Subfunctor W) (hW' : IsOpenSubspace B S hS W') (hU'W' : U' ≤ W')
      (f' : V'.toFunctor ⟶ W'.toFunctor),
      (Set.range (pointsMap B S hS W'.toFunctor W'.ι) =
        Set.range (pointsMap B S hS U'.toFunctor U'.ι) ∪
          Set.range (pointsMap B S hS V'.toFunctor (V'.ι ≫ f))) ∧
      (f' ≫ W'.ι = V'.ι ≫ f) ∧
      IsElementaryDistinguishedSquare B S hS hW'.1
        (Subfunctor.range (Subfunctor.homOfLe hU'W')) f' := by
  classical
  -- The open sets of points of `W` and of `V` corresponding to `U'` and to `V'`.
  let eW := openSubspacesOrderIso B S hS W hW
  let uo : {G : Subfunctor W // IsOpenSubspace B S hS G} := ⟨U', hU'⟩
  let sU : TopologicalSpace.Opens (points B S hS W) := eW uo
  let eV := openSubspacesOrderIso B S hS V hsq.isAlgebraicSpace
  let vo : {G : Subfunctor V // IsOpenSubspace B S hS G} := ⟨V', hV'⟩
  let sV : TopologicalSpace.Opens (points B S hS V) := eV vo
  have hsU : (sU : Set (points B S hS W)) =
      Set.range (pointsMap B S hS U'.toFunctor U'.ι) := by
    simpa [sU, uo] using openSubspacesOrderIso_apply B S hS W hW uo
  have hsV : (sV : Set (points B S hS V)) =
      Set.range (pointsMap B S hS V'.toFunctor V'.ι) := by
    simpa [sV, vo] using openSubspacesOrderIso_apply B S hS V hsq.isAlgebraicSpace vo
  -- The image of the second is open, `f` being étale, so the union is an open subspace.
  have hImgOpen : IsOpen (pointsMap B S hS V f '' (sV : Set (points B S hS V))) :=
    isOpenMap_pointsMap_of_isEtale B S hS f hsq.isAlgebraicSpace hW hsq.isEtale _ sV.2
  let sW : TopologicalSpace.Opens (points B S hS W) :=
    ⟨(sU : Set (points B S hS W)) ∪
      pointsMap B S hS V f '' (sV : Set (points B S hS V)), sU.2.union hImgOpen⟩
  let wo : {G : Subfunctor W // IsOpenSubspace B S hS G} := eW.symm sW
  let W' : Subfunctor W := wo.1
  have hW' : IsOpenSubspace B S hS W' := wo.2
  have hrangeComp : Set.range (pointsMap B S hS V'.toFunctor (V'.ι ≫ f)) =
      pointsMap B S hS V f '' Set.range (pointsMap B S hS V'.toFunctor V'.ι) := by
    rw [pointsMap_comp]
    exact Set.range_comp _ _
  have hWrange : Set.range (pointsMap B S hS W'.toFunctor W'.ι) =
      Set.range (pointsMap B S hS U'.toFunctor U'.ι) ∪
        Set.range (pointsMap B S hS V'.toFunctor (V'.ι ≫ f)) := by
    calc Set.range (pointsMap B S hS W'.toFunctor W'.ι) = (eW wo).1 := by
          simpa [W', wo, eW] using (openSubspacesOrderIso_apply B S hS W hW wo).symm
      _ = sW.1 := by rw [eW.apply_symm_apply]
      _ = Set.range (pointsMap B S hS U'.toFunctor U'.ι) ∪
          Set.range (pointsMap B S hS V'.toFunctor (V'.ι ≫ f)) := by
            dsimp only [sW]
            rw [hsU, hrangeComp, ← hsV]
  have hU'W' : U' ≤ W' := by
    change uo ≤ wo
    apply eW.le_iff_le.mp
    have hwo : eW wo = sW := eW.apply_symm_apply sW
    rw [hwo]
    change sU.1 ⊆ sW.1
    exact fun _ hx => Or.inl hx
  -- `V' ⟶ W` lands in `W'`, so it factors through it.
  have hpoints : Set.range (pointsMap B S hS V'.toFunctor (V'.ι ≫ f)) ⊆
      Set.range (pointsMap B S hS W'.toFunctor W'.ι) := by
    rw [hWrange]
    intro x hx
    exact Set.mem_union_right _ hx
  obtain ⟨f', hf'⟩ := (factorsThrough_openSubspace_iff_points B S hS hW hV'.1 W' hW'
    (V'.ι ≫ f)).2 hpoints
  refine ⟨W', hW', hU'W', f', hWrange, hf', ?_⟩
  let U'' := Subfunctor.range (Subfunctor.homOfLe hU'W')
  have hU'' : IsOpenSubspace B S hS U'' := isOpenSubspace_of_le B S hS U' W' hU' hU'W'
  have hClosed : IsClosed (Set.range (pointsMap B S hS U''.toFunctor U''.ι))ᶜ := by
    refine isClosed_compl_iff.mpr ?_
    rw [← openSubspacesOrderIso_apply B S hS W'.toFunctor hW'.1 ⟨U'', hU''⟩]
    exact (openSubspacesOrderIso B S hS W'.toFunctor hW'.1 ⟨U'', hU''⟩).2
  -- Étaleness of the factorisation: it is the inclusion of `V'` into the preimage of `W'`,
  -- which is an open subspace, followed by the base change of `f` over `W'`.
  have hRopen : IsOpenSubspace B S hS (W'.preimage f) :=
    isOpenSubspace_preimage B S hS f W' hW hsq.isAlgebraicSpace hW'
  have hpre : IsPullback (W'.fromPreimage f) (W'.preimage f).ι W'.ι f :=
    Subfunctor.isPullback_preimage f W'
  have hrEtale : IsEtale B S hS (W'.fromPreimage f) :=
    isEtale_of_isPullback_of_isAlgebraicSpace B S hS hRopen.1 hsq.isAlgebraicSpace hW'.1 hW
      hpre.flip hsq.isEtale
  have hle : V' ≤ W'.preimage f := by
    intro A x hx
    change f.app A x ∈ W'.obj A
    have heq := congrArg (fun k : V'.toFunctor ⟶ W => k.app A ⟨x, hx⟩) hf'
    change (W'.ι.app A) (f'.app A ⟨x, hx⟩) = f.app A x at heq
    rw [← heq]
    exact (f'.app A ⟨x, hx⟩).property
  have hlEtale : IsEtale B S hS (Subfunctor.homOfLe hle) := by
    have h := isEtale_comp B S hS
      (isEtale_of_isIso B S hS (Subfunctor.toRange (Subfunctor.homOfLe hle)))
      (isEtale_ι_of_isOpenSubspace
        (isOpenSubspace_of_le B S hS V' (W'.preimage f) hV' hle))
    simpa only [Subfunctor.toRange_ι] using h
  have hlf : Subfunctor.homOfLe hle ≫ W'.fromPreimage f = f' := by
    apply (cancel_mono W'.ι).1
    calc (Subfunctor.homOfLe hle ≫ W'.fromPreimage f) ≫ W'.ι = V'.ι ≫ f := by
          rw [Category.assoc, Subfunctor.fromPreimage_ι, ← Category.assoc,
            Subfunctor.homOfLe_ι]
      _ = f' ≫ W'.ι := hf'.symm
  have hf'etale : IsEtale B S hS f' := by
    rw [← hlf]
    exact isEtale_comp B S hS hlEtale hrEtale
  -- The two reduced closed complements and a lift of the new one into the old one.
  let Tnew : Subfunctor W'.toFunctor := reducedClosedSubspace B S hS W'.toFunctor hW'.1
    (Set.range (pointsMap B S hS U''.toFunctor U''.ι))ᶜ hClosed
  let Told : Subfunctor W := reducedClosedSubspace B S hS W hW
    (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ hsq.isClosedComplement
  have hTnewAlg : IsAlgebraicSpace B S hS Tnew.toFunctor :=
    isAlgebraicSpace_reducedClosedSubspace B S hS W'.toFunctor hW'.1 _ hClosed
  have hToldAlg : IsAlgebraicSpace B S hS Told.toFunctor :=
    isAlgebraicSpace_reducedClosedSubspace B S hS W hW _ hsq.isClosedComplement
  have hTnewRed : HasEtaleLocalProperty B S hS Tnew.toFunctor
      (fun Y : Scheme.{u} => IsReduced Y) :=
    hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS W'.toFunctor hW'.1 _ hClosed
  have hTnewSupport : Set.range (pointsMap B S hS Tnew.toFunctor Tnew.ι) =
      (Set.range (pointsMap B S hS U''.toFunctor U''.ι))ᶜ :=
    range_pointsMap_ι_reducedClosedSubspace B S hS W'.toFunctor hW'.1 _ hClosed
  have hTnewAvoidsU' : Set.range (pointsMap B S hS Tnew.toFunctor (Tnew.ι ≫ W'.ι)) ⊆
      (Set.range (pointsMap B S hS U'.toFunctor U'.ι))ᶜ := by
    intro x hx
    obtain ⟨p, rfl⟩ := hx
    intro hpU'
    obtain ⟨q, hq⟩ := hpU'
    have hkW : Subfunctor.homOfLe hU'W' ≫ W'.ι = U'.ι := Subfunctor.homOfLe_ι hU'W'
    have hEqW' : pointsMap B S hS Tnew.toFunctor Tnew.ι p =
        pointsMap B S hS U'.toFunctor (Subfunctor.homOfLe hU'W') q := by
      apply pointsMap_injective_of_mono B S hS W'.ι
      simpa only [← pointsMap_comp_apply, hkW] using hq.symm
    have hr : Subfunctor.toRange (Subfunctor.homOfLe hU'W') ≫ U''.ι =
        Subfunctor.homOfLe hU'W' :=
      Subfunctor.toRange_ι (Subfunctor.homOfLe hU'W')
    have hU''map : pointsMap B S hS U''.toFunctor U''.ι
          (pointsMap B S hS U'.toFunctor
            (Subfunctor.toRange (Subfunctor.homOfLe hU'W')) q) =
        pointsMap B S hS U'.toFunctor (Subfunctor.homOfLe hU'W') q := by
      simp only [← pointsMap_comp_apply, hr]
    have hptRange : pointsMap B S hS Tnew.toFunctor Tnew.ι p ∈
        Set.range (pointsMap B S hS U''.toFunctor U''.ι) :=
      ⟨pointsMap B S hS U'.toFunctor
        (Subfunctor.toRange (Subfunctor.homOfLe hU'W')) q, hU''map.trans hEqW'.symm⟩
    exact (hTnewSupport ▸ (show pointsMap B S hS Tnew.toFunctor Tnew.ι p ∈
      Set.range (pointsMap B S hS Tnew.toFunctor Tnew.ι) from ⟨p, rfl⟩)) hptRange
  have hTnewAvoidsU : Set.range (pointsMap B S hS Tnew.toFunctor (Tnew.ι ≫ W'.ι)) ⊆
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ := by
    intro x hx hp
    obtain ⟨q, hq⟩ := hp
    refine hTnewAvoidsU' hx
      ⟨pointsMap B S hS U.toFunctor (Subfunctor.homOfLe hUU') q, ?_⟩
    calc _ = pointsMap B S hS U.toFunctor (Subfunctor.homOfLe hUU' ≫ U'.ι) q :=
          (congrFun (pointsMap_comp B S hS U.toFunctor
            (Subfunctor.homOfLe hUU') U'.ι) q).symm
      _ = pointsMap B S hS U.toFunctor U.ι q := by rw [Subfunctor.homOfLe_ι]
      _ = x := hq
  obtain ⟨j, hj⟩ : ∃ j : Tnew.toFunctor ⟶ Told.toFunctor, j ≫ Told.ι = Tnew.ι ≫ W'.ι :=
    (exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset B S hS W hW
      (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ hsq.isClosedComplement hTnewAlg hTnewRed
      (Tnew.ι ≫ W'.ι)).2 hTnewAvoidsU
  -- The preimage of the old complement in `V`, over which `f` is an isomorphism.
  have hpreOld : IsPullback (Told.fromPreimage f) (Told.preimage f).ι Told.ι f :=
    Subfunctor.isPullback_preimage f Told
  have hOldPreAlg : IsAlgebraicSpace B S hS (Told.preimage f).toFunctor :=
    _root_.AlgebraicGeometry.isAlgebraicSpace_of_iso B S hS hpreOld.isoPullback
      (isAlgebraicSpace_pullback B S hS Told.ι f hToldAlg hsq.isAlgebraicSpace hW)
  have hIsoOld : IsIso (Told.fromPreimage f) := hsq.isIsoOverComplement
  let oldInv : Tnew.toFunctor ⟶ (Told.preimage f).toFunctor :=
    j ≫ inv (Told.fromPreimage f)
  let g : Tnew.toFunctor ⟶ V := oldInv ≫ (Told.preimage f).ι
  have holdInv : oldInv ≫ Told.fromPreimage f = j := by simp [oldInv]
  have hgf : g ≫ f = Tnew.ι ≫ W'.ι := by
    calc g ≫ f = oldInv ≫ ((Told.preimage f).ι ≫ f) := by simp [g]
      _ = oldInv ≫ (Told.fromPreimage f ≫ Told.ι) := by rw [← Subfunctor.fromPreimage_ι]
      _ = (oldInv ≫ Told.fromPreimage f) ≫ Told.ι := by rw [← Category.assoc]
      _ = Tnew.ι ≫ W'.ι := by rw [holdInv, hj]
  -- That morphism lands in `V'`, because the new complement avoids `U'`.
  have hgPoints : Set.range (pointsMap B S hS Tnew.toFunctor g) ⊆
      Set.range (pointsMap B S hS V'.toFunctor V'.ι) := by
    intro x hx
    obtain ⟨p, rfl⟩ := hx
    have hpW : pointsMap B S hS Tnew.toFunctor (Tnew.ι ≫ W'.ι) p ∈
        Set.range (pointsMap B S hS W'.toFunctor W'.ι) :=
      ⟨pointsMap B S hS Tnew.toFunctor Tnew.ι p,
        (congrFun (pointsMap_comp B S hS Tnew.toFunctor Tnew.ι W'.ι) p).symm⟩
    rw [hWrange] at hpW
    rcases hpW with hpU' | hpV'
    · exact absurd hpU' (hTnewAvoidsU' ⟨p, rfl⟩)
    · obtain ⟨v, hv⟩ := hpV'
      have hcompat : pointsMap B S hS Told.toFunctor Told.ι
            (pointsMap B S hS Tnew.toFunctor j p) =
          pointsMap B S hS V f (pointsMap B S hS V'.toFunctor V'.ι v) := by
        simpa only [← pointsMap_comp_apply, hj] using hv.symm
      obtain ⟨z, hzT, hzV⟩ := exists_point_of_isPullback_of_isAlgebraicSpace B S hS
        hOldPreAlg hToldAlg hsq.isAlgebraicSpace hW hpreOld
        (pointsMap B S hS Tnew.toFunctor j p)
        (pointsMap B S hS V'.toFunctor V'.ι v) hcompat
      have hOldInv : pointsMap B S hS (Told.preimage f).toFunctor (Told.fromPreimage f)
            (pointsMap B S hS Tnew.toFunctor oldInv p) =
          pointsMap B S hS Tnew.toFunctor j p := by
        simp only [← pointsMap_comp_apply, holdInv]
      have hMonoOld : Mono (Told.fromPreimage f) := inferInstance
      have hz : pointsMap B S hS Tnew.toFunctor oldInv p = z :=
        pointsMap_injective_of_mono B S hS (Told.fromPreimage f)
          (hOldInv.trans hzT.symm)
      refine ⟨v, ?_⟩
      change pointsMap B S hS (Told.preimage f).toFunctor (Told.preimage f).ι z =
        pointsMap B S hS V'.toFunctor V'.ι v at hzV
      simpa only [g, pointsMap_comp_apply, hz] using hzV.symm
  obtain ⟨g', hg'⟩ := (factorsThrough_openSubspace_iff_points B S hS
    hsq.isAlgebraicSpace hTnewAlg V' hV' g).2 hgPoints
  have hg'f : g' ≫ f' = Tnew.ι := by
    apply (cancel_mono W'.ι).1
    calc (g' ≫ f') ≫ W'.ι = (g' ≫ V'.ι) ≫ f := by
          rw [Category.assoc, hf', ← Category.assoc]
      _ = g ≫ f := by rw [hg']
      _ = Tnew.ι ≫ W'.ι := hgf
  -- The restriction of `f'` over the new complement is a split epimorphism onto it which is
  -- also a monomorphism, hence an isomorphism.
  have hpreNew : IsPullback (Tnew.fromPreimage f') (Tnew.preimage f').ι Tnew.ι f' :=
    Subfunctor.isPullback_preimage f' Tnew
  let sec : Tnew.toFunctor ⟶ (Tnew.preimage f').toFunctor :=
    hpreNew.lift (𝟙 Tnew.toFunctor) g' hg'f.symm
  have hsecMap : sec ≫ Tnew.fromPreimage f' = 𝟙 Tnew.toFunctor :=
    hpreNew.lift_fst (𝟙 Tnew.toFunctor) g' hg'f.symm
  have hsecIn : sec ≫ (Tnew.preimage f').ι = g' :=
    hpreNew.lift_snd (𝟙 Tnew.toFunctor) g' hg'f.symm
  have hcommOld : (Tnew.fromPreimage f' ≫ j) ≫ Told.ι =
      ((Tnew.preimage f').ι ≫ V'.ι) ≫ f := by
    rw [Category.assoc, hj, ← Category.assoc, hpreNew.w, Category.assoc, hf',
      ← Category.assoc]
  let kOld : (Tnew.preimage f').toFunctor ⟶ (Told.preimage f).toFunctor :=
    hpreOld.lift (Tnew.fromPreimage f' ≫ j) ((Tnew.preimage f').ι ≫ V'.ι) hcommOld
  have hkOldMap : kOld ≫ Told.fromPreimage f = Tnew.fromPreimage f' ≫ j :=
    hpreOld.lift_fst _ _ hcommOld
  have hkOldIn : kOld ≫ (Told.preimage f).ι = (Tnew.preimage f').ι ≫ V'.ι :=
    hpreOld.lift_snd _ _ hcommOld
  have hkOldInv : kOld = (Tnew.fromPreimage f' ≫ j) ≫ inv (Told.fromPreimage f) := by
    calc kOld = (kOld ≫ Told.fromPreimage f) ≫ inv (Told.fromPreimage f) := by simp
      _ = (Tnew.fromPreimage f' ≫ j) ≫ inv (Told.fromPreimage f) := by rw [hkOldMap]
  have hnewMapG : Tnew.fromPreimage f' ≫ g = (Tnew.preimage f').ι ≫ V'.ι := by
    calc Tnew.fromPreimage f' ≫ g =
          ((Tnew.fromPreimage f' ≫ j) ≫ inv (Told.fromPreimage f)) ≫
            (Told.preimage f).ι := by
            simp [g, oldInv, Category.assoc]
      _ = kOld ≫ (Told.preimage f).ι := by rw [← hkOldInv]
      _ = (Tnew.preimage f').ι ≫ V'.ι := hkOldIn
  have hnewFactor : Tnew.fromPreimage f' ≫ g' = (Tnew.preimage f').ι := by
    apply (cancel_mono V'.ι).1
    calc (Tnew.fromPreimage f' ≫ g') ≫ V'.ι = Tnew.fromPreimage f' ≫ (g' ≫ V'.ι) := by
          rw [Category.assoc]
      _ = Tnew.fromPreimage f' ≫ g := by rw [hg']
      _ = (Tnew.preimage f').ι ≫ V'.ι := hnewMapG
  have hnewPreId : Tnew.fromPreimage f' ≫ sec = 𝟙 (Tnew.preimage f').toFunctor := by
    refine hpreNew.hom_ext ?_ ?_
    · rw [Category.assoc, hsecMap, Category.comp_id, Category.id_comp]
    · rw [Category.assoc, hsecIn, hnewFactor, Category.id_comp]
  have hNewIso : IsIso (Tnew.fromPreimage f') := ⟨⟨sec, hnewPreId, hsecMap⟩⟩
  exact ⟨hV'.1, hU'', hf'etale, hClosed, hNewIso⟩

end AlgebraicGeometry.Space

end
