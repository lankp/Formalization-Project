/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupPropernessAndStrictTransformImageUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.ProperMorphismProperty
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowup
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupPropernessReesChart
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.OpenComplementAffineHom
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformComparisonOffExceptional
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformSpaceEtaleRestriction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.UniversalFirstOrderThickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImmersionFactorization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.QuasiSeparatedDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.KernelIdealEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedQuotientNoSupportedSections
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage
public import Preliminaries.Tags.StacksAttribute

/-!
# The image of a space in an admissible blowup, without side conditions

Let `S` be a scheme and let `X` be an algebraic space over `S`.  Stacks 0F49 concerns a morphism
`X ⟶ T` and a morphism `Y ⟶ T` of algebraic spaces over `S`, an open subspace `U ⊆ X`, and a
quasi-compact morphism `V ⟶ X ×_T Y` whose composite with the first projection factors through `U`.
Writing `Z ⊆ X ×_T Y` for the scheme-theoretic image of that morphism and `b : X' ⟶ X` for a
`U`-admissible blowup, the scheme-theoretic image of `V ⟶ X' ×_T Y` is the strict transform of `Z`
with respect to `b`.

The base algebraic space of the source is written `T` here, the name `B` being taken by the
ambient big fppf site; and `X' ×_T Y` is spelled `(X ×_T Y) ×_X X'`, which is the shape the
strict transform of `AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransform` lives
over and which
is canonically the same algebraic space.

## Main results

* `AlgebraicGeometry.Space.exists_lift_strictTransformPullback` is step (2): the lift
  `w : V ⟶ Z ×_X X'` of the source, whose image lies over the complement of the centre.
* The statements `AlgebraicGeometry.Space.isQuasiCompact_of_comp_fiberProductFirst`,
  `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_le_strictTransformInAmbient` and
  `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_eq_strictTransformInAmbient` of
  `AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage`
  are the shapes
  of the same results that take, as an explicit hypothesis, an input proved here.

## What is assumed

**Nothing.**
`AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_eq_strictTransformInAmbient_unconditional`
asks for what Stacks 0F49 asks for and nothing more.  Neither half of the equality of Stacks 0F49
is assumed in proving it.

The one external input is the properness of an admissible blowup, Stacks 085Z, which is
`AlgebraicGeometry.Space.isProper_of_isBlowupAlong_of_isFinitePresentation`, read off for a
`U`-admissible blowup as `AlgebraicGeometry.Space.IsAdmissibleBlowup.isProper`; it is proved at
the source's hypotheses through a surjective étale chart of `X` and carries no side condition.

## Implementation notes

The finite-type condition on the ideal cutting out the centre is spelled, as in Stacks 086B and
in `AlgebraicGeometry.Space.IsAdmissibleBlowup`, as finite presentation of the closed immersion
of the centre.

For Stacks 0F49 the exceptional divisor is `Zc.1.preimage b.hom`, the inverse image of the
centre along the blowup, which is the subspace `E` of the source.  The strict transform is
`AlgebraicGeometry.Space.strictTransform` of Stacks 0862 applied to the scheme-theoretic image
`Z` viewed as an algebraic space over `X`, so it is a closed subspace of `Z ×_X X'`, and
`AlgebraicGeometry.Space.strictTransformInAmbient` is its image in `(X ×_T Y) ×_X X'` under the
morphism induced by the closed immersion of `Z` into `X ×_T Y`.

The source's step (5) says that the surjection `𝒪_{Z'} ⟶ 𝒪_{Z''}` is an isomorphism because
`𝒪_{Z'}` has no nonzero sections supported on the exceptional divisor.  That is used here in its
ideal-theoretic form, which needs no structure sheaf of `Z'` and no quotient: the defining ideal
of the scheme-theoretic image `Z''` consists, by part (2) of Stacks 082Z, of the local functions
killed by `V`, each of which is supported on the exceptional divisor by step (4); and the ideal
of sections supported on the exceptional divisor *is* the defining ideal of `Z'`, which for a
blowup is `AlgebraicGeometry.Space.definingIdealSheaf_strictTransform_of_isBlowupAlong`.  So the
defining ideal of `Z''` is contained in that of `Z'`, and the injectivity half of Stacks 03MB
turns that into `Z' ⊆ Z''`.  This is why the preamble of the section containing Stacks 0862 — the
local principality of the exceptional divisor and the affineness of the complement — is not
needed, and why Stacks 0863 part (3) is not quoted.

## References

* [Stacks Project, Tag 085Z](https://stacks.math.columbia.edu/tag/085Z)
* [Stacks Project, Tag 0F49](https://stacks.math.columbia.edu/tag/0F49)
* [Stacks Project, Tag 085R](https://stacks.math.columbia.edu/tag/085R)
* [Stacks Project, Tag 085T](https://stacks.math.columbia.edu/tag/085T)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0863](https://stacks.math.columbia.edu/tag/0863)
* [Stacks Project, Tag 082Z](https://stacks.math.columbia.edu/tag/082Z)
* [Stacks Project, Tag 03KS](https://stacks.math.columbia.edu/tag/03KS)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance (priority := high) hasLimit_cospan_presheaf_BlowupProperness
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### Two general facts about closed subspaces -/

section Generic

/- The sections of `𝒪_P` are indexed by the objects of `(smallEtaleRingedSite B S hS P.1 P.2).C`,
which is `SmallEtale B S hS P.1` only after unfolding
`AlgebraicGeometry.Space.smallEtaleRingedSite`; a chart presented as an object of the latter is
therefore not type-correct at `implicit` transparency without this. -/
attribute [local implicit_reducible] smallEtaleRingedSite

/-- **A closed subspace cut out by the sections supported on `T` contains every étale subspace
that misses `T`.**  Let `H ⊆ P` be a closed subspace of an algebraic space whose defining ideal
sheaf of Stacks 03MB is the ideal of sections of `𝒪_P` supported on a set of points `T`
(Stacks 0859), and let `can : Q ⟶ P` be an étale morphism no point of whose source lies over
`T`.  Then `can` factors through `H`.

On an étale chart `D` of `Q` the defining ideal of `can^{-1}H` is the defining ideal of `H` on
the postcomposed chart of `P` (Stacks 082Z, the étale-localization computation
`AlgebraicGeometry.Space.definingIdealAt_preimage_eq_definingIdealAt_smallEtalePostcomp`), which
by hypothesis is the ideal of sections supported on `T`, which is the ideal of sections of
`𝒪_Q` supported on `|can|^{-1}T = ∅`
(`AlgebraicGeometry.Space.supportedSectionsUnit_obj_postcomp`), and a section with empty support
is zero.  So `can^{-1}H` has zero defining ideal on every chart and is the whole of `Q` by the
injectivity half of Stacks 03MB. -/
theorem range_le_of_definingIdealSheaf_eq_supportedSections
    {Q P : AlgebraicSpaces B S hS} (can : Q ⟶ P) (hcan : IsEtale B S hS can.hom)
    (T : Set (points B S hS P.1)) (H : ClosedSubspaces B S hS P.1)
    (hH : definingIdealSheaf B S hS P H =
      supportedSectionsSubmodule B S hS P.1 P.2 T
        (SheafOfModules.unit (structureRingSheaf B S hS P)))
    (hT : pointsMap B S hS Q.1 can.hom ⁻¹' T = ∅) :
    Subfunctor.range can.hom ≤ H.1 := by
  set Hp : ClosedSubspaces B S hS Q.1 :=
    ⟨H.1.preimage can.hom, isClosedSubspace_preimage B S hS can.hom H.1 P.2 Q.2 H.2⟩ with hHp
  have key : ∀ D : SmallEtale B S hS Q.1, definingIdealAt B S hS Q Hp (op D) = ⊥ := by
    intro D
    have h1 : definingIdealAt B S hS Q Hp (op D) =
        definingIdealAt B S hS P H (op ((smallEtalePostcomp B S hS can hcan).obj D)) :=
      (definingIdealAt_preimage_eq_definingIdealAt_smallEtalePostcomp B S hS can hcan H D).symm
    have h2 := (supportedSectionsUnit_obj_postcomp B S hS can hcan T
      (pointsMap B S hS Q.1 can.hom ⁻¹' T) rfl D).symm
    rw [hT] at h2
    have h4 : (supportedSectionsSubmodule B S hS Q.1 Q.2 (∅ : Set (points B S hS Q.1))
        (SheafOfModules.unit (structureRingSheaf B S hS Q))).toSubmodule.obj (op D) = ⊥ := by
      refine le_antisymm (fun s hs => ?_) bot_le
      simp only [Submodule.mem_bot]
      refine eq_zero_of_supportOfSection_eq_empty
        (F := moduleAddSheaf B S hS Q.1 Q.2 (SheafOfModules.unit (structureRingSheaf B S hS Q)))
        D s ?_
      refine Set.eq_empty_iff_forall_notMem.2 fun y hy => ?_
      exact ((mem_supportedSectionsSubmodule_iff B S hS Q.1 Q.2 ∅ _ D s).1 hs) hy
    rw [h1, ← definingIdealSheaf_obj, hH]
    exact h2.trans h4
  rw [← Subfunctor.preimage_eq_top_iff]
  exact top_le_iff.1 (le_of_forall_definingIdealAt_le B S hS Q
    ⟨⊤, isClosedSubspace_top B S hS Q⟩ Hp fun D _ => (key D) ▸ bot_le)

end Generic

/-! ### The ambient fibre products of Stacks 0F49 -/

section Ambient

variable {T X Y X' : AlgebraicSpaces B S hS}

/-- **The exceptional preimage, computed through the projection to the source.**  For the
exceptional divisor `b⁻¹Zc` of a morphism `b : A' ⟶ A` and an algebraic space `f : Xs ⟶ A` over
`A`, the exceptional preimage `pr_{A'}^{-1}(b⁻¹Zc)` of
`AlgebraicGeometry.Space.exceptionalPreimage` in `Xs ×_A A'` is the inverse image of `Zc` along
the composite `Xs ×_A A' ⟶ Xs ⟶ A`.  This is the cartesian square `pr_{Xs} ≫ f = pr_{A'} ≫ b`
read on subfunctors. -/
theorem exceptionalPreimage_preimage_eq {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A)
    (b : A' ⟶ A) (Zc : Subfunctor A.1) :
    exceptionalPreimage B S hS f b (Zc.preimage b.hom) =
      Zc.preimage ((strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) := by
  change (Zc.preimage b.hom).preimage (pullback.snd f.hom b.hom) = _
  rw [← Subfunctor.preimage_comp, ← pullback.condition]
  rfl

/-- **The exceptional preimage on points.**  The set of points of
`pr_{A'}^{-1}(b⁻¹Zc) ⊆ Xs ×_A A'` is the inverse image of the point set of the centre `Zc` along
the composite `Xs ×_A A' ⟶ Xs ⟶ A`.

This is `AlgebraicGeometry.Space.exceptionalPreimage_preimage_eq` read on points, by Stacks 03H4
in the form `AlgebraicGeometry.Space.range_pointsMap_preimage_ι`. -/
theorem exceptionalPreimageSet_eq_preimage_centre {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A)
    (b : A' ⟶ A) (Zc : ClosedSubspaces B S hS A.1) :
    exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom) =
      pointsMap B S hS (strictTransformPullback B S hS f b).1
          ((strictTransformPullbackToSource B S hS f b).hom ≫ f.hom) ⁻¹'
        subspacePointSet B S hS A.1 Zc.1 := by
  rw [show exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom) =
    subspacePointSet B S hS (strictTransformPullback B S hS f b).1
      (exceptionalPreimage B S hS f b (Zc.1.preimage b.hom)) from rfl,
    exceptionalPreimage_preimage_eq B S hS f b Zc.1]
  exact range_pointsMap_preimage_ι B S hS _ Zc.1

/-- **The part of `Xs ×_A A'` lying over the complement of the centre is the complement of the
exceptional preimage, on points.**  The point set of the inverse image of `A ∖ Zc` along
`Xs ×_A A' ⟶ Xs ⟶ A` is the complement of the point set `|pr_{A'}^{-1}(b⁻¹Zc)|` of the
exceptional preimage.

Both sides are computed by Stacks 03H4 in the form
`AlgebraicGeometry.Space.range_pointsMap_preimage_ι` as inverse images along that composite, of
the complement of `|Zc|` on the left — Stacks 03BZ in the form
`AlgebraicGeometry.Space.subspacePointSet_openComplement` — and of `|Zc|` on the right. -/
theorem subspacePointSet_preimage_openComplement_eq_compl_exceptionalPreimageSet
    {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A) (b : A' ⟶ A)
    (Zc : ClosedSubspaces B S hS A.1) :
    subspacePointSet B S hS (strictTransformPullback B S hS f b).1
        (((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
          (strictTransformPullbackToSource B S hS f b).hom) =
      (exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom))ᶜ := by
  rw [show subspacePointSet B S hS (strictTransformPullback B S hS f b).1
      (((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom) =
    Set.range (pointsMap B S hS
      ((((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom)).toFunctor
      ((((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom)).ι) from rfl,
    range_pointsMap_preimage_ι B S hS (strictTransformPullbackToSource B S hS f b).hom
      ((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom),
    range_pointsMap_preimage_ι B S hS f.hom (openComplementOfClosedSubspace B S hS A Zc).1,
    show Set.range (pointsMap B S hS (openComplementOfClosedSubspace B S hS A Zc).1.toFunctor
        (openComplementOfClosedSubspace B S hS A Zc).1.ι) =
      subspacePointSet B S hS A.1 (openComplementOfClosedSubspace B S hS A Zc).1 from rfl,
    subspacePointSet_openComplement B S hS A Zc,
    exceptionalPreimageSet_eq_preimage_centre B S hS f b Zc, pointsMap_comp, Set.preimage_comp,
    Set.preimage_compl, Set.preimage_compl]

/-- The part of `Xs ×_A A'` lying over the complement of the centre is an open subspace. -/
private theorem isOpenSubspace_preimage_preimage_openComplement
    {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A) (b : A' ⟶ A)
    (Zc : ClosedSubspaces B S hS A.1) :
    IsOpenSubspace B S hS
      (((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom) :=
  isOpenSubspace_preimage B S hS (strictTransformPullbackToSource B S hS f b).hom _ Xs.2
    (strictTransformPullback B S hS f b).2
    (isOpenSubspace_preimage B S hS f.hom _ A.2 Xs.2
      (openComplementOfClosedSubspace B S hS A Zc).2)

/-- **The part of `Xs ×_A A'` lying over the complement of the centre is contained in the strict
transform.**  For `b : A' ⟶ A` the blowup of `A` in `Zc` and `f : Xs ⟶ A` an algebraic space over
`A`, the inverse image of `A ∖ Zc` along `Xs ×_A A' ⟶ Xs ⟶ A` is contained in the strict
transform of `Xs` with respect to `b`.

For a blowup the strict transform is honestly cut out by the ideal of sections supported on the
exceptional preimage,
`AlgebraicGeometry.Space.definingIdealSheaf_strictTransform_of_isBlowupAlong`, and that part of
`Xs ×_A A'` is an open subspace — hence an étale algebraic space over `Xs ×_A A'` — no point of
which lies on the exceptional preimage, by
`AlgebraicGeometry.Space.subspacePointSet_preimage_openComplement_eq_compl_exceptionalPreimageSet`.
So `AlgebraicGeometry.Space.range_le_of_definingIdealSheaf_eq_supportedSections` applies.

This is the content of Stacks 085T part (1) that the strict transform sees: away from the centre
the blowup is an isomorphism, so nothing is cut away there. -/
theorem preimage_openComplement_le_strictTransform_of_isBlowupAlong
    {A Xs A' : AlgebraicSpaces B S hS} (f : Xs ⟶ A) (b : A' ⟶ A)
    (Zc : ClosedSubspaces B S hS A.1) (hbl : IsBlowupAlong B S hS Zc b) :
    ((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
        (strictTransformPullbackToSource B S hS f b).hom ≤
      (strictTransform B S hS f b (Zc.1.preimage b.hom)).1 := by
  set Co : Subfunctor (strictTransformPullback B S hS f b).1 :=
    ((openComplementOfClosedSubspace B S hS A Zc).1.preimage f.hom).preimage
      (strictTransformPullbackToSource B S hS f b).hom with hCo
  have hOpen : IsOpenSubspace B S hS Co :=
    isOpenSubspace_preimage_preimage_openComplement B S hS f b Zc
  have hT : pointsMap B S hS Co.toFunctor Co.ι ⁻¹'
      exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom) = ∅ := by
    have hcompl := subspacePointSet_preimage_openComplement_eq_compl_exceptionalPreimageSet
      B S hS f b Zc
    exact Set.eq_empty_iff_forall_notMem.2 fun x hx => hcompl.le ⟨x, rfl⟩ hx
  have h := range_le_of_definingIdealSheaf_eq_supportedSections B S hS
    (ObjectProperty.homMk Co.ι : (⟨Co.toFunctor, hOpen.1⟩ : AlgebraicSpaces B S hS) ⟶
      strictTransformPullback B S hS f b)
    (isEtale_ι_of_isOpenSubspace hOpen)
    (exceptionalPreimageSet B S hS f b (Zc.1.preimage b.hom))
    (strictTransform B S hS f b (Zc.1.preimage b.hom))
    (definingIdealSheaf_strictTransform_of_isBlowupAlong B S hS f b Zc hbl) hT
  rwa [show (ObjectProperty.homMk Co.ι : (⟨Co.toFunctor, hOpen.1⟩ : AlgebraicSpaces B S hS) ⟶
    strictTransformPullback B S hS f b).hom = Co.ι from rfl, Subfunctor.range_ι] at h

/-- **The morphism `Z ×_X X' ⟶ (X ×_T Y) ×_X X'` is a base change of the closed immersion of
`Z`.**  This is step (1) of the source's proof of Stacks 0F49: the two ambient fibre products sit
in a cartesian square over the closed immersion `Z ⟶ X ×_T Y` and the projection to `X ×_T Y`.

Pasting: the square for `Z ×_X X'` is the base change of `b` along `Z ⟶ X ×_T Y ⟶ X`, which is
the composite of the base change of `b` along `X ×_T Y ⟶ X` with the base change of
`Z ⟶ X ×_T Y`, so `CategoryTheory.IsPullback.of_right` splits off the left-hand square. -/
theorem isPullback_strictTransformToAmbient (p : X ⟶ T) (q : Y ⟶ T) (b : X' ⟶ X)
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p q).1) :
    IsPullback (strictTransformToAmbient B S hS p q b Z)
      (pullback.fst (closedSubspaceFirst B S hS p q Z).hom b.hom)
      (pullback.fst (fiberProductFirst B S hS p q).hom b.hom) Z.1.ι := by
  have hsnd : strictTransformToAmbient B S hS p q b Z ≫
      pullback.snd (fiberProductFirst B S hS p q).hom b.hom =
      pullback.snd (closedSubspaceFirst B S hS p q Z).hom b.hom :=
    pullback.lift_snd _ _ _
  have hs : IsPullback (strictTransformToAmbient B S hS p q b Z ≫
        pullback.snd (fiberProductFirst B S hS p q).hom b.hom)
      (pullback.fst (closedSubspaceFirst B S hS p q Z).hom b.hom) b.hom
      (Z.1.ι ≫ (fiberProductFirst B S hS p q).hom) := by
    rw [hsnd]
    exact (IsPullback.of_hasPullback (closedSubspaceFirst B S hS p q Z).hom b.hom).flip
  exact IsPullback.of_right hs (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (fiberProductFirst B S hS p q).hom b.hom).flip

end Ambient

/-! ### The image of a space in an admissible blowup -/

section Image

variable {T X Y V X' : AlgebraicSpaces B S hS}

/-- **Step (2) of the source's proof of Stacks 0F49: the lift of `V` to `Z ×_X X'`.**  In the
setting of Stacks 0F49 — `v : V ⟶ X ×_T Y` with `v ≫ pr_X` factoring through `U`, a closed
subspace `Z ⊆ X ×_T Y` through which `v` factors, and a lift `v' : V ⟶ (X ×_T Y) ×_X X'` of `v`
— there is a morphism `w : V ⟶ Z ×_X X'` whose composite with
`AlgebraicGeometry.Space.strictTransformToAmbient` is `v'`, whose composite with the projection
to `Z` is the given factorization, and whose image lies in the part of `Z ×_X X'` over the
complement of the centre `Zc`.

The morphism is the one the fibre product `Z ×_X X'` supplies for the factorization of `v`
through `Z` and the composite `V ⟶ (X ×_T Y) ×_X X' ⟶ X'`; the two agree over `X` because `v'`
lifts `v`.  Its image avoids the centre because `v ≫ pr_X` factors through `U`, which is disjoint
from `Zc`, so no point of `V` maps into `|Zc|`, and the part of `Z ×_X X'` over the complement is
cut out by exactly that condition on points
(`AlgebraicGeometry.Space.subspacePointSet_preimage_openComplement_eq_compl_exceptionalPreimageSet`
together with Stacks 03IE in the form
`AlgebraicGeometry.Space.factorsThrough_openSubspace_iff_points`). -/
theorem exists_lift_strictTransformPullback (p : X ⟶ T) (q : Y ⟶ T)
    (U : OpenSubspaces B S hS X.1) (Zc : ClosedSubspaces B S hS X.1) (b : X' ⟶ X)
    (hdisj : Disjoint (subspacePointSet B S hS X.1 U.1)
      (subspacePointSet B S hS X.1 Zc.1))
    (Z : ClosedSubspaces B S hS (AlgebraicSpaces.fiberProduct B S hS p q).1)
    (v : V ⟶ AlgebraicSpaces.fiberProduct B S hS p q)
    (vZ : V.1 ⟶ Z.1.toFunctor) (hvZ : vZ ≫ Z.1.ι = v.hom)
    (v' : V.1 ⟶ (strictTransformPullback B S hS (fiberProductFirst B S hS p q) b).1)
    (hv' : v' ≫ pullback.fst (fiberProductFirst B S hS p q).hom b.hom = v.hom)
    (hvU : Subfunctor.range (v.hom ≫ (fiberProductFirst B S hS p q).hom) ≤ U.1) :
    ∃ w : V.1 ⟶ (strictTransformPullback B S hS (closedSubspaceFirst B S hS p q Z) b).1,
      w ≫ strictTransformToAmbient B S hS p q b Z = v' ∧
      w ≫ (strictTransformPullbackToSource B S hS
          (closedSubspaceFirst B S hS p q Z) b).hom = vZ ∧
      Subfunctor.range w ≤
        ((openComplementOfClosedSubspace B S hS X Zc).1.preimage
            (closedSubspaceFirst B S hS p q Z).hom).preimage
          (strictTransformPullbackToSource B S hS (closedSubspaceFirst B S hS p q Z) b).hom := by
  set w := (isPullback_strictTransformToAmbient B S hS p q b Z).lift v' vZ
    (hv'.trans hvZ.symm) with hwdef
  have hw1 : w ≫ strictTransformToAmbient B S hS p q b Z = v' :=
    (isPullback_strictTransformToAmbient B S hS p q b Z).lift_fst _ _ _
  have hw2 : w ≫ (strictTransformPullbackToSource B S hS
      (closedSubspaceFirst B S hS p q Z) b).hom = vZ :=
    (isPullback_strictTransformToAmbient B S hS p q b Z).lift_snd _ _ _
  refine ⟨w, hw1, hw2, ?_⟩
  -- The image of `w` avoids the centre.
  have hwfac : (w ≫ (strictTransformPullbackToSource B S hS
          (closedSubspaceFirst B S hS p q Z) b).hom) ≫
        (closedSubspaceFirst B S hS p q Z).hom =
      v.hom ≫ (fiberProductFirst B S hS p q).hom := by
    rw [hw2, show (closedSubspaceFirst B S hS p q Z).hom =
      Z.1.ι ≫ (fiberProductFirst B S hS p q).hom from rfl, ← Category.assoc, hvZ]
  have hCoOpen := isOpenSubspace_preimage_preimage_openComplement B S hS
    (closedSubspaceFirst B S hS p q Z) b Zc
  have hpts : Set.range (pointsMap B S hS V.1 w) ⊆
      subspacePointSet B S hS
        (strictTransformPullback B S hS (closedSubspaceFirst B S hS p q Z) b).1
        (((openComplementOfClosedSubspace B S hS X Zc).1.preimage
            (closedSubspaceFirst B S hS p q Z).hom).preimage
          (strictTransformPullbackToSource B S hS
            (closedSubspaceFirst B S hS p q Z) b).hom) := by
    rw [subspacePointSet_preimage_openComplement_eq_compl_exceptionalPreimageSet B S hS
        (closedSubspaceFirst B S hS p q Z) b Zc,
      exceptionalPreimageSet_eq_preimage_centre B S hS
        (closedSubspaceFirst B S hS p q Z) b Zc]
    rintro x ⟨y, rfl⟩
    intro hmem
    rw [Set.mem_preimage, ← pointsMap_comp_apply, ← Category.assoc, hwfac] at hmem
    exact Set.disjoint_left.1 hdisj
      ⟨pointsMap B S hS V.1
          (Subfunctor.lift (v.hom ≫ (fiberProductFirst B S hS p q).hom) hvU) y,
        by rw [← pointsMap_comp_apply, Subfunctor.lift_ι]⟩ hmem
  obtain ⟨k, hk⟩ := (factorsThrough_openSubspace_iff_points B S hS
    (strictTransformPullback B S hS (closedSubspaceFirst B S hS p q Z) b).2 V.2 _
    hCoOpen w).2 hpts
  rw [← hk]
  exact (Subfunctor.range_comp_le _ _).trans (Subfunctor.range_ι _).le

end Image

end AlgebraicGeometry.Space

end
