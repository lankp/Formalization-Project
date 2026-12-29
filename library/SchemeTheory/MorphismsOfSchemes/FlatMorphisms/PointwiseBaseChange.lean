/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/FlatMorphisms/PointwiseBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.PointwiseOpenLocus
public import SchemeTheory.MoreOnMorphisms.Morphisms.FlatMorphisms.FlatLocusBaseChange
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterion
public import Preliminaries.Tags.StacksAttribute

/-!
# Flatness at a point under base change

Flatness of a morphism of schemes at a point is preserved by an arbitrary base change, and it
descends along a base change of a flat morphism.  Together the two say that for a cartesian
square whose horizontal base morphism is flat, a point of the fibre product is a point of
flatness of the base-changed morphism exactly when its image is a point of flatness of the
original one.  This is the pointwise half of the flat locus of
[Stacks, Tag 047C] for the structure sheaf.

## Main definitions

This file introduces no definitions.

## Main results

* `AlgebraicGeometry.isFlatAt_of_isPullback`: preservation under an arbitrary base change.

## Implementation notes

Preservation is `AlgebraicGeometry.isFlatAt_pullback_fst_of_isFlatAt`, which is stated for the
canonical fibre product, transported along the comparison isomorphism of an arbitrary cartesian
square; the transport is `AlgebraicGeometry.isFlatAt_comp_of_isIso`.

Descent is flat permanence: the stalk of the fibre product is flat over the stalk of the base
and faithfully flat over the stalk of the original source, a flat local homomorphism of local
rings being faithfully flat.  No finiteness hypothesis is used anywhere.

## References

* [Stacks Project, Tag 047C](https://stacks.math.columbia.edu/tag/047C)
* [Stacks Project, Tag 039V](https://stacks.math.columbia.edu/tag/039V)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- Precomposing with an isomorphism of schemes does not affect flatness at a point. -/
public theorem isFlatAt_comp_of_isIso {P Q A : Scheme.{u}} (e : P ⟶ Q) [IsIso e]
    (q : Q ⟶ A) (t : P) (hflat : IsFlatAt q.toLRSHom.toShHom (e t)) :
    IsFlatAt (e ≫ q).toLRSHom.toShHom t := by
  have hbij : Function.Bijective (e.stalkMap t).hom := ConcreteCategory.bijective_of_isIso _
  have hcomp : ((q.stalkMap (e t) ≫ e.stalkMap t).hom).Flat := by
    rw [CommRingCat.hom_comp]
    exact (RingHom.Flat.comp_iff_of_bijective_left hbij).mpr hflat
  have heq := congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp e q t)
  change ((e ≫ q).stalkMap t).hom.Flat
  exact heq ▸ hcomp

/-- **Base change of flatness at a point.**  In a cartesian square the projection to the new
base is flat at a point as soon as the morphism it is a base change of is flat at the image
point. -/
public theorem isFlatAt_of_isPullback {P A X' Y' : Scheme.{u}} {p : P ⟶ A} {q : P ⟶ X'}
    {w : A ⟶ Y'} {f : X' ⟶ Y'} (hsq : IsPullback p q w f) (t : P)
    (hflat : IsFlatAt f.toLRSHom.toShHom (q t)) :
    IsFlatAt p.toLRSHom.toShHom t := by
  have hsnd : (pullback.snd w f) (hsq.isoPullback.hom t) = q t := by
    rw [← Scheme.Hom.comp_apply, hsq.isoPullback_hom_snd]
  have hbase : IsFlatAt (pullback.fst w f).toLRSHom.toShHom (hsq.isoPullback.hom t) :=
    isFlatAt_pullback_fst_of_isFlatAt w f _ (by rwa [hsnd])
  exact hsq.isoPullback_hom_fst ▸
    isFlatAt_comp_of_isIso hsq.isoPullback.hom (pullback.fst w f) t hbase

end AlgebraicGeometry
