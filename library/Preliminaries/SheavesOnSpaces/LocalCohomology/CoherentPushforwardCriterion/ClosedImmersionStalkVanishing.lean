/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalCohomology/CoherentPushforwardCriterion/
ClosedImmersionStalkVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbedding

/-!
# Stalks of the direct image under a closed immersion of schemes

Let `i : Z ⟶ X` be a morphism of schemes that is a closed embedding of spaces, and `M` an
`𝒪_Z`-module. The stalk of `i_* M` at a point outside the image of `i` is zero.

## Main results

* `AlgebraicGeometry.isZero_stalkFunctor_pushforward_of_notMemRange`: for the stalk as a module.
* `AlgebraicGeometry.subsingleton_stalk_pushforward_of_notMemRange`: for the stalk of the presheaf
  of abelian groups.

## References

* [Stacks Project, Tag 00AE](https://stacks.math.columbia.edu/tag/00AE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace AlgebraicGeometry

/-- Let `i : Z ⟶ X` be a morphism of schemes that is a closed embedding of spaces. The
`𝒪_{X,x}`-module `(i_* M)_x` is zero for `x` outside the image of `i`. -/
theorem isZero_stalkFunctor_pushforward_of_notMemRange {Z X : Scheme.{u}} (i : Z ⟶ X)
    (hi : Topology.IsClosedEmbedding (ConcreteCategory.hom i.base)) (M : Z.Modules) (x : X)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.base)) :
    IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor X.ringCatSheaf x).obj
      ((Scheme.Modules.pushforward i).obj M)) :=
  DCAG.ClosedImmersion.isZero_stalk_modulePushforward_of_notMemRange
    (Z := Z.toLocallyRingedSpace.toRingedSpace) (X := X.toLocallyRingedSpace.toRingedSpace)
    i.toLRSHom.toShHom hi M x hx

/-- Let `i : Z ⟶ X` be a morphism of schemes that is a closed embedding of spaces. The abelian
group `(i_* M)_x` is trivial for `x` outside the image of `i`. -/
theorem subsingleton_stalk_pushforward_of_notMemRange {Z X : Scheme.{u}} (i : Z ⟶ X)
    (hi : Topology.IsClosedEmbedding (ConcreteCategory.hom i.base)) (M : Z.Modules) (x : X)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.base)) :
    Subsingleton (TopCat.Presheaf.stalk (C := Ab.{u})
      ((Scheme.Modules.pushforward i).obj M).val.presheaf x) :=
  ModuleCat.subsingleton_of_isZero (isZero_stalkFunctor_pushforward_of_notMemRange i hi M x hx)

/-- For a closed immersion of schemes `i : Z ⟶ X`, the abelian group `(i_* M)_x` is trivial for
`x` outside the image of `i`. -/
theorem subsingleton_stalk_pushforward_of_notMemRange' {Z X : Scheme.{u}} (i : Z ⟶ X)
    [IsClosedImmersion i] (M : Z.Modules) (x : X)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.base)) :
    Subsingleton (TopCat.Presheaf.stalk (C := Ab.{u})
      ((Scheme.Modules.pushforward i).obj M).val.presheaf x) :=
  subsingleton_stalk_pushforward_of_notMemRange i (IsClosedImmersion.isClosedEmbedding i) M x hx

end AlgebraicGeometry
