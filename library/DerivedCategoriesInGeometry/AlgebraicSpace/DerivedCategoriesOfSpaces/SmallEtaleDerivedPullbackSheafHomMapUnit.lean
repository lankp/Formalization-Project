/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SmallEtaleDerivedPullbackSheafHomMapUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedPullbackSheafHomMap
public import Mathlib.AlgebraicGeometry.Sites.ConstantSheaf
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackModelAbstract
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedSheafHomShiftedUnit
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomLocalization
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.CohomologyOnSites.Monoidal.CanonicalDerivedTensorComparison
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.DerivedCategories.Shift.TensorRightOfShiftedUnit
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Derived pullback of the derived internal Hom out of a translate of the structure sheaf

Let `f : X ⟶ Y` be a morphism of algebraic spaces. The canonical map `Lf^*R𝓗om(K, L) ⟶ R𝓗om(Lf^*K,
Lf^*L)` ([Stacks, Tag 08I3];
`AlgebraicGeometry.Space.smallEtaleDerivedPullbackSheafHomMap`) is an isomorphism for every `L`
when `K` is isomorphic to a translate `𝒪_Y[0]⟦n⟧` of the structure sheaf.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleShiftedUnit`: the translate `𝒪_X[0]⟦n⟧`.
* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackShiftedUnitIso`:
  `Lf^*(𝒪_Y[0]⟦n⟧) ≅ 𝒪_X[0]⟦n⟧`.

## Main results

* `AlgebraicGeometry.Space.isEquivalence_smallEtaleDerivedSheafHom_obj_of_iso`:
  `R𝓗om(P, -)` is an autoequivalence of `D(𝒪_X)` for `P ≅ 𝒪_X[0]⟦n⟧`.
* `AlgebraicGeometry.Space.isEquivalence_tensorRightOf_smallEtaleDerivedTensor_of_iso`: so is
  `- ⊗^L P`.
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_iso_shiftedUnit`:
  the canonical map is an isomorphism out of `K ≅ 𝒪_Y[0]⟦n⟧`.
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_singleFunctor_unit`:
  the same at the structure sheaf placed in an arbitrary degree.

## References

* [Stacks Project, Tag 08I3](https://stacks.math.columbia.edu/tag/08I3)
* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.Cohomology.DerivedInternalHomPullback

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel
attribute [local instance 2000] abelianSmallEtaleModules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- The translate `𝒪_X[0]⟦n⟧` of the structure sheaf of an algebraic space placed in degree
zero. -/
abbrev smallEtaleShiftedUnit (X : AlgebraicSpaces B S hS) (n : ℤ) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  ((DerivedCategory.singleFunctor
    (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) 0).obj
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS X)))⟦n⟧

/-- **`R𝓗om(P, -)` is an autoequivalence of `D(𝒪_X)` when `P` is a translate of the structure
sheaf.** -/
theorem isEquivalence_smallEtaleDerivedSheafHom_obj_of_iso (X : AlgebraicSpaces B S hS)
    {P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))} (n : ℤ)
    (e : P ≅ smallEtaleShiftedUnit B S hS X n) :
    ((smallEtaleDerivedSheafHom B S hS X).obj (op P)).IsEquivalence := by
  let E := smallEtaleModelDerivedEquivalence B S hS X
  let M := smallEtaleModelRingedSite B S hS X.1 X.2
  have e' : E.functor.obj P ≅ (RingedSite.derivedStructureSheaf M)⟦n⟧ :=
    E.functor.mapIso e ≪≫
      ((smallEtaleModelModulesEquivalence B S hS X).functor.mapDerivedCategory.commShiftIso
        n).app _ ≪≫
      (shiftFunctor _ n).mapIso (smallEtaleModelDerivedStructureSheafIso B S hS X)
  have := RingedSite.isEquivalence_derivedSheafHomBifunctor_obj_of_iso M n e'
  exact inferInstanceAs
    ((E.functor ⋙ (RingedSite.derivedSheafHomBifunctor M).obj (op (E.functor.obj P))) ⋙
      E.inverse).IsEquivalence

/-- **Tensoring with a translate of the structure sheaf is an autoequivalence of `D(𝒪_X)`.** -/
theorem isEquivalence_tensorRightOf_smallEtaleDerivedTensor_of_iso (X : AlgebraicSpaces B S hS)
    {P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))} (n : ℤ)
    (e : P ≅ smallEtaleShiftedUnit B S hS X n) :
    (DCAG.ProjectionFormula.tensorRightOf
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X)) P).IsEquivalence := by
  have := isEquivalence_smallEtaleDerivedSheafHom_obj_of_iso X n e
  have :=
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS X P).isEquivalence_left_of_isEquivalence_right
  exact Functor.isEquivalence_of_iso
    (Functor.tensorRightOfUncurryIso (smallEtaleDerivedTensor B S hS X) P).symm

variable {X Y : AlgebraicSpaces B S hS}

/-- `Lf^*(𝒪_Y[0]⟦n⟧) ≅ 𝒪_X[0]⟦n⟧`: the derived pullback of a translate of the structure sheaf. -/
def smallEtaleDerivedModulePullbackShiftedUnitIso (f : X ⟶ Y) (n : ℤ) :
    (smallEtaleDerivedModulePullback B S hS f).obj (smallEtaleShiftedUnit B S hS Y n) ≅
      smallEtaleShiftedUnit B S hS X n :=
  ((smallEtaleDerivedModulePullback B S hS f).commShiftIso n).app _ ≪≫
    (shiftFunctor _ n).mapIso (smallEtaleDerivedModulePullbackUnitIso f)

/-- **Stacks 08I3 out of a translate of the structure sheaf.** For `f : X ⟶ Y` and
`K ≅ 𝒪_Y[0]⟦n⟧`, the map `Lf^*R𝓗om(K, L) ⟶ R𝓗om(Lf^*K, Lf^*L)` is an isomorphism for every `L`. -/
theorem isIso_smallEtaleDerivedPullbackSheafHomMap_of_iso_shiftedUnit (f : X ⟶ Y)
    {K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))} (n : ℤ)
    (e : K ≅ smallEtaleShiftedUnit B S hS Y n)
    (L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap f K L) := by
  have := isEquivalence_tensorRightOf_smallEtaleDerivedTensor_of_iso Y n e
  have := isEquivalence_tensorRightOf_smallEtaleDerivedTensor_of_iso X n
    ((smallEtaleDerivedModulePullback B S hS f).mapIso e ≪≫
      smallEtaleDerivedModulePullbackShiftedUnitIso f n)
  exact Transpose.isIso_homComparison_of_isEquivalence _ _ _ _ _ _ _ _
    (tensorHomEquivNaturalLeft_smallEtale B S hS Y) (tensorHomEquivNaturalLeft_smallEtale B S hS X)
    K L

/-- **Stacks 08I3 at the structure sheaf placed in an arbitrary degree**: for `f : X ⟶ Y` and
`K = 𝒪_Y[-i]`, the map `Lf^*R𝓗om(K, L) ⟶ R𝓗om(Lf^*K, Lf^*L)` is an isomorphism for every `L`. -/
theorem isIso_smallEtaleDerivedPullbackSheafHomMap_singleFunctor_unit (f : X ⟶ Y) (i : ℤ)
    (L : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap f
      ((DerivedCategory.singleFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) i).obj
        (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y))) L) :=
  isIso_smallEtaleDerivedPullbackSheafHomMap_of_iso_shiftedUnit f (-i)
    (((DerivedCategory.singleFunctors _).shiftIso (-i) i 0 (by lia)).app _).symm L

end AlgebraicGeometry.Space

end
