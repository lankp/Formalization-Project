/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.CohomologyBaseChangeChartReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsAffine
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeCoefficients
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangePseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompactQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperSupportSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedPullbackSheafHomMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardBound
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedDerivedPullbackQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.RightTExactnessGeneral
public import Preliminaries.DerivedCategories.LocallySmallRoof

/-!
# Cohomology and base change for the derived internal Hom

This file has two maps that enter the base change of `R𝓗om(E, 𝒢^•)` for a perfect object `E` and a
bounded complex of modules `𝒢^•` ([Stacks, Tag 0A1R]): the comparison of the derived with the
degreewise pullback of a complex, and the pullback map of `R𝓗om`, described as an adjoint.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleDerivedModulePullbackQComparison`: the comparison
  `Lg^*𝒢^• ⟶ g^*𝒢^•` from the derived to the degreewise pullback of a complex.

## Main results

* `AlgebraicGeometry.Space.smallEtaleDerivedPullbackSheafHomMap_eq_homEquiv_counit`: the map
  `Lg^*R𝓗om(E, K) ⟶ R𝓗om(Lg^*E, Lg^*K)` ([Stacks, Tag 08JF]) is adjoint to the composite of
  `Lg^*R𝓗om(E, K) ⊗^L Lg^*E ≅ Lg^*(R𝓗om(E, K) ⊗^L E)` with the derived pullback of the evaluation.

## References

* [Stacks Project, Tag 08JF](https://stacks.math.columbia.edu/tag/08JF)
* [Stacks Project, Tag 0A1R](https://stacks.math.columbia.edu/tag/0A1R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

section BaseChange

variable {X' Y' : AlgebraicSpaces B S hS}

/-- **The pullback map of the derived internal Hom for a morphism of algebraic spaces**,
`Lg^*R𝓗om(E, K) ⟶ R𝓗om(Lg^*E, Lg^*K)`
(`AlgebraicGeometry.Space.smallEtaleDerivedPullbackSheafHomMap`, [Stacks, Tag 08JF]), is adjoint,
under the adjunction of `⊗^L` and `R𝓗om` on the source ([Stacks, Tag 08J8]), to `Lg^*R𝓗om(E, K) ⊗^L
Lg^*E ≅ Lg^*(R𝓗om(E, K) ⊗^L E) ⟶ Lg^*K`: the inverse of the isomorphism of `Lg^*` with tensor
products ([Stacks, Tag 07A4]) followed by `Lg^*` of the evaluation map. -/
theorem smallEtaleDerivedPullbackSheafHomMap_eq_homEquiv_counit (g : X' ⟶ X)
    (E K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    smallEtaleDerivedPullbackSheafHomMap g E K =
      ((smallEtaleDerivedTensorSheafHomAdjunction B S hS X'
          ((smallEtaleDerivedModulePullback B S hS g).obj E)).homEquiv
        ((smallEtaleDerivedModulePullback B S hS g).obj
          (((smallEtaleDerivedSheafHom B S hS X).obj (op E)).obj K))
        ((smallEtaleDerivedModulePullback B S hS g).obj K))
        ((smallEtaleDerivedPullbackTensorIso g).inv.app
            (((smallEtaleDerivedSheafHom B S hS X).obj (op E)).obj K, E) ≫
          (smallEtaleDerivedModulePullback B S hS g).map
            ((smallEtaleDerivedTensorSheafHomAdjunction B S hS X E).counit.app K)) := by
  apply (smallEtaleTensorHomEquiv B S hS X' _ _ _).injective
  rw [smallEtaleTensorHomEquiv_smallEtaleDerivedPullbackSheafHomMap]
  dsimp only [smallEtaleTensorHomEquiv]
  rw [Equiv.symm_apply_apply, Adjunction.homEquiv_counit]
  simp

/-- **The comparison from the derived to the degreewise pullback of a complex**,
`Lg^*𝒢^• ⟶ g^*𝒢^•`, with the degreewise pullback that of the morphism of small étale ringed
topoi: the canonical map of the left derived functor `Lg^*` at `𝒢^•`. -/
def smallEtaleDerivedPullbackQComparison (g : X' ⟶ X)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) :
    (smallEtaleDerivedModulePullback B S hS g).obj (DerivedCategory.Q.obj G) ⟶
      DerivedCategory.Q.obj
        (((DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
          (X := smallEtaleRingedTopos B S hS X') (Y := smallEtaleRingedTopos B S hS X)
          (smallEtaleRingedToposHom B S hS g).toModulesHom).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj G) :=
  (smallEtaleDerivedModulePullback B S hS g).map
      ((DerivedCategory.quotientCompQhIso _).inv.app G) ≫
    (smallEtaleDerivedModulePullbackComparison B S hS g).app
      ((HomotopyCategory.quotient _ _).obj G) ≫
    (DerivedCategory.quotientCompQhIso _).hom.app _

/-- **The comparison from the derived to the degreewise pullback of a complex**,
`Lg^*𝒢^• ⟶ g^*𝒢^•`: the canonical map of the left derived functor `Lg^*` at `𝒢^•`, followed by
the identification of the degreewise pullback of the morphism of small étale ringed topoi with
`AlgebraicGeometry.Space.modulePullback`. -/
def smallEtaleDerivedModulePullbackQComparison (g : X' ⟶ X)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) :
    (smallEtaleDerivedModulePullback B S hS g).obj (DerivedCategory.Q.obj G) ⟶
      DerivedCategory.Q.obj
        (((modulePullback B S hS g).mapHomologicalComplex (ComplexShape.up ℤ)).obj G) :=
  let F := DCAG.Sheaves.RingedToposModules.RingedToposHom.pullbackModules
    (X := smallEtaleRingedTopos B S hS X') (Y := smallEtaleRingedTopos B S hS X)
    (smallEtaleRingedToposHom B S hS g).toModulesHom
  let G' : type_of% F := modulePullback B S hS g
  haveI : G'.Additive := modulePullback_additive g
  smallEtaleDerivedPullbackQComparison g G ≫
    DerivedCategory.Q.map ((NatIso.mapHomologicalComplex (F := F) (G := G')
      (pullbackModulesIsoModulePullback B S hS g) (ComplexShape.up ℤ)).hom.app G)

end BaseChange

end AlgebraicGeometry.Space

end
