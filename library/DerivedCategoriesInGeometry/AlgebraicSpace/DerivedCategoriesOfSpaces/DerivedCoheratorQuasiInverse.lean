/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedCoheratorQuasiInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSheavesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorQuasiInverse
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# The adjunction of the derived coherator, for any choice of the derived functor

Let `C_X` be a coherator of an algebraic space `X`, a right adjoint of `ι : QCoh(𝒪_X) ⥤ Mod(𝒪_X)`.

## Main definitions

* `AlgebraicGeometry.Space.derivedCoheratorAdjunction`: the functor `D(ι)` is left adjoint to every
  total right derived functor of `C_X`.

## Main results

* `AlgebraicGeometry.Space.exists_rightDerivedCoherator`: the coherator `C_X` has a total right
  derived functor.

## References

* [Stacks Project, Tag 09TG](https://stacks.math.columbia.edu/tag/09TG)
* [Stacks Project, Tag 077V](https://stacks.math.columbia.edu/tag/077V)
* [Stacks Project, Tag 09T5](https://stacks.math.columbia.edu/tag/09T5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

section QuasiInverse

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    (CF : Modules.{u, u} B S hS F hF ⥤ QuasicoherentSheaves.{u, u} B S hS F hF)
    (adjF : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS F hF).O))).ι ⊣ CF) [CF.Additive]
    (RQ : DerivedCategory (Modules.{u, u} B S hS F hF) ⥤
      DerivedCategory (QuasicoherentSheaves.{u, u} B S hS F hF))
    (RQUnit : CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF) ⟶
      DerivedCategory.Q (C := Modules.{u, u} B S hS F hF) ⋙ RQ)
    [RQ.IsRightDerivedFunctor RQUnit
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ))]

open DCAG.Injectives.KInjectiveResolution in
/-- A coherator of an algebraic space has a total right derived functor. -/
theorem exists_rightDerivedCoherator :
    ∃ (RQ : DerivedCategory (Modules.{u, u} B S hS F hF) ⥤
        DerivedCategory (QuasicoherentSheaves.{u, u} B S hS F hF))
      (η : CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
          DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF) ⟶
        DerivedCategory.Q (C := Modules.{u, u} B S hS F hF) ⋙ RQ),
      RQ.IsRightDerivedFunctor η
        (HomologicalComplex.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ)) :=
  let := isGrothendieckAbelian_modules B S hS F hF
  have := hasRightDerivedFunctor_mapHomologicalComplex_comp_Q
    (A := QuasicoherentSheaves.{u, u} B S hS F hF) CF
  ⟨(CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF)).totalRightDerived
      (DerivedCategory.Q (C := Modules.{u, u} B S hS F hF))
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ)),
    (CF.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF)).totalRightDerivedUnit
      (DerivedCategory.Q (C := Modules.{u, u} B S hS F hF))
      (HomologicalComplex.quasiIso (Modules.{u, u} B S hS F hF) (ComplexShape.up ℤ)),
    inferInstance⟩

/-- The functor `D(ι)` of the inclusion of the quasi-coherent modules is left adjoint to every total
right derived functor of a coherator. -/
def derivedCoheratorAdjunction :
    DCAG.DerivedModel.derivedFunctorOfExact
        (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).ι
        (DerivedCategory.Q (C := Modules.{u, u} B S hS F hF))
        (DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF)) ⊣ RQ :=
  letI := isGrothendieckAbelian_modules B S hS F hF
  DCAG.DerivedModel.adjunctionOfExact
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS F hF).O))).ι
    (DerivedCategory.Q (C := Modules.{u, u} B S hS F hF))
    (DerivedCategory.Q (C := QuasicoherentSheaves.{u, u} B S hS F hF)) adjF RQ RQUnit

end QuasiInverse

end AlgebraicGeometry.Space

end
