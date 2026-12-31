/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/LocallyBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineTorAmplitude
public import Preliminaries.ModulesOnSites.Sheaf.TrivialRingSheafModules

/-!
# Cohomology sheaves and derived sections over an affine scheme

## Main results

* `AlgebraicGeometry.Space.isZero_homology_iff_representedAffineDerivedSections`: over an affine
  scheme, a cohomology sheaf of `E` in `D_QCoh` vanishes if and only if the cohomology of `RΓ(E)` in
  this degree does.

## References

* [Stacks Project, Tag 0GFK](https://stacks.math.columbia.edu/tag/0GFK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Affine

variable (U : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]

/-- Let `E` be a complex with quasi-coherent cohomology on the algebraic space of an affine scheme.
The `i`-th cohomology sheaf of `E` vanishes if and only if the `i`-th cohomology of `RΓ(E)` does. -/
theorem isZero_homology_iff_representedAffineDerivedSections
    (E : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U)))
    (hE : QcohDerived B S hS (schemeSpace U) E) (i : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj E) ↔
      IsZero ((DerivedCategory.homologyFunctor _ i).obj
        ((representedAffineDerivedSections B S hS U).obj E)) := by
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U E hE
  let c : (representedAffineDerivedAssociated B S hS U).obj
      ((representedAffineDerivedSections B S hS U).obj E) ≅ E :=
    asIso ((representedAffineDerivedAdjunction B S hS U).counit.app E)
  refine (Iso.isZero_iff ((DerivedCategory.homologyFunctor _ i).mapIso c.symm ≪≫
    ((representedAffineAssociated B S hS U).mapDerivedCategoryHomologyIso i).app _)).trans ?_
  exact isZero_representedAffineAssociated_obj_iff B S hS U _

end Affine

end AlgebraicGeometry.Space

end
