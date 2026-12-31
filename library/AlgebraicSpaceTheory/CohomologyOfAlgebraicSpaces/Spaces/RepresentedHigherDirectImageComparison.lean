/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedHigherDirectImageComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RepresentedModules
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactYoneda
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedBaseChangeSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedZariskiDirectImageAcyclicity
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor

/-!
# Quasi-coherent modules on the algebraic space of a scheme

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor from modules on a scheme to modules on its algebraic space is left adjoint to the
direct image to the Zariski site. -/
def representedAssociatedModuleZariskiAdjunction (U : BigFppfOver B S hS) :
    representedAssociatedModule B S hS U (isAlgebraicSpace_yoneda B S hS U) ⊣
      representedZariskiDirectImageSchemeModules B S hS U :=
  (_root_.AlgebraicGeometry.SmallEtale.associatedModuleAdjunction (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property).comp
    (representedModuleEquivalence.{u, u} B S hS U).toAdjunction

/-- Every quasi-coherent module on the algebraic space of a scheme comes from a quasi-coherent
module on the scheme. -/
theorem exists_isQuasicoherent_iso_representedAssociatedModule_of_isQuasicoherentOnSite
    (U : BigFppfOver B S hS)
    (M : Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))
    (hM : M.IsQuasicoherentOnSite) :
    ∃ G : ((BigFppfOver.toScheme B S hS).obj U).Modules, G.IsQuasicoherent ∧
      Nonempty ((representedAssociatedModule B S hS U (isAlgebraicSpace_yoneda B S hS U)).obj G ≅
        M) := by
  let Q := representedQuasicoherentSchemeEquivalence B S hS U
  let X : (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (representedStructureRingSheaf B S hS U)).FullSubcategory := ⟨M, hM⟩
  exact ⟨(Q.inverse.obj X).obj, (Q.inverse.obj X).property,
    ⟨(ObjectProperty.ι _).mapIso (Q.counitIso.app X)⟩⟩

end AlgebraicGeometry.Space
