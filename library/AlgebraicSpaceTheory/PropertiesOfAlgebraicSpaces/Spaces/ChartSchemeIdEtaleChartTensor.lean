/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSchemeIdEtaleChartTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModuleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleTensor
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.TensorConstructionsAgree
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleAssociatedModuleMonoidal
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The identity-chart restriction of a tensor product of quasi-coherent modules

Let `U` be an object of the big fppf site over `S`, with underlying scheme `T`, and let `𝓟` and `𝓠`
be quasi-coherent modules on the algebraic space `h_U`. Then `(𝓟 ⊗_𝒪 𝓠)|_T ≅ 𝓟|_T ⊗_{𝒪_T} 𝓠|_T`.

## Main definitions

* `AlgebraicGeometry.Space.representedSmallEtaleModuleInverseTensorIso`: the equivalence from
  modules on the small étale site of `h_U` to modules on that of `T` carries the tensor product
  sheaf to the tensor product sheaf.
* `AlgebraicGeometry.Space.restrictToChartSchemeIdEtaleChartTensorIso`: the identity-chart
  restriction of a tensor product of quasi-coherent modules is the tensor product of the
  restrictions.
-/

@[expose] public noncomputable section

attribute [local instance_reducible] TopCat.Sheaf CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] modulesMonoidalCategory

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The equivalence from modules on the small étale site of the algebraic space `h_U` to modules on
that of the scheme carries tensor products to tensor products. -/
def representedSmallEtaleModuleInverseTensorIso
    (P Q : SheafOfModules.{u} (representedStructureRingSheaf B S hS U)) :
    (representedSmallEtaleModuleEquivalence B S hS U).inverse.obj
        (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          (structureSheaf B S hS (yoneda.obj U)
            (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj P).obj Q) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (representedSchemeCommRingStructureSheaf B S hS U)).obj
          ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)).obj
            ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q) :=
  (representedSmallEtaleModuleEquivalence B S hS U).inverse.mapIso
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
          (structureSheaf B S hS (yoneda.obj U)
            (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).mapIso (X := P)
          (Y := (representedSmallEtaleModuleEquivalence B S hS U).functor.obj
            ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P))
          ((representedSmallEtaleModuleEquivalence B S hS U).counitIso.app P).symm).app Q ≪≫
        ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
            (structureSheaf B S hS (yoneda.obj U)
              (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj
            ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
              ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P))).mapIso
          (X := Q)
          (Y := (representedSmallEtaleModuleEquivalence B S hS U).functor.obj
            ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q))
          ((representedSmallEtaleModuleEquivalence B S hS U).counitIso.app Q).symm ≪≫
        (representedSmallEtaleModuleTensorIso B S hS U
          ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)
          ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q)).symm) ≪≫
    ((representedSmallEtaleModuleEquivalence B S hS U).unitIso.app
      (((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (representedSchemeCommRingStructureSheaf B S hS U)).obj
          ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj P)).obj
            ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj Q))).symm

/-- For quasi-coherent modules `𝓟` and `𝓠` on the algebraic space `h_U` of a scheme `T`,
`(𝓟 ⊗_𝒪 𝓠)|_T ≅ 𝓟|_T ⊗_{𝒪_T} 𝓠|_T`. -/
def restrictToChartSchemeIdEtaleChartTensorIso
    (P Q : Modules.{u, u} B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))
    (hP : P.IsQuasicoherentOnSite) (hQ : Q.IsQuasicoherentOnSite) :
    restrictToChartScheme B S hS (yoneda.obj U)
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) (P ⊗ Q)
        (idEtaleChart B S hS U) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ((BigFppfOver.toScheme B S hS).obj U).zariskiRingedSite.toRingedTopos.O).obj
          (restrictToChartScheme B S hS (yoneda.obj U)
            (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) P (idEtaleChart B S hS U))).obj
          (restrictToChartScheme B S hS (yoneda.obj U)
            (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) Q (idEtaleChart B S hS U)) := by
  set E := representedSmallEtaleModuleEquivalence B S hS U with hE
  have hP' : (E.inverse.obj P).IsQuasicoherentOnSite :=
    (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS U (E.inverse.obj P)).1
      (SheafOfModules.IsQuasicoherentOnSite.of_iso (E.counitIso.app P).symm hP)
  have hQ' : (E.inverse.obj Q).IsQuasicoherentOnSite :=
    (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS U (E.inverse.obj Q)).1
      (SheafOfModules.IsQuasicoherentOnSite.of_iso (E.counitIso.app Q).symm hQ)
  have hten : (P ⊗ Q : Modules.{u, u} B S hS (yoneda.obj U)
        (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)) ≅
      ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        (structureSheaf B S hS (yoneda.obj U)
          (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U))).obj P).obj Q :=
    modulesTensorObjIso B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U) P Q
  let tensorRestrictionIso :=
    (Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ((BigFppfOver.toScheme B S hS).obj U).zariskiRingedSite.toRingedTopos.O)).mapIso
      (Iso.prod (restrictToChartSchemeIdEtaleChartIso B S hS U P).symm
        (restrictToChartSchemeIdEtaleChartIso B S hS U Q).symm)
  refine restrictToChartSchemeIdEtaleChartIso B S hS U (P ⊗ Q) ≪≫
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).mapIso
      (E.inverse.mapIso hten ≪≫ representedSmallEtaleModuleInverseTensorIso B S hS U P Q) ≪≫
    _root_.AlgebraicGeometry.SmallEtale.restrictModuleTensorIso (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property
        (E.inverse.obj P) (E.inverse.obj Q) hP' hQ' ≪≫
    tensorRestrictionIso

end AlgebraicGeometry.Space
