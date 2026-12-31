/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/RestrictionToAnOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TensorProductCompatibility
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Defs
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.DerivedRestrictModules
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOnSites.DerivedTensor.OnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModuleFunctors

/-!
# Restriction to an open subspace and tensor products

Let `X` be a ringed space, `U` an open subspace, and `K` and `L` complexes of `O_X`-modules. The
restriction to `U` commutes with the total tensor product of complexes, and with the derived tensor
product if `K` and `L` are K-flat.

## Main definitions

* `DCAG.Cohomology.RestrictionTensor.restrictComplexTensorIso`: the isomorphism
  `Tot(K ⊗ L)|_U ≅ Tot(K|_U ⊗ L|_U)`.
* `DCAG.Cohomology.RestrictionTensor.derivedTensorRestrictIsoOfKFlat`: the isomorphism with the
  derived tensor product.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open AlgebraicGeometry.RingedSpace.KFlatDerivedPullback
open DCAG.Cohomology.DerivedPullbackTensor
open DCAG.Cohomology.HigherDirectImage
open RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.RestrictionTensor

universe u

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-! ### The restriction as a pullback -/

/-- The pullback along the inclusion of an open subspace preserves zero morphisms. -/
instance pullbackOpenImmersion_preservesZeroMorphisms :
    (DCAG.KFlat.modulePullback (openSubspaceInclusion X U)).PreservesZeroMorphisms :=
  @Functor.preservesZeroMorphisms_of_additive _ _ _ _ _ _ _
    (modulePullback_additive (openSubspaceInclusion X U))

/-- The restriction of complexes to an open subspace `U` is the degreewise pullback along the
inclusion of `U`. -/
def restrictMapComplexIso :
    (AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u} X U).mapHomologicalComplex
        (ComplexShape.up ℤ) ≅
      (DCAG.KFlat.modulePullback
        (openSubspaceInclusion X U)).mapHomologicalComplex (ComplexShape.up ℤ) :=
  let F : StrictlyPerfect.OXMod.{u, u} X ⥤ StrictlyPerfect.OXMod.{u, u}
    (X.restrict U.isOpenEmbedding) :=
    DCAG.KFlat.modulePullback (openSubspaceInclusion X U)
  have : F.Additive := modulePullback_additive (openSubspaceInclusion X U)
  let e : AlgebraicGeometry.RingedSpace.restrictModules.{u, u, u} X U ≅ F :=
    restrictModulesIsoPullback X U
  NatIso.mapHomologicalComplex e (ComplexShape.up ℤ)

/-! ### The total tensor complex -/

/-- For complexes `K` and `L` of `O_X`-modules, the isomorphism
`Tot(K ⊗ L)|_U ≅ Tot(K|_U ⊗ L|_U)`. -/
def restrictComplexTensorIso
    (K L : CochainComplex (RingedSpace.KFlatDerivedPullback.Modules X) ℤ) :
    AlgebraicGeometry.RingedSpace.restrictComplex
        (((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj K).obj L) U ≅
      ((DCAG.SheafOfModules.Tensor.tensorComplex
            (X.restrict U.isOpenEmbedding).sheaf).obj
          (AlgebraicGeometry.RingedSpace.restrictComplex K U)).obj
        (AlgebraicGeometry.RingedSpace.restrictComplex L U) :=
  (restrictMapComplexIso X U).app _ ≪≫
    pullbackTensorComplexIsoOfIsIso (openSubspaceInclusion X U) K L ≪≫
    ((DCAG.SheafOfModules.Tensor.tensorComplex
          (X.restrict U.isOpenEmbedding).sheaf).mapIso
        ((restrictMapComplexIso X U).app K).symm).app _ ≪≫
    ((DCAG.SheafOfModules.Tensor.tensorComplex
          (X.restrict U.isOpenEmbedding).sheaf).obj
        (AlgebraicGeometry.RingedSpace.restrictComplex K U)).mapIso
      ((restrictMapComplexIso X U).app L).symm

/-! ### The derived tensor product -/

section Derived

attribute [local instance] HasDerivedCategory.standard

/-- For K-flat complexes `K` and `L` of `O_X`-modules, the isomorphism
`Tot(K ⊗ L)|_U ≅ K|_U ⊗^L L|_U` in the derived category of `U`. -/
def derivedTensorRestrictIsoOfKFlat
    (T : DCAG.DerivedTensor.RingedSite.DerivedTensorProduct
      (X.restrict U.isOpenEmbedding).sheaf)
    (K L : CochainComplex (RingedSpace.KFlatDerivedPullback.Modules X) ℤ)
    (hK : KFlat X K) (hL : KFlat X L) :
    DerivedCategory.Q.obj
        (AlgebraicGeometry.RingedSpace.restrictComplex
          (((DCAG.SheafOfModules.Tensor.tensorComplex X.sheaf).obj K).obj L) U) ≅
      (T.tensor.obj (DerivedCategory.Q.obj
            (AlgebraicGeometry.RingedSpace.restrictComplex K U))).obj
        (DerivedCategory.Q.obj (AlgebraicGeometry.RingedSpace.restrictComplex L U)) :=
  DerivedCategory.Q.mapIso (restrictComplexTensorIso X U K L) ≪≫
    (T.comparison _ _
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_restrictComplex U K hK)
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.kFlat_restrictComplex U L hL)).symm

end Derived

end DCAG.Cohomology.RestrictionTensor

end
