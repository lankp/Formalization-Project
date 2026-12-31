/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAffineMorphism/PullbackPushforwardTensorQCoh.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDevissage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.StructureSheafSpelling
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaQCohCoproducts
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaTriangles
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.FlatBaseChange

/-!
# The projection formula for the structure sheaf

Let `f : X ⟶ S` be a quasi-compact and quasi-separated morphism of schemes and `K` an object of
`D_QCoh(𝒪_S)`. Then `Rf_*𝒪_X ⊗^𝐋_{𝒪_S} K ⟶ Rf_*(𝒪_X ⊗^𝐋_{𝒪_X} Lf^*K)` is an isomorphism.

## Main results

* `isDQCoh_singleUnit`: the structure sheaf of a scheme placed in degree zero lies in
  `D_QCoh(𝒪_X)`.
* `isIso_projectionFormulaMap_singleUnit`: the projection formula at `𝒪_X[0]`
  ([Stacks, Tag 08EU]).

## References

* [Stacks Project, Tag 08I9](https://stacks.math.columbia.edu/tag/08I9)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 01XC](https://stacks.math.columbia.edu/tag/01XC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.DerivedTensor.RingedSite

universe u

namespace DCAG.AlgebraicGeometry.AffinePullbackPushforwardTensor

attribute [local instance 10000] HasDerivedCategory.standard

variable {X S : Scheme.{u}}

/-- The structure sheaf in degree zero lies in `D_QCoh`. -/
theorem isDQCoh_singleUnit (Z : Scheme.{u}) :
    DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Z.toRingedSpace)
      (singleUnit Z.toRingedSpace) := by
  have : (_root_.SheafOfModules.isQuasicoherent
      (structureSheafRing Z.toRingedSpace)).IsClosedUnderKernels :=
    AlgebraicGeometry.isClosedUnderKernels_isQuasicoherent Z
  have : (_root_.SheafOfModules.isQuasicoherent
      (structureSheafRing Z.toRingedSpace)).IsClosedUnderCokernels :=
    AlgebraicGeometry.isClosedUnderCokernels_isQuasicoherent Z
  have hunit : (_root_.SheafOfModules.unit
      (DCAG.SheafOfModules.Tensor.ringSheaf Z.toRingedSpace.sheaf)).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit Z
  have hQ : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Z.toRingedSpace)
      (DerivedCategory.Q.obj ((CochainComplex.singleFunctor
        (_root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) 0).obj
          (_root_.SheafOfModules.unit
            (DCAG.SheafOfModules.Tensor.ringSheaf Z.toRingedSpace.sheaf)))) :=
    DCAG.DerivedQCoh.isDQCoh_Q_obj (R := structureSheafRing Z.toRingedSpace)
      ((CochainComplex.singleFunctor
        (_root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) 0).obj
          (_root_.SheafOfModules.unit
            (DCAG.SheafOfModules.Tensor.ringSheaf Z.toRingedSpace.sheaf)))
      (DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isQuasicoherent_singleFunctor_obj_X
        (W := Z) 0 _ hunit)
  exact DCAG.DerivedQCoh.isDQCoh_of_iso (R := structureSheafRing Z.toRingedSpace)
    (((DerivedCategory.singleFunctorIsoCompQ
      (_root_.SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)) 0).app
        (_root_.SheafOfModules.unit
          (DCAG.SheafOfModules.Tensor.ringSheaf Z.toRingedSpace.sheaf))).symm) hQ

/-- For a quasi-compact and quasi-separated morphism of schemes `f : X ⟶ S` and every `K` in
`D_QCoh(𝒪_S)`, the morphism `Rf_*𝒪_X ⊗^𝐋_{𝒪_S} K ⟶ Rf_*(𝒪_X ⊗^𝐋_{𝒪_X} Lf^*K)` of the projection
formula is an isomorphism ([Stacks, Tag 08EU] at `𝒪_X[0]`). -/
theorem isIso_projectionFormulaMap_singleUnit (f : X ⟶ S) [QuasiCompact f] [QuasiSeparated f]
    (K : DerivedCategory (_root_.SheafOfModules.{u} (structureSheafRing S.toRingedSpace)))
    (hK : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing S.toRingedSpace) K) :
    IsIso (projectionFormulaMap f.toLRSHom.toShHom (singleUnit X.toRingedSpace) K) :=
  DCAG.Cohomology.ProjectionFormulaQCoh.isIso_projectionFormulaMap_of_isDQCoh f
    (singleUnit X.toRingedSpace) K (isDQCoh_singleUnit X) hK

end DCAG.AlgebraicGeometry.AffinePullbackPushforwardTensor
