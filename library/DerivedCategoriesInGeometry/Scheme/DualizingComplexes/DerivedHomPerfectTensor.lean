/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DerivedHomPerfectTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.KoszulSign
public import Preliminaries.DividedPowerAlgebra.TateResolution.DegreeZero
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.ScalarRestriction
public import Preliminaries.DividedPowerAlgebra.TateResolution.VariableDifferential.ExistsUnique
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TateResolvingBimodule
public import Preliminaries.DifferentialGradedAlgebra.Dualizing.DifferentialGradedResolutionForget
public import Preliminaries.DifferentialGradedAlgebra.Module.BaseChangeUnitBaseAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra

/-!
# Derived Hom out of a perfect algebra as a tensor product

Let `A` be a commutative `R`-algebra that is a perfect `R`-module. Then `RHom(A, -) : D(R) ⥤ D(A)`
is `K ↦ K ⊗ M` for a differential graded `(R, A)`-bimodule `M`, and `M` represents `RHom(A, R)` in
`D(A)`.

## Main definitions

* `Dualizing.derivedTensorBimoduleFunctor`: the functor `K ↦ K ⊗ M`.
* `Dualizing.DGAResolution.derivedHomTensorFactor`: the bimodule `M` given by a differential graded
  resolution of `A`.
* `Dualizing.DGAResolution.derivedHomIsoDerivedTensor`: the isomorphism of `RHom(A, -)` with
  `K ↦ K ⊗ M`.

## Main results

* `Dualizing.exists_derivedHom_iso_derivedTensor`: such an `M` exists for a perfect algebra.

## References

* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
-/

@[expose] public noncomputable section

open CategoryTheory DifferentialGraded DifferentialGradedModule

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace Dualizing

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]

/-- The functor `K ↦ K ⊗ M : D(R) ⥤ D(A)` for a differential graded `(R, A)`-bimodule `M`. -/
def derivedTensorBimoduleFunctor
    (M : Bimodule (baseAlgebra R) (DifferentialGradedAlgebra.degreeZero R A)) :
    DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} A) :=
  (degreeZeroDerivedEquivalence (R := R) (A := R)).inverse ⋙
    Bimodule.derivedTensorFunctor M ⋙ (degreeZeroDerivedEquivalence (R := R) (A := A)).functor

namespace DGAResolution

variable (S : DGAResolution R A)

/-- The differential graded `(R, A)`-bimodule `N ⊗ A`, where `N` is the graded dual of the
resolution `E` and the tensor product is over `E`. -/
def derivedHomTensorFactor :
    Bimodule (baseAlgebra R) (DifferentialGradedAlgebra.degreeZero R A) :=
  Bimodule.compTensorResolution (gradedDualBimodule S.E) (Bimodule.regular S.toTarget)

/-- The equivalence of `D(E, d)` with `D(A)` is the derived tensor product with `A`. -/
theorem derivedEquivalence_functor :
    S.derivedEquivalence.functor =
      Bimodule.derivedTensorFunctor (Bimodule.regular S.toTarget) ⋙
        (degreeZeroDerivedEquivalence (R := R) (A := A)).functor :=
  congrArg (fun F ↦ F ⋙ (degreeZeroDerivedEquivalence (R := R) (A := A)).functor)
    (Bimodule.derivedExtensionEquivalence_functor S.toTarget S.quasiIso)

/-- Let `E` be compact in `D(R)` and let its graded dual be `RHom(E, R)`. Then `RHom(A, -)` is
`K ↦ K ⊗ M` for `M = N ⊗ A`. -/
def derivedHomIsoDerivedTensor
    (hcompact : IsCompactBimodule (resolvingBimodule S.E))
    (hdual : ComputesDerivedHom (resolvingBimodule S.E)) :
    Dualizing.derivedHom.{u, u, u} (algebraMap R A) ≅
      derivedTensorBimoduleFunctor S.derivedHomTensorFactor := by
  have adjG : derivedForget S.E ⊣
      (degreeZeroDerivedEquivalence (R := R) (A := R)).inverse ⋙
        (derivedHomData S.E (baseAlgebra R) (resolvingBimodule S.E).rightModule
          (resolvingBimodule S.E).leftAction).functor :=
    Adjunction.ofNatIsoLeft
      ((Bimodule.derivedTensorFunctorAdjunction (resolvingBimodule S.E)).comp
        (degreeZeroDerivedEquivalence (R := R) (A := R)).toAdjunction)
      (derivedTensorResolvingBimoduleForgetIso S.E)
  refine S.derivedHomCompDerivedEquivalenceIso _ adjG ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (degreeZeroDerivedEquivalence (R := R) (A := R)).inverse ?_
  refine Functor.isoWhiskerLeft
      ((derivedHomData S.E (baseAlgebra R) (resolvingBimodule S.E).rightModule
        (resolvingBimodule S.E).leftAction).functor)
      (eqToIso S.derivedEquivalence_functor) ≪≫ ?_
  refine Functor.isoWhiskerRight
      (derivedHomIsoGradedDualTensor S.E hcompact hdual) _ ≪≫ ?_
  refine (Functor.associator _ _ _).symm ≪≫ ?_
  exact Functor.isoWhiskerRight
    (Bimodule.derivedTensorFunctorCompIsoDegreeZeroBase S.E
      (DifferentialGradedAlgebra.degreeZero R A) (gradedDualBimodule S.E)
      (Bimodule.regular S.toTarget))
    (degreeZeroDerivedEquivalence (R := R) (A := A)).functor

end DGAResolution

/-- The regular module of `R` as a differential graded algebra corresponds to `R` in degree zero in
`D(R)`. -/
def baseRegularSingleIso (R : Type u) [CommRing R] :
    (degreeZeroDerivedEquivalence (R := R) (A := R)).functor.obj
        ((toHomotopyCategory (baseAlgebra R) ⋙ (quasiIsomorphisms (baseAlgebra R)).Q).obj
          (regularModule (baseAlgebra R))) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) :=
  degreeZeroDerivedComponentIso.app (regularModule (baseAlgebra R)) ≪≫
    DerivedCategory.Q.mapIso (degreeZeroComponentForgetIso (regularModule (baseAlgebra R))) ≪≫
    DerivedCategory.Q.mapIso (degreeZeroRegularSingleIso R R)

/-- The module `R` in degree zero corresponds to the regular module of `R` as a differential graded
algebra. -/
def baseRegularPreimageIso (R : Type u) [CommRing R] :
    (degreeZeroDerivedEquivalence (R := R) (A := R)).inverse.obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      (toHomotopyCategory (baseAlgebra R) ⋙ (quasiIsomorphisms (baseAlgebra R)).Q).obj
        (regularModule (baseAlgebra R)) :=
  (degreeZeroDerivedEquivalence (R := R) (A := R)).inverse.mapIso
      (baseRegularSingleIso R).symm ≪≫
    ((degreeZeroDerivedEquivalence (R := R) (A := R)).unitIso.app _).symm

namespace DGAResolution

variable (S : DGAResolution R A)

/-- The bimodule `N ⊗ A` represents `RHom(A, R)` in `D(A)`. -/
def derivedHomTensorFactorIso
    (hcompact : IsCompactBimodule (resolvingBimodule S.E))
    (hdual : ComputesDerivedHom (resolvingBimodule S.E)) :
    (Dualizing.derivedHom.{u, u, u} (algebraMap R A)).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      (degreeZeroDerivedEquivalence (R := R) (A := A)).functor.obj
        ((toHomotopyCategory (DifferentialGradedAlgebra.degreeZero R A) ⋙
          (quasiIsomorphisms (DifferentialGradedAlgebra.degreeZero R A)).Q).obj
            S.derivedHomTensorFactor.rightModule) :=
  (S.derivedHomIsoDerivedTensor hcompact hdual).app _ ≪≫
    (degreeZeroDerivedEquivalence (R := R) (A := A)).functor.mapIso
      ((Bimodule.derivedTensorFunctor S.derivedHomTensorFactor).mapIso
          (baseRegularPreimageIso R) ≪≫
        Bimodule.derivedTensorRegularIso S.derivedHomTensorFactor)

end DGAResolution

/-- Let `A` be a commutative `R`-algebra that is a perfect `R`-module. Then there is a differential
graded `(R, A)`-bimodule `M` such that `RHom(A, -)` is `K ↦ K ⊗ M` and `M` represents `RHom(A, R)`
in `D(A)`. -/
@[stacks 0BZE]
theorem exists_derivedHom_iso_derivedTensor
    (hperf : DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := R) A) :
    ∃ M : Bimodule (baseAlgebra R) (DifferentialGradedAlgebra.degreeZero R A),
      Nonempty (Dualizing.derivedHom.{u, u, u} (algebraMap R A) ≅
        derivedTensorBimoduleFunctor M) ∧
      Nonempty ((Dualizing.derivedHom.{u, u, u} (algebraMap R A)).obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
        (degreeZeroDerivedEquivalence (R := R) (A := A)).functor.obj
          ((toHomotopyCategory (DifferentialGradedAlgebra.degreeZero R A) ⋙
            (quasiIsomorphisms (DifferentialGradedAlgebra.degreeZero R A)).Q).obj
              M.rightModule)) := by
  obtain ⟨σ, φ, -, ⟨T⟩⟩ := DividedPowers.TateResolution.exists_tateResolution R A
  let S := DividedPowers.TateResolution.Resolution.toDGAResolution T
  have hcompact := S.isCompactBimodule_resolvingBimodule hperf
  have hdual : ComputesDerivedHom (resolvingBimodule S.E) :=
    DividedPowers.TateResolution.Resolution.computesDerivedHom_resolvingBimodule T
  exact ⟨S.derivedHomTensorFactor, ⟨S.derivedHomIsoDerivedTensor hcompact hdual⟩,
    ⟨S.derivedHomTensorFactorIso hcompact hdual⟩⟩

end Dualizing

end
