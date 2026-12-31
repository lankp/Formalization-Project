/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DifferentialGradedResolutionCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DifferentialGradedResolution
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroDerivedStructure

/-!
# Compactness of a differential graded resolution

Let `E` be a differential graded resolution of a commutative `R`-algebra `A`. Then `E` is isomorphic
to `A` in `D(R)`. If `A` is a perfect `R`-module, then `E` is compact in `D(R)`.

## Main definitions

* `DifferentialGradedModule.degreeZeroRegularSingleIso`: the complex underlying `A` in degree zero
  is `A` in degree zero.
* `Dualizing.DGAResolution.resolvingSingleIso`: the isomorphism of `E` with `A` in `D(R)`.

## Main results

* `Dualizing.DGAResolution.isCompactBimodule_resolvingBimodule`: `E` is compact in `D(R)` if `A` is
  perfect.

## References

* [Stacks Project, Tag 0BZB](https://stacks.math.columbia.edu/tag/0BZB)
* [Stacks Project, Tag 0BZD](https://stacks.math.columbia.edu/tag/0BZD)
* [Stacks Project, Tag 07LT](https://stacks.math.columbia.edu/tag/07LT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DifferentialGraded DifferentialGradedAlgebra DifferentialGradedModule

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DifferentialGradedModule

section Forget

variable {R : Type u} [CommRing R]

/-- The two `R`-module structures on a homogeneous component of a differential graded module over
`R` in degree zero agree. -/
def degreeZeroComponentForgetLinearEquiv (M : DifferentialGradedModule (degreeZero R R))
    (n : ℤ) :
    ((degreeZeroComponentFunctor R R).obj M).X n ≃ₗ[R]
      ((forgetToCochainComplex (degreeZero R R)).obj M).X n where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := Subtype.ext (by
    have key : ∀ (B : DifferentialGradedAlgebra.{u, u} R) (N : DifferentialGradedModule B)
        (s : R) (y : N.M), MulOpposite.op (algebraMap R B.A s) • y = s • y := by
      intro B N s y
      rw [show MulOpposite.op (algebraMap R B.A s) = algebraMap R B.Aᵐᵒᵖ s from rfl,
        IsScalarTower.algebraMap_smul B.Aᵐᵒᵖ s y]
    exact key (degreeZero R R) M r x.1)

/-- The complex of homogeneous components of a differential graded module over `R` in degree zero is
its underlying complex. -/
def degreeZeroComponentForgetIso (M : DifferentialGradedModule (degreeZero R R)) :
    (degreeZeroComponentFunctor R R).obj M ≅ (forgetToCochainComplex (degreeZero R R)).obj M :=
  HomologicalComplex.Hom.isoOfComponents
    (fun n ↦ (degreeZeroComponentForgetLinearEquiv M n).toModuleIso)
    (by
      intro i j hij
      obtain rfl : j = i + 1 := hij.symm
      simp only [degreeZeroComponentFunctor, degreeZeroComplex, forgetToCochainComplex,
        toCochainComplex, CochainComplex.of_d]
      rfl)

end Forget

section Single

variable (R : Type u) [CommRing R] (A : Type u) [CommRing A] [Algebra R A]

/-- The component of degree `n` of `A` in degree zero as a differential graded algebra is the term
of degree `n` of the complex `A` in degree zero. -/
def degreeZeroGradingSingleIso (n : ℤ) :
    ((forgetToCochainComplex (degreeZero R A)).obj (regularModule (degreeZero R A))).X n ≅
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R A)).X n := by
  by_cases hn : n = 0
  · subst hn
    exact ((LinearEquiv.ofEq _ _ (degreeZeroGrading_zero R A)).trans
      Submodule.topEquiv).toModuleIso ≪≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of R A)).symm
  · have hs : Subsingleton (degreeZeroGrading R A n) := by
      rw [degreeZeroGrading_eq_bot R A hn]
      infer_instance
    exact (ModuleCat.isZero_of_subsingleton (ModuleCat.of R (degreeZeroGrading R A n))).iso
      (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 (ModuleCat.of R A) n hn)

/-- The complex of `R`-modules underlying `A` in degree zero is `A` in degree zero. -/
def degreeZeroRegularSingleIso :
    (forgetToCochainComplex (degreeZero R A)).obj (regularModule (degreeZero R A)) ≅
      (CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R A) :=
  HomologicalComplex.Hom.isoOfComponents (degreeZeroGradingSingleIso R A) (by
    intro i j hij
    obtain rfl : j = i + 1 := hij.symm
    have hd : ((forgetToCochainComplex (degreeZero R A)).obj
        (regularModule (degreeZero R A))).d i (i + 1) = 0 := by
      change (regularModule (degreeZero R A)).toCochainComplex.d i (i + 1) = 0
      rw [toCochainComplex_d]
      exact ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)
    rw [hd]
    simp)

end Single

end DifferentialGradedModule

namespace Dualizing.DGAResolution

variable {R : Type u} [CommRing R] {A : Type u} [CommRing A] [Algebra R A]
variable (S : Dualizing.DGAResolution R A)

/-- The regular `E`-module is isomorphic to `A` in `D(E, d)`. -/
def regularRestrictIso :
    (toHomotopyCategory S.E ⋙ (quasiIsomorphisms S.E).Q).obj (regularModule S.E) ≅
      (toHomotopyCategory S.E ⋙ (quasiIsomorphisms S.E).Q).obj
        (restrictScalars S.toTarget (regularModule (degreeZero R A))) :=
  (Bimodule.derivedExtensionEquivalence S.toTarget S.quasiIso).unitIso.app _ ≪≫
    (derivedRestriction S.toTarget).mapIso
      (Bimodule.derivedTensorRegularIso (Bimodule.regular S.toTarget)) ≪≫
    (derivedRestrictionCompIso S.toTarget).app (regularModule (degreeZero R A))

/-- The complex underlying `E` is isomorphic to `A` in `D(R)`. -/
def resolvingSingleIso :
    (degreeZeroDerivedEquivalence (R := R) (A := R)).functor.obj
        ((toHomotopyCategory (Dualizing.baseAlgebra R) ⋙
          (quasiIsomorphisms (Dualizing.baseAlgebra R)).Q).obj
            (Dualizing.resolvingBimodule S.E).rightModule) ≅
      (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R A) :=
  degreeZeroDerivedComponentIso.app (Dualizing.resolvingBimodule S.E).rightModule ≪≫
    DerivedCategory.Q.mapIso
      (degreeZeroComponentForgetIso (Dualizing.resolvingBimodule S.E).rightModule) ≪≫
    ((derivedForgetCompIso S.E).app (regularModule S.E)).symm ≪≫
    (derivedForget S.E).mapIso S.regularRestrictIso ≪≫
    (derivedForgetCompIso S.E).app (restrictScalars S.toTarget (regularModule (degreeZero R A))) ≪≫
    DerivedCategory.Q.mapIso (degreeZeroRegularSingleIso R A)

/-- If `A` is a perfect `R`-module, then `E` is compact in `D(R)`. -/
theorem isCompactBimodule_resolvingBimodule
    (hperf : DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := R) A) :
    Dualizing.IsCompactBimodule (Dualizing.resolvingBimodule S.E) := by
  rw [Dualizing.IsCompactBimodule,
    CategoryTheory.isCompactObject_iff_isCompactObject_obj
      (degreeZeroDerivedEquivalence (R := R) (A := R)).functor]
  exact CategoryTheory.isCompactObject_of_iso S.resolvingSingleIso
    ((DCAG.Perfect.isPerfect_iff_isCompactObject _).1 hperf)

end Dualizing.DGAResolution

end
