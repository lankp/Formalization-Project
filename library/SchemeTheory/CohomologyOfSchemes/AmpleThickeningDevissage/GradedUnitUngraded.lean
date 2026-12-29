/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleThickeningDevissage/GradedUnitUngraded.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPull
public import Preliminaries.ModulesOnSites.Sheaf.SheafificationTensor
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetColimits
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraMonoidalAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackMonoidalSheaf
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionMonoidal
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.LeftGradedModule
public import Mathlib.CategoryTheory.GradedObject
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleAbelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Monad.Comonadicity
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedForgetRightAdjoint
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Center.Linear
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Preliminaries.DifferentialGradedAlgebra.DGCategory
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparisonBraided
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraPushPullUnital
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.DeRham.LineBundle.TotalSpace

/-!
# The ungraded realization of `A ⟶ v_* v^* A`

Let `v : V ⟶ X` be a morphism of schemes and `A` a sheaf of graded `𝒪_X`-algebras whose
homogeneous multiplication commutes in every pair of degrees. The canonical homomorphism of
sheaves of graded algebras `A ⟶ v_* v^* A` is the unit of
`DCAG.PushforwardGradedAlgebra.pullbackPushforwardGradedAlgebraAdjunction`
(`DCAG.PushforwardGradedAlgebra.gradedUnit`), and it is the surjection
`⨁_m A_m ⟶ ⨁_m v_* v^* A_m` of the graded arguments of [Stacks, Tag 09MS].

This file assembles its **ungraded** realization: a morphism of sheaves of commutative
`𝒪_X`-algebras between the ungraded realizations of the two sheaves of graded algebras. Two
things were needed and both are now available.

* `DCAG.RelativeSpec.ungradedAlgebraSheafMap` takes a
  `SheafOfModules.GradedAlgebra.UnitalHom`, and the graded unit is a
  `SheafOfModules.GradedAlgebra.Hom`, which does not carry the unit law. The upgrade is
  `DCAG.PushforwardGradedAlgebra.gradedUnitUnitalHom`.
* It also takes the commutativity of homogeneous multiplication *of the target*, since the
  ungraded realization is a sheaf of commutative rings. That is
  `DCAG.PushforwardGradedAlgebra.pushforwardPullback_mul_comm`.

At `A = Sym(L)` for an invertible `L` the source is the algebra sheaf of the line bundle,
`DCAG.LineBundle.Situation.algebraSheaf`, whose relative spectrum is the total space, and the
pieces of `A` are the tensor powers `L^{⊗ m}`; so the morphism below is the ungraded form of
`⨁_m L^{⊗ m} ⟶ ⨁_m v_* v^* L^{⊗ m}`.

## Main definitions

* `DCAG.AmpleThickeningDevissage.pushforwardPullbackGradedAlgebra`: `v_* v^* A` as a sheaf of
  graded `𝒪_X`-algebras, for a morphism of schemes.

## Scope

**No `stacks` attribute is attached.** What is here is the push–pull graded algebra `v_* v^* A`,
the commutativity of its multiplication, and the graded unit `A ⟶ v_* v^* A`. The twisted Čech
argument of `StacksFrontier/AlgebraicGeometry/TwistedThickeningLift/` uses the degreewise unit,
through the sections over affine opens (`GradedUnitClosedSurjective.lean`) and through its
multiplicativity on homogeneous sections.

## References

* [Stacks Project, Tag 09MS](https://stacks.math.columbia.edu/tag/09MS)
* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
* [Stacks Project, Tag 0B8S](https://stacks.math.columbia.edu/tag/0B8S)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.RingedSpace

universe u

namespace DCAG.AmpleThickeningDevissage

/-! ### `v_* v^* A` for a morphism of schemes -/

variable {V X : Scheme.{u}} (v : V ⟶ X)
  (A : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf)

/-- **`v_* v^* A` as a sheaf of graded `𝒪_X`-algebras**, for a morphism of schemes: the
pushforward along `v` of the pullback along `v`, both taken at the underlying morphism of ringed
spaces, which is the target of `DCAG.PushforwardGradedAlgebra.gradedUnit`. -/
def pushforwardPullbackGradedAlgebra : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf :=
  DCAG.PushforwardGradedAlgebra.pushforwardGradedAlgebra v.toLRSHom.toShHom
    (DCAG.PullbackGradedAlgebra.pullbackGradedAlgebra v.toLRSHom.toShHom A
      (structureSheafRing _).property)

end DCAG.AmpleThickeningDevissage

end
