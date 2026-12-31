/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalCohomology/LocalDualityExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.Categories.Subobject.Quotient
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteFreeTensor
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.DerivedCategories.QuasiIsoOfAcyclicKernel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulPowerDefs
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein
public import Preliminaries.MoreOnAlgebra.ExtendMap
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.KFlat.ChosenResolution
public import Preliminaries.MoreOnAlgebra.LocalCohomology.DepthVanishing.Supported
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.DirectSum
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Indecomposable
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleAdjunction

/-!
# The ring corepresents cohomology in degree zero

Let `A` be a commutative ring. The morphisms from `A` to an object `X` of `D(A)` are `H⁰(X)`,
naturally in `X`.

## Main definitions

* `Dualizing.LocalDuality.unitEvalLinearEquiv`: the morphisms from `A` to a module `N` are `N`.
* `Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv`: the isomorphism above.

## Main results

* `Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv_naturality`: it is natural.

## References

* [Stacks Project, Tag 0AAK](https://stacks.math.columbia.edu/tag/0AAK)
* [Stacks Project, Tag 0A64](https://stacks.math.columbia.edu/tag/0A64)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing.LocalDuality

variable (A : Type u) [CommRing A]

/-- The morphisms from `A` to a module `N` are the elements of `N`. -/
def unitEvalLinearEquiv (N : ModuleCat.{u} A) : (ModuleCat.of A A ⟶ N) ≃ₗ[A] (N : Type u) :=
  (ModuleCat.homLinearEquiv (S := A)).trans (LinearMap.ringLmapEquivSelf A A (N : Type u))

/-- The element of `N` given by a morphism is its value at `1`. -/
@[simp] theorem unitEvalLinearEquiv_apply (N : ModuleCat.{u} A) (φ : ModuleCat.of A A ⟶ N) :
    unitEvalLinearEquiv A N φ = φ.hom 1 := rfl

/-- The morphisms from `A` to an object `X` of `D(A)` are the elements of `H⁰(X)`. -/
def homologyZeroFromSingleLinearEquiv (X : DerivedCategory (ModuleCat.{u} A)) :
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ X) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj X : Type u) :=
  (DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A A) X 0 A).trans
    (unitEvalLinearEquiv A _)

/-- The isomorphism `homologyZeroFromSingleLinearEquiv` is natural in the object. -/
theorem homologyZeroFromSingleLinearEquiv_naturality
    {X X' : DerivedCategory (ModuleCat.{u} A)} (h : X ⟶ X')
    (φ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ X) :
    homologyZeroFromSingleLinearEquiv A X' (φ ≫ h) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map h).hom
        (homologyZeroFromSingleLinearEquiv A X φ) := by
  dsimp only [homologyZeroFromSingleLinearEquiv, LinearEquiv.trans_apply]
  exact congrArg (unitEvalLinearEquiv A _) (DerivedCategory.homologyFromSingleLinearEquiv_comp ..)

end Dualizing.LocalDuality
