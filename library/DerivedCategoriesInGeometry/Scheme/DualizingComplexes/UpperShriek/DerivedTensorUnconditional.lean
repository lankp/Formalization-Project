/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/DerivedTensorUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.CompleteIntersection
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.DerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.OpenImmersion
public import Preliminaries.CommutativeAlgebra.Module.Projective.Lifting
public import Preliminaries.MoreOnAlgebra.CompleteIntersection
public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjectiveResolutionModel
public import Preliminaries.MoreOnAlgebra.ZariskiPair

/-!
# The formula for the algebraic upper shriek in the universe of the rings

Let `f : R → A` be a ring homomorphism and `p` a polynomial presentation of `f` over whose
polynomial algebra `A` is perfect.  Then `f^!(K) = K ⊗_R^L f^!(R)` for complexes of modules in the
universe of the rings ([Stacks, Tag 0BZU]).

## Main results

* `Dualizing.PolynomialPresentation.nonempty_upperShriekFunctor_iso_derivedTensorProduct`: the
  formula.

## References

* [Stacks Project, Tag 0BZU](https://stacks.math.columbia.edu/tag/0BZU)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.DerivedTensor

attribute [local instance 10000] HasDerivedCategory.standard

universe u v

namespace Dualizing.PolynomialPresentation

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

/-- **The formula `f^!(K) = K ⊗_R^L f^!(R)`**, naturally in `K` in `D(R)`, for the upper shriek
functor of a polynomial presentation of `f : R → A`, if `A` is perfect over the polynomial algebra;
the modules are in the universe of the rings.  See also [Stacks, Tag 0BZU]. -/
theorem nonempty_upperShriekFunctor_iso_derivedTensorProduct
    (p : PolynomialPresentation f)
    (hp : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := p.Poly) A) :
    letI : MonoidalCategoryStruct (ModuleCat.{u} R) :=
      ModuleCat.liftedModuleMonoidalStruct.{u, u}
    letI : MonoidalCategory (ModuleCat.{u} R) :=
      ModuleCat.liftedModuleMonoidal.{u, u}
    let R₀ := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{u} R))
    Nonempty (p.upperShriekFunctor.{u, u} ≅
      derivedTensorProductOver.{u, u} f (p.upperShriekFunctor.{u, u}.obj R₀)) :=
  p.upperShriekFunctor_iso_derivedTensorProduct.{u, u} hp

end Dualizing.PolynomialPresentation

end
