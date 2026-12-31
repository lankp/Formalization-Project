/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/TrivialDualityBundlePerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundleConjugation
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityInvertibleKernel

/-!
# Derived Hom out of a perfect algebra as a derived tensor product

Let `f : R ⟶ A` be a homomorphism of commutative rings such that `A` is a perfect `R`-module, and
let the complex `L` represent `RHom_R(A, R)` in `D(A)`. Then `RHom_R(A, -)` is `K ↦ K ⊗ L`.

## Main results

* `Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect`: the isomorphism for modules
  in the universe of the rings.

## References

* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.DerivedTensor
open DifferentialGraded DifferentialGradedModule

attribute [local instance 10000] HasDerivedCategory.standard

universe u

namespace Dualizing

variable {R A : Type u} [CommRing R] [CommRing A]

/-- Let `f : R ⟶ A` make `A` a perfect `R`-module and let `L` represent `RHom_R(A, R)` in `D(A)`.
Then `RHom_R(A, -)` is `K ↦ K ⊗ L`. -/
@[stacks 0BZE "for a complex that represents the dual"]
theorem nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect (f : R →+* A)
    (hperf : letI := f.toAlgebra
      DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := R) A)
    (L : CochainComplex (ModuleCat.{u} A) ℤ)
    (hL : Nonempty (DerivedCategory.Q.obj L ≅
      (Dualizing.derivedHom.{u, u} f).obj
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)))) :
    letI := f.toAlgebra
    Nonempty (Dualizing.derivedHom.{u, u} f ≅
      (canonicalDerivedTensorChangeOfRings.{u, u, u} f L).F) := by
  let := f.toAlgebra
  obtain ⟨M, ⟨eFun⟩, ⟨eClass⟩⟩ := exists_derivedHom_iso_derivedTensor hperf
  obtain ⟨eCanon⟩ := nonempty_derivedTensorBimoduleFunctor_iso_canonical f M
  obtain ⟨eL⟩ := hL
  exact ⟨eFun ≪≫ eCanon ≪≫ InvertibleKernel.derivedTensorIsoOfDerivedIso f
    (((degreeZeroDerivedComponentIso (R := R) (A := A)).app M.rightModule).symm ≪≫
      eClass.symm ≪≫ eL.symm) _ _⟩

end Dualizing

end
