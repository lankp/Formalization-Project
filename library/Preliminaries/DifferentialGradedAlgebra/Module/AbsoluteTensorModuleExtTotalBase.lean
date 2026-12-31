/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleExtTotalBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.AbsoluteTensorModuleExtTotalNatural
public import Preliminaries.DifferentialGradedAlgebra.Module.DegreeZeroBaseForget

/-!
# The change-of-rings tensor complex of a complex of `R`-modules

For a complex `K` of `R`-modules and a right differential graded module `N` over `A` in degree zero,
the complex `(A ⊗_R K) ⊗_A N` is the complex of `A`-modules of `(⨁ₙ K^n) ⊗_R N`, naturally in `K`.

## Main definitions

* `DifferentialGraded.absExtTensorRightTotalNatIso`: the natural isomorphism

## References

* [Stacks Project, Tag 06Y6](https://stacks.math.columbia.edu/tag/06Y6)
-/

@[expose] public noncomputable section

open CategoryTheory
open scoped TensorProduct DirectSum

universe u

namespace DifferentialGraded

open DifferentialGradedAlgebra DifferentialGradedModule

variable {R A : Type u} [CommRing R] [CommRing A]

/-- The isomorphism between the complex `(A ⊗_R K) ⊗_A N` and the complex of `A`-modules of
`(⨁ₙ K^n) ⊗_R N`, natural in the complex `K` of `R`-modules. -/
def absExtTensorRightTotalNatIso (f : R →+* A) :
    letI := f.toAlgebra
    ∀ (N : DifferentialGradedModule.{u, u, u} (degreeZero R A)),
      degreeZeroTotalFunctor R R ⋙
            absoluteTensorLeftFunctor (A := degreeZero R R) N ⋙
            degreeZeroComponentFunctor R A ≅
        CochainComplex.extendScalarsLarge.{u, u, u} f ⋙
          CochainComplex.tensorRightLarge.{u, u} (degreeZeroComplex N) := by
  letI := f.toAlgebra
  intro N
  exact Functor.isoWhiskerLeft (degreeZeroTotalFunctor R R)
        (absExtTensorRightNatIso f N (degreeZero R R)).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (degreeZeroTotalForgetSelfIso R) _ ≪≫
      Functor.leftUnitor _

end DifferentialGraded

end
