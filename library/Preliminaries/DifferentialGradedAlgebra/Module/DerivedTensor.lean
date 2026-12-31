/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedFunctorCriterion

/-!
# Left derivability of the tensor product

Let `N` be a differential graded `(A, B)`-bimodule.

## Main definitions

* `DifferentialGraded.Bimodule.tensorFunctorToDerivedCategory`: the functor
  `- ⊗_A N : K(A, d) ⥤ D(B, d)`.

## Main results

* `DifferentialGraded.Bimodule.tensorFunctorToDerivedCategory_hasLeftDerivedFunctor_of_resolutions`:
  it has a left derived functor if every module has a quasi-isomorphism from a module `P` with
  `Hom_{K(A, d)}(P, M) = 0` for all acyclic `M`.

## References

* [Stacks Project, Tag 09LS](https://stacks.math.columbia.edu/tag/09LS)
-/

@[expose] public noncomputable section

open CategoryTheory DifferentialGradedModule

namespace DifferentialGraded.Bimodule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- Ordinary tensoring with the bimodule `N`, viewed as a functor from the homotopy category of
differential graded `A`-modules to the derived category of differential graded `B`-modules. -/
abbrev tensorFunctorToDerivedCategory (N : Bimodule A B) :
    HomotopyCategory A ⥤ (quasiIsomorphisms B).Localization :=
  tensorHomotopyFunctor N ⋙ (quasiIsomorphisms B).Q

/-- If every module has a quasi-isomorphism from a module `P` with `Hom_{K(A, d)}(P, M) = 0` for all
acyclic `M`, then `- ⊗_A N : K(A, d) ⥤ D(B, d)` has a left derived functor. -/
theorem tensorFunctorToDerivedCategory_hasLeftDerivedFunctor_of_resolutions (N : Bimodule A B)
    (hres : ∀ M : DifferentialGradedModule.{u, u, u} A,
      ∃ (P : DifferentialGradedModule.{u, u, u} A) (f : P ⟶ M),
      QuasiIso ((forgetToCochainComplex A).map f) ∧
        (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P)) :
    (tensorFunctorToDerivedCategory N).HasLeftDerivedFunctor (quasiIsomorphisms A) :=
  hasLeftDerivedFunctor_of_exists_quasiIso_leftOrthogonal A _ hres

end DifferentialGraded.Bimodule

end
