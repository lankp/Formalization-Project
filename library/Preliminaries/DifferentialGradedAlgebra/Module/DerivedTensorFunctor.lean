/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryCoproducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived tensor product with a bimodule

For a differential graded `(A, B)`-bimodule `N`, the derived tensor product
`- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is the left derived functor of the composite
`K(A, d) ⥤ K(B, d) ⥤ D(B, d)` of `- ⊗_A N` with the localization. It exists, as every module has a
resolution that is left orthogonal to the acyclic modules.

## Main definitions

* `DifferentialGraded.Bimodule.derivedTensorFunctor`: the derived tensor product
* `DifferentialGraded.Bimodule.derivedTensorFunctorCounit`: the natural map `M ⊗_A^𝐋 N → M ⊗_A N`

## Main results

* `DifferentialGradedModule.exists_quasiIso_leftOrthogonal_acyclic`: the resolutions
* `DifferentialGraded.Bimodule.derivedTensorFunctor_isLeftDerivedFunctor`: the universal property

## References

* [Stacks Project, Tag 09LS](https://stacks.math.columbia.edu/tag/09LS)
* [Stacks Project, Tag 06XN](https://stacks.math.columbia.edu/tag/06XN)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

/-- Every differential graded `A`-module `M` receives a quasi-isomorphism from a differential
graded `A`-module whose class in `K(A, d)` is orthogonal on the left to the acyclic modules. -/
theorem exists_quasiIso_leftOrthogonal_acyclic (A : DifferentialGradedAlgebra.{u, u} R)
    (M : DifferentialGradedModule.{u, u, u} A) :
    ∃ (P : DifferentialGradedModule.{u, u, u} A) (f : P ⟶ M),
      QuasiIso ((forgetToCochainComplex A).map f) ∧
        (acyclic A).leftOrthogonal ((toHomotopyCategory A).obj P) := by
  obtain ⟨P, f, hf, hP⟩ := exists_isQuasiIsomorphism_leftOrthogonal.{u, u, u} M
  exact ⟨P, f, quasiIso_of_isQuasiIsomorphism f hf, hP⟩

end DifferentialGradedModule

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- The functor `K(A, d) ⥤ D(B, d)` given by `- ⊗_A N` has a left derived functor. -/
@[stacks 09LS "existence of the total left derived functor"]
theorem tensorFunctorToDerivedCategory_hasLeftDerivedFunctor (N : Bimodule A B) :
    (tensorFunctorToDerivedCategory N).HasLeftDerivedFunctor (quasiIsomorphisms A) :=
  tensorFunctorToDerivedCategory_hasLeftDerivedFunctor_of_resolutions N
    (exists_quasiIso_leftOrthogonal_acyclic A)

/-- The derived tensor product `- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)`. -/
@[stacks 09LS "the derived tensor functor"]
def derivedTensorFunctor (N : Bimodule A B) : derivedCategory A ⥤ derivedCategory B := by
  letI := tensorFunctorToDerivedCategory_hasLeftDerivedFunctor N
  exact (tensorFunctorToDerivedCategory N).totalLeftDerived
    (quasiIsomorphisms A).Q (quasiIsomorphisms A)

/-- The natural map `M ⊗_A^𝐋 N → M ⊗_A N` in `D(B, d)`. -/
@[stacks 0BZ2 "the canonical map from the derived to the plain tensor product"]
def derivedTensorFunctorCounit (N : Bimodule A B) :
    (quasiIsomorphisms A).Q ⋙ derivedTensorFunctor N ⟶ tensorFunctorToDerivedCategory N := by
  letI := tensorFunctorToDerivedCategory_hasLeftDerivedFunctor N
  exact (tensorFunctorToDerivedCategory N).totalLeftDerivedCounit
    (quasiIsomorphisms A).Q (quasiIsomorphisms A)

/-- With the map `derivedTensorFunctorCounit`, the derived tensor product is the left derived
functor of `- ⊗_A N`. -/
@[stacks 09LS "universal property"]
instance derivedTensorFunctor_isLeftDerivedFunctor (N : Bimodule A B) :
    (derivedTensorFunctor N).IsLeftDerivedFunctor
      (derivedTensorFunctorCounit N) (quasiIsomorphisms A) := by
  let := tensorFunctorToDerivedCategory_hasLeftDerivedFunctor N
  change ((tensorFunctorToDerivedCategory N).totalLeftDerived
    (quasiIsomorphisms A).Q (quasiIsomorphisms A)).IsLeftDerivedFunctor
    ((tensorFunctorToDerivedCategory N).totalLeftDerivedCounit
      (quasiIsomorphisms A).Q (quasiIsomorphisms A))
    (quasiIsomorphisms A)
  infer_instance

end DifferentialGraded.Bimodule

end
