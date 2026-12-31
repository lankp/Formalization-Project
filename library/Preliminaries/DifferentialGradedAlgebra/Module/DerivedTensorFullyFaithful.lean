/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorFullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Preliminaries.DifferentialGradedAlgebra.Module.CohomologyActionTensor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomCoproducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorCounitDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorTriangulated
public import Preliminaries.DifferentialGradedAlgebra.Module.RegularModuleCompact
public import Preliminaries.DifferentialGradedAlgebra.Module.WeakGeneratorIsoCriterion
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived tensor product with a compact bimodule is fully faithful

Let `N` be a differential graded `(A, B)`-bimodule that is compact in `D(B, d)` and such that
`H^k(A) ⟶ Hom_{D(B, d)}(N, N[k])` is bijective for all `k`. Then `- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is
fully faithful.

## Main definitions

* `DifferentialGraded.Bimodule.derivedTensorFunctorFullyFaithful`: the functor `- ⊗_A^𝐋 N` is fully
  faithful.

## Main results

* `DifferentialGraded.Bimodule.isIso_unit_derivedTensorFunctor_adj_derivedHomFunctor`: the morphism
  `M ⟶ RHom(N, M ⊗_A^𝐋 N)` is an isomorphism.

## References

* [Stacks Project, Tag 09R9](https://stacks.math.columbia.edu/tag/09R9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

universe u

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- Let `N` be compact in `D(B, d)` and let `H^k(A) ⟶ Hom_{D(B, d)}(N, N[k])` be bijective for all
`k`. Then `M ⟶ RHom(N, M ⊗_A^𝐋 N)` is an isomorphism for all `M`. -/
theorem isIso_unit_derivedTensorFunctor_adj_derivedHomFunctor (N : Bimodule A B)
    [IsCompactObject.{u} ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule)]
    (h2 : ∀ k : ℤ, Function.Bijective (N.cohomologyEndomorphismComparison k)) :
    IsIso (derivedTensorFunctorAdjunction N).unit := by
  have : IsCompactObject.{u} ((derivedTensorFunctor N).obj
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))) :=
    isCompactObject_of_iso (derivedTensorRegularIso N) ‹_›
  let adj := derivedTensorFunctorAdjunction N
  have : (derivedHomData A B N.rightModule N.leftAction).functor.Additive :=
    adj.right_adjoint_additive
  let _ : (derivedHomData A B N.rightModule N.leftAction).functor.CommShift ℤ :=
    adj.rightAdjointCommShift ℤ
  have : adj.CommShift ℤ := adj.commShift_of_leftAdjoint ℤ
  have : (derivedHomData A B N.rightModule N.leftAction).functor.IsTriangulated :=
    adj.isTriangulated_rightAdjoint
  have := preservesColimitsOfShape_discrete_derivedHomFunctor N
  exact isIso_of_isIso_app_regularModule _
    (adj.isIso_unit_app_of_isWeakTriangulatedGenerator
      (isWeakTriangulatedGenerator_q_regularModule A) fun n ↦
        (bijective_cohomologyEndomorphismComparison_iff_shift N n).1 (h2 n))

/-- Let `N` be a differential graded `(A, B)`-bimodule such that

1. `N` is a compact object of `D(B, d)`;
2. the map `H^k(A) ⟶ Hom_{D(B, d)}(N, N[k])` is bijective for all `k`.

Then `- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is fully faithful. -/
@[stacks 09R9]
def derivedTensorFunctorFullyFaithful (N : Bimodule A B)
    [IsCompactObject.{u} ((toHomotopyCategory B ⋙ (quasiIsomorphisms B).Q).obj N.rightModule)]
    (h2 : ∀ k : ℤ, Function.Bijective (N.cohomologyEndomorphismComparison k)) :
    (derivedTensorFunctor N).FullyFaithful :=
  have := isIso_unit_derivedTensorFunctor_adj_derivedHomFunctor N h2
  (derivedTensorFunctorAdjunction N).fullyFaithfulLOfIsIsoUnit

end DifferentialGraded.Bimodule

end
