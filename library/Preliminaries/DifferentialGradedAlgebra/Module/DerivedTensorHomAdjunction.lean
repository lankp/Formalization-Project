/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedTensorHomAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.DerivedCategories.Absolute
public import Preliminaries.DifferentialGradedAlgebra.Module.BimoduleTensorHom
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryHom
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedHomFunctor
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorFunctor

/-!
# The adjunction of the derived tensor product and derived Hom of differential graded modules

Let `N` be a differential graded `(A, B)`-bimodule. Then `- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is left
adjoint to `RHom(N, -)`.

## Main definitions

* `DifferentialGraded.Bimodule.derivedTensorFunctorAdjunction`: the adjunction.

## References

* [Stacks Project, Tag 09LT](https://stacks.math.columbia.edu/tag/09LT)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u w w'

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

/-- Every object `X` of `K(A, d)` has a quasi-isomorphism `P ⟶ X` such that
`Hom_{K(A, d)}(P, Y) = Hom_{D(A, d)}(P, Y)` for all `Y`. -/
theorem exists_resolution_map_bijective (A : DifferentialGradedAlgebra.{u, u} R)
    (X : HomotopyCategory.{u, u, u} A) :
    ∃ (P : HomotopyCategory A) (s : P ⟶ X), quasiIsomorphisms A s ∧
      ∀ Y : HomotopyCategory A,
        Function.Bijective ((quasiIsomorphisms A).Q.map : (P ⟶ Y) →
          ((quasiIsomorphisms A).Q.obj P ⟶ (quasiIsomorphisms A).Q.obj Y)) := by
  obtain ⟨P, s, hs, hP⟩ := exists_trW_leftOrthogonal_of_exists_quasiIso_leftOrthogonal A
    (exists_quasiIso_leftOrthogonal_acyclic A) X
  exact ⟨P, s, acyclic_trW_eq_quasiIsomorphisms A ▸ hs, bijective_q_map_of_leftOrthogonal hP⟩

/-- Every object `X` of `K(A, d)` has a quasi-isomorphism `X ⟶ I` such that
`Hom_{K(A, d)}(Y, I) = Hom_{D(A, d)}(Y, I)` for all `Y`. -/
theorem exists_coresolution_map_bijective (A : DifferentialGradedAlgebra.{u, u} R)
    (X : HomotopyCategory.{u, u, u} A) :
    ∃ (I : HomotopyCategory A) (s : X ⟶ I), quasiIsomorphisms A s ∧
      ∀ Y : HomotopyCategory A,
        Function.Bijective ((quasiIsomorphisms A).Q.map : (Y ⟶ I) →
          ((quasiIsomorphisms A).Q.obj Y ⟶ (quasiIsomorphisms A).Q.obj I)) := by
  obtain ⟨I, s, hs, hI⟩ := exists_trW_rightOrthogonal_of_exists_quasiIso_rightOrthogonal A
    (exists_quasiIso_rightOrthogonal_acyclic A) X
  exact ⟨I, s, acyclic_trW_eq_quasiIsomorphisms A ▸ hs, bijective_q_map_of_rightOrthogonal hI⟩

end DifferentialGradedModule

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra.{u, u} R}

/-- For a differential graded `(A, B)`-bimodule `N`, the functor `- ⊗_A^𝐋 N : D(A, d) ⥤ D(B, d)` is
left adjoint to `RHom(N, -)`. -/
@[stacks 09LT, sga "5 IIIB 5.2" "5.2.3"]
def derivedTensorFunctorAdjunction (N : Bimodule A B) :
    derivedTensorFunctor N ⊣ (derivedHomData A B N.rightModule N.leftAction).functor :=
  let D := derivedHomData A B N.rightModule N.leftAction
  let β : homHomotopyCategoryFunctor A B N.rightModule N.leftAction ⋙ (quasiIsomorphisms A).Q ⟶
    (quasiIsomorphisms B).Q ⋙ D.functor := D.comparison
  have : D.functor.IsRightDerivedFunctor β (quasiIsomorphisms B) := D.isRightDerived
  have := Functor.isLeftDerivedFunctor_comp_of_resolutions (quasiIsomorphisms A)
    (derivedTensorFunctorCounit N) D.functor (exists_resolution_map_bijective A)
  have := Functor.isRightDerivedFunctor_comp_of_coresolutions (quasiIsomorphisms B) β
    (derivedTensorFunctor N) (exists_coresolution_map_bijective B)
  (tensorHomotopyFunctorAdjunction N).derived (quasiIsomorphisms A)
    (quasiIsomorphisms B) (derivedTensorFunctorCounit N) β

/-- The functor `- ⊗_A^𝐋 N` preserves colimits. -/
instance instPreservesColimitsOfSizeDerivedTensorFunctor (N : Bimodule A B) :
    Limits.PreservesColimitsOfSize.{w', w} (derivedTensorFunctor N) :=
  (derivedTensorFunctorAdjunction N).leftAdjoint_preservesColimits

end DifferentialGraded.Bimodule
