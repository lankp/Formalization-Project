/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Module/DerivedHomCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.RightAdjointCoproducts
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategory
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedCategoryDevissage
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorHomAdjunction
public import Preliminaries.DifferentialGradedAlgebra.Module.DerivedTensorTriangulated

/-!
# Derived Hom out of a compact bimodule commutes with direct sums

## Main results

* `DifferentialGradedModule.isWeakTriangulatedGenerator_q_regularModule`: the module `A` is a weak
  generator of `D(A, d)`.
* `DifferentialGraded.Bimodule.preservesColimitsOfShape_discrete_derivedHomFunctor`: the functor
  `RHom(N, -) : D(B, d) ⥤ D(A, d)` preserves direct sums if `A` and `A ⊗_A^𝐋 N` are compact.

## References

* [Stacks Project, Tag 09R9](https://stacks.math.columbia.edu/tag/09R9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

universe u

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]

/-- The module `A` is a weak generator of `D(A, d)`: if `Hom_{D(A, d)}(A[k], M) = 0` for all `k`,
then `M = 0`. -/
theorem isWeakTriangulatedGenerator_q_regularModule (A : DifferentialGradedAlgebra R) :
    ObjectProperty.IsWeakTriangulatedGenerator (ObjectProperty.singleton
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))) := by
  set E := (toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A)
  intro K hK
  set P : ObjectProperty (derivedCategory A) := (ObjectProperty.singleton K).shiftClosure ℤ
  have hPK : P K :=
    ⟨K, 0, ((shiftFunctorZero (derivedCategory A) ℤ).app K).symm,
      (ObjectProperty.singleton_iff K K).2 rfl⟩
  have hshiftK : ∀ n : ℤ, ((ObjectProperty.singleton E).shiftClosure ℤ).rightOrthogonal
      ((CategoryTheory.shiftFunctor (derivedCategory A) n).obj K) :=
    fun n ↦ ((ObjectProperty.singleton E).shiftClosure ℤ).rightOrthogonal.le_shift n _ hK
  have key : ∀ X, P.leftOrthogonal X := by
    refine property_of_coproducts_of_two_out_of_three_of_shifts A P.leftOrthogonal
      (fun Kf hKf ↦ ?_) (fun Δ hΔ ↦ ⟨?_, ?_, ?_⟩) (fun k ↦ ?_)
    · exact fun Y f hY ↦ Limits.Sigma.hom_ext _ _ fun i ↦ by
        rw [Limits.comp_zero]; exact hKf i _ hY
    · exact fun h₁ h₂ ↦ P.leftOrthogonal.ext_of_isTriangulatedClosed₃ Δ hΔ h₁ h₂
    · exact fun h₁ h₃ ↦ P.leftOrthogonal.ext_of_isTriangulatedClosed₂ Δ hΔ h₁ h₃
    · exact fun h₂ h₃ ↦ P.leftOrthogonal.ext_of_isTriangulatedClosed₁ Δ hΔ h₂ h₃
    · intro Y f hY
      obtain ⟨K', n, e, ⟨⟩⟩ := hY
      rw [← cancel_mono e.hom, Limits.zero_comp]
      exact hshiftK n (f ≫ e.hom) ⟨E, k, Iso.refl _, (ObjectProperty.singleton_iff E E).2 rfl⟩
  exact (IsZero.iff_id_eq_zero K).2 (key K (𝟙 K) hPK)

end DifferentialGradedModule

namespace DifferentialGraded.Bimodule

open DifferentialGradedModule

variable {R : Type u} [CommRing R] {A B : DifferentialGradedAlgebra R}

/-- Let `N` be a differential graded `(A, B)`-bimodule such that `A` is compact in `D(A, d)` and
`A ⊗_A^𝐋 N` is compact in `D(B, d)`. Then `RHom(N, -) : D(B, d) ⥤ D(A, d)` preserves direct sums. -/
theorem preservesColimitsOfShape_discrete_derivedHomFunctor (N : Bimodule A B)
    [IsCompactObject.{u}
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A))]
    [IsCompactObject.{u} ((derivedTensorFunctor N).obj
      ((toHomotopyCategory A ⋙ (quasiIsomorphisms A).Q).obj (regularModule A)))] :
    ∀ I : Type u, PreservesColimitsOfShape (Discrete I)
      (derivedHomData A B N.rightModule N.leftAction).functor := by
  have adj := derivedTensorFunctorAdjunction N
  have : (derivedHomData A B N.rightModule N.leftAction).functor.Additive :=
    adj.right_adjoint_additive
  exact preservesCoproducts_of_isCompactObject_map adj _
    (isWeakTriangulatedGenerator_q_regularModule A) ‹_› ‹_›

end DifferentialGraded.Bimodule

end
