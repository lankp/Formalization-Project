/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/CurriedTensorCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatDerivedBifunctor
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorCommShiftTwoInstances

/-!
# The derived tensor product and the shift

The functors `K ⊗ -` and `- ⊗ L` on the monoidal derived category commute with the shift.

## Main definitions

* `CochainComplex.KFlatMonoidal.derivedMonoidalTensorLeftCommShift`,
  `CochainComplex.KFlatMonoidal.derivedMonoidalTensorRightCommShift`: the commutations.

## Implementation notes

The localizations are introduced in each statement, as in `derivedMonoidal`, so that the monoidal
structures are the same by definition.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.Localization CochainComplex.KFlatBifunctor

universe w v u

namespace CochainComplex.KFlatMonoidal

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]

attribute [local instance] homotopyMonoidal homotopyBraided

variable [HasDerivedCategory.{w} A] [BraidedCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    KFlat (curriedTensor A) P ∧ QuasiIso f)

include hres in
/-- The functor `K ⊗ -` on the derived category commutes with the shift, as the derived tensor
bifunctor does. -/
@[instance_reducible]
def derivedMonoidalTensorLeftCommShift (K : DerivedCategory A) :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
    letI := derivedMonoidal A hres
    (tensorLeft K).CommShift ℤ := by
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
  letI := derivedMonoidal A hres
  exact Functor.CommShift.ofIso ((derivedMonoidalTensorIso A hres).app K).symm ℤ

include hres in
/-- The functor `- ⊗ L` on the derived category commutes with the shift, as the derived tensor
bifunctor does. -/
@[instance_reducible]
def derivedMonoidalTensorRightCommShift (L : DerivedCategory A) :
    letI := kFlatQ_isLocalization (curriedTensor A) hres
    letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
    letI := derivedMonoidal A hres
    (tensorRight L).CommShift ℤ := by
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  letI := kFlatQLeft_isLocalization (curriedTensor A) (exists_kFlatLeft_quasiIso A hres)
  letI := derivedMonoidal A hres
  exact Functor.CommShift.ofIso
    (show (derivedBifunctor (curriedTensor A)).flip.obj L ≅ tensorRight L from
      (((flipFunctor _ _ _).mapIso (derivedMonoidalTensorIso A hres)).app L).symm) ℤ

end CochainComplex.KFlatMonoidal
