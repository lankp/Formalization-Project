/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/Monoidal/KFlatExactPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization

/-!
# Dual pairs of K-flat complexes

Let `P` and `P'` be K-flat complexes that form a dual pair in the monoidal category of complexes.
Then they form a dual pair in the derived category.

## Main definitions

* `CochainComplex.KFlatMonoidal.exactPairingQ`: the dual pair in the derived category.

## References

* [Stacks Project, Tag 0FPR](https://stacks.math.columbia.edu/tag/0FPR)
* [Stacks Project, Tag 0FFP](https://stacks.math.columbia.edu/tag/0FFP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CochainComplex.KFlatBifunctor

universe w v u

namespace CochainComplex.KFlatMonoidal

attribute [local instance] homotopyMonoidal homotopyBraided

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory (CochainComplex A ℤ)] [HasDerivedCategory.{w} A]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    KFlat (curriedTensor A) P ∧ QuasiIso f)

/-- A dual pair of K-flat complexes is a dual pair in the derived category. -/
@[instance_reducible]
def exactPairingQ {P P' : CochainComplex A ℤ} (hP : KFlat (curriedTensor A) P)
    (hP' : KFlat (curriedTensor A) P') [ExactPairing P P'] :
    letI := derivedMonoidal A hres
    ExactPairing (DerivedCategory.Q.obj P) (DerivedCategory.Q.obj P') := by
  letI := kFlatQ_isLocalization (curriedTensor A) hres
  let q := Localization.Monoidal.toMonoidalCategory
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)) (Iso.refl (homotopyUnit A))
  letI hq : ExactPairing (q.obj P) (q.obj P') := ExactPairing.map q P P'
  let X : (kFlatObjects (curriedTensor A)).FullSubcategory := ⟨q.obj P, hP⟩
  let Y : (kFlatObjects (curriedTensor A)).FullSubcategory := ⟨q.obj P', hP'⟩
  letI hXY : ExactPairing X Y :=
    @ExactPairing.ofFullyFaithful _ _ _ _ _ _ (kFlatObjects (curriedTensor A)).ι _ _ _ X Y hq
  let d := Localization.Monoidal.toMonoidalCategory (kFlatQ (curriedTensor A))
    (kFlatQuasiIso (curriedTensor A)) (Iso.refl ((kFlatQ (curriedTensor A)).obj (𝟙_ _)))
  letI hd : ExactPairing (d.obj X) (d.obj Y) := ExactPairing.map d X Y
  exact @exactPairingCongr _ _ (derivedMonoidal A hres) _ _ _ _ hd
    (derivedQIso A P).symm (derivedQIso A P').symm

end CochainComplex.KFlatMonoidal
