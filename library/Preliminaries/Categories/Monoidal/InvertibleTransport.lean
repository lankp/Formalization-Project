/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InvertibleTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence

/-!
# Invertible objects and functors with a comparison of tensor products

Let `F : C ⥤ D` be a functor between monoidal categories with isomorphisms `F(A ⊗ B) ≅ F A ⊗ F B`
for all `A` and `B` and `F(𝟙_ C) ≅ 𝟙_ D`, which need not be natural or coherent, and let `D` be
braided. If `X` is invertible, then so is `F X`. If `F` is an equivalence and `F X` is invertible,
then so is `X`.

## Main definitions

* `CategoryTheory.MonoidalCategory.hasInverseOfTensorComparison`: the inverse of `F X`

## Main results

* `CategoryTheory.MonoidalCategory.isInvertible_of_tensorComparison_of_braided`: `F X` is invertible
  if `X` is
* `CategoryTheory.MonoidalCategory.isInvertible_of_isInvertible_obj_of_tensorComparison`: `X` is
  invertible if `F X` is and `F` is an equivalence -/

@[expose] public noncomputable section

open CategoryTheory

namespace CategoryTheory.MonoidalCategory

open scoped MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]
  {D : Type*} [Category D] [MonoidalCategory D] [BraidedCategory D]

/-- Let `D` be braided, let `F(A ⊗ B) ≅ F A ⊗ F B` for all `A` and `B`, and let `F(𝟙_ C) ≅ 𝟙_ D`. An
inverse `X'` of `X` gives the inverse `F X'` of `F X`. -/
def hasInverseOfTensorComparison (F : C ⥤ D)
    (μ : ∀ A B : C, F.obj (A ⊗ B) ≅ F.obj A ⊗ F.obj B)
    (ε : F.obj (𝟙_ C) ≅ 𝟙_ D) {X : C} (h : HasInverse X) :
    HasInverse (F.obj X) :=
  HasInverse.ofBraided
    ((μ X h.inv).symm ≪≫ F.mapIso h.isoLeft ≪≫ ε)

/-- Let `D` be braided, let `F(A ⊗ B) ≅ F A ⊗ F B` for all `A` and `B`, and let `F(𝟙_ C) ≅ 𝟙_ D`. If
`X` is invertible, then so is `F X`. -/
theorem isInvertible_of_tensorComparison_of_braided (F : C ⥤ D)
    (μ : ∀ A B : C, F.obj (A ⊗ B) ≅ F.obj A ⊗ F.obj B)
    (ε : F.obj (𝟙_ C) ≅ 𝟙_ D) {X : C} (h : IsInvertible X) :
    IsInvertible (F.obj X) :=
  Nonempty.elim h fun hX ↦ ⟨hasInverseOfTensorComparison F μ ε hX⟩

omit [BraidedCategory D] in
/-- Let `F : C ⥤ D` be an equivalence with `C` braided, let `F(A ⊗ B) ≅ F A ⊗ F B` for all `A` and
`B`, and let `F(𝟙_ C) ≅ 𝟙_ D`. If `F X` is invertible, then so is `X`. -/
theorem isInvertible_of_isInvertible_obj_of_tensorComparison [BraidedCategory C] (F : C ⥤ D)
    [F.Full] [F.Faithful] [F.EssSurj]
    (μ : ∀ A B : C, F.obj (A ⊗ B) ≅ F.obj A ⊗ F.obj B)
    (ε : F.obj (𝟙_ C) ≅ 𝟙_ D) {X : C} (h : IsInvertible (F.obj X)) :
    IsInvertible X :=
  Nonempty.elim h fun hX ↦
    isInvertible_of_tensorIsoUnit (Y := F.objPreimage hX.inv)
      (F.preimageIso (μ X (F.objPreimage hX.inv) ≪≫
        whiskerLeftIso (F.obj X) (F.objObjPreimageIso hX.inv) ≪≫ hX.isoLeft ≪≫ ε.symm))

end CategoryTheory.MonoidalCategory

end
