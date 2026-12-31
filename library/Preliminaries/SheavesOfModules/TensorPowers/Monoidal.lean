/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorPowers/Monoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.End
import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Categories.Monoidal.TensorPow

/-!
# Integer tensor powers of an invertible object of a monoidal category

## Main definitions

* `DCAG.TensorPowers.TensorInverse`: a two-sided tensor inverse of `L`.
* `DCAG.TensorPowers.intTensorPow`: the integer tensor power.
* `DCAG.TensorPowers.zeroIso`: `L ^⊗ 0 ≅ 𝟙_ C`.
* `DCAG.TensorPowers.oneIso`: `L ^⊗ 1 ≅ L`.
* `DCAG.TensorPowers.reindex`: Reindexing.
* `DCAG.TensorPowers.TensorInverse.succIso`: `L ^⊗ (n+1) ≅ L ^⊗ n ⊗ L`.
* `DCAG.TensorPowers.TensorInverse.predIso`: `L ^⊗ (n-1) ≅ L ^⊗ n ⊗ L⁻¹`.
* `DCAG.TensorPowers.TensorInverse.addNatIso`: the addition law for a nonnegative second exponent.
* `DCAG.TensorPowers.TensorInverse.subNatIso`: the addition law for a nonpositive second exponent.
* `DCAG.TensorPowers.TensorInverse.addIso`: the addition law for integer tensor powers.
* `DCAG.TensorPowers.TensorInverse.tensorInversePow`: every integer tensor power of an invertible
  object is invertible, the inverse of `L ^⊗ n` being `L ^⊗ (-n)`.
* `DCAG.TensorPowers.tensorInverseOfTensorLeft`: Conversely, if tensoring on the left by `L` is an
  equivalence then `L` has a two-sided tensor inverse, namely the image of the unit under the
  inverse equivalence.
* `DCAG.TensorPowers.TensorInverse.tensor`: a tensor product of two objects with two-sided tensor
  inverses again has one.

## Main results

* `DCAG.TensorPowers.TensorInverse.isEquivalence_tensorLeft`: tensoring on the left by an object
  with a two-sided tensor inverse is an equivalence.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)

namespace DCAG.TensorPowers

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A two-sided tensor inverse of `L`. -/
structure TensorInverse (L : C) where
  /-- The inverse object. -/
  inv : C
  /-- `L ⊗ inv ≅ 𝟙_ C`. -/
  mulIso : L ⊗ inv ≅ 𝟙_ C
  /-- `inv ⊗ L ≅ 𝟙_ C`. -/
  mulIso' : inv ⊗ L ≅ 𝟙_ C

/-- The integer tensor power. -/
def intTensorPow (L L' : C) : ℤ → C
  | .ofNat n => tensorPow L n
  | .negSucc n => tensorPow L' (n + 1)

/-- `L ^⊗ 0 ≅ 𝟙_ C`. -/
def zeroIso (L L' : C) : intTensorPow L L' 0 ≅ 𝟙_ C := Iso.refl _

/-- `L ^⊗ 1 ≅ L`. -/
def oneIso (L L' : C) : intTensorPow L L' 1 ≅ L := λ_ L

/-- Reindexing. -/
def reindex (L L' : C) {n m : ℤ} (h : n = m) : intTensorPow L L' n ≅ intTensorPow L L' m :=
  eqToIso (by rw [h])

namespace TensorInverse

variable {L : C} (h : TensorInverse L)

/-- `L ^⊗ (n+1) ≅ L ^⊗ n ⊗ L`. -/
noncomputable def succIso (n : ℤ) :
    intTensorPow L h.inv (n + 1) ≅ intTensorPow L h.inv n ⊗ L := by
  rcases n with k | k
  · exact Iso.refl _
  · cases k with
    | zero =>
        exact (α_ (𝟙_ C) h.inv L ≪≫ whiskerLeftIso (𝟙_ C) h.mulIso' ≪≫ λ_ (𝟙_ C)).symm
    | succ k =>
        exact (α_ (tensorPow h.inv (k + 1)) h.inv L ≪≫
          whiskerLeftIso _ h.mulIso' ≪≫ ρ_ _).symm

/-- `L ^⊗ (n-1) ≅ L ^⊗ n ⊗ L⁻¹`. -/
noncomputable def predIso (n : ℤ) :
    intTensorPow L h.inv (n - 1) ≅ intTensorPow L h.inv n ⊗ h.inv := by
  rcases n with k | k
  · cases k with
    | zero => exact Iso.refl _
    | succ k =>
        exact reindex L h.inv (show ((k : ℤ) + 1) - 1 = (k : ℤ) by lia) ≪≫
          (α_ (tensorPow L k) L h.inv ≪≫ whiskerLeftIso _ h.mulIso ≪≫ ρ_ _).symm
  · exact Iso.refl _

/-- The addition law for a nonnegative second exponent. -/
@[ega "0 5.4.4" "partial"]
noncomputable def addNatIso (n : ℤ) : (k : ℕ) →
    intTensorPow L h.inv n ⊗ intTensorPow L h.inv (k : ℤ) ≅
      intTensorPow L h.inv (n + (k : ℤ))
  | 0 => ρ_ _ ≪≫ reindex L h.inv (by lia)
  | k + 1 =>
      whiskerLeftIso _ (h.succIso (k : ℤ)) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (addNatIso n k) L ≪≫
          (h.succIso (n + (k : ℤ))).symm ≪≫ reindex L h.inv (by lia)

/-- The addition law for a nonpositive second exponent. -/
@[ega "0 5.4.4" "partial"]
noncomputable def subNatIso (n : ℤ) : (k : ℕ) →
    intTensorPow L h.inv n ⊗ intTensorPow L h.inv (-(k : ℤ)) ≅
      intTensorPow L h.inv (n - (k : ℤ))
  | 0 => ρ_ _ ≪≫ reindex L h.inv (by lia)
  | k + 1 =>
      whiskerLeftIso _ (reindex L h.inv (show -((k : ℤ) + 1) = -(k : ℤ) - 1 by lia) ≪≫
          h.predIso (-(k : ℤ))) ≪≫
        (α_ _ _ _).symm ≪≫ whiskerRightIso (subNatIso n k) h.inv ≪≫
          (h.predIso (n - (k : ℤ))).symm ≪≫ reindex L h.inv (by lia)

/-- The addition law for integer tensor powers. -/
@[ega "0 5.4.4" "more general"]
noncomputable def addIso (n m : ℤ) :
    intTensorPow L h.inv n ⊗ intTensorPow L h.inv m ≅ intTensorPow L h.inv (n + m) := by
  rcases m with k | k
  · exact h.addNatIso n k
  · exact whiskerLeftIso _ (reindex L h.inv
        (show (Int.negSucc k : ℤ) = -((k : ℤ) + 1) from Int.negSucc_eq k)) ≪≫
      h.subNatIso n (k + 1) ≪≫ reindex L h.inv (by lia)

/-- Every integer tensor power of an invertible object is invertible, the inverse of `L ^⊗ n` being
`L ^⊗ (-n)`. -/
noncomputable def tensorInversePow (n : ℤ) : TensorInverse (intTensorPow L h.inv n) where
  inv := intTensorPow L h.inv (-n)
  mulIso := h.addIso n (-n) ≪≫ reindex L h.inv (by lia) ≪≫ zeroIso L h.inv
  mulIso' := h.addIso (-n) n ≪≫ reindex L h.inv (by lia) ≪≫ zeroIso L h.inv

include h in
/-- Tensoring on the left by an object with a two-sided tensor inverse is an equivalence. -/
theorem isEquivalence_tensorLeft : (tensorLeft L).IsEquivalence :=
  CategoryTheory.Equivalence.isEquivalence_functor
    (CategoryTheory.Equivalence.mk (tensorLeft L) (tensorLeft h.inv)
      ((leftUnitorNatIso C).symm ≪≫ ((tensoringLeft C).mapIso h.mulIso').symm ≪≫
        tensorLeftTensor h.inv L)
      ((tensorLeftTensor L h.inv).symm ≪≫ (tensoringLeft C).mapIso h.mulIso ≪≫
        leftUnitorNatIso C))

end TensorInverse

section Braided

variable [BraidedCategory C]

/-- Conversely, if tensoring on the left by `L` is an equivalence then `L` has a two-sided tensor
inverse, namely the image of the unit under the inverse equivalence. -/
noncomputable def tensorInverseOfTensorLeft (L : C) [(tensorLeft L).IsEquivalence] :
    TensorInverse L where
  inv := (tensorLeft L).inv.obj (𝟙_ C)
  mulIso := (tensorLeft L).asEquivalence.counitIso.app (𝟙_ C)
  mulIso' := β_ _ _ ≪≫ (tensorLeft L).asEquivalence.counitIso.app (𝟙_ C)

/-- A tensor product of two objects with two-sided tensor inverses again has one. -/
noncomputable def TensorInverse.tensor {L N : C} (h : TensorInverse L) (k : TensorInverse N) :
    TensorInverse (L ⊗ N) := by
  letI := h.isEquivalence_tensorLeft
  letI := k.isEquivalence_tensorLeft
  letI : (tensorLeft (L ⊗ N)).IsEquivalence :=
    Functor.isEquivalence_of_iso (tensorLeftTensor L N).symm
  exact tensorInverseOfTensorLeft (L ⊗ N)

end Braided

end DCAG.TensorPowers
