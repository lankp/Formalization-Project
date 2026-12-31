/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InvertibleObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Category
public import Mathlib.Tactic.TFAE
public import Preliminaries.Tags.StacksAttribute

/-!
# Invertible objects of a monoidal category

An object `X` is invertible if there is an object `X'` with `X ⊗ X' ≅ 𝟙_ C` and `X' ⊗ X ≅ 𝟙_ C`.
Equivalently, `tensorLeft X` or `tensorRight X` is an equivalence.

## Main definitions

* `CategoryTheory.MonoidalCategory.HasInverse`: an inverse of an object
* `CategoryTheory.MonoidalCategory.IsInvertible`: the object has an inverse
* `CategoryTheory.MonoidalCategory.hasInverseOfTensorLeftIsEquivalence`: the inverse of `X` if
  `tensorLeft X` is an equivalence
* `CategoryTheory.MonoidalCategory.hasInverseOfIso`: the inverse of an object that is isomorphic to
  an object with an inverse

## Main results

* `CategoryTheory.MonoidalCategory.isInvertible_of_iso`: an object that is isomorphic to an
  invertible object is invertible

## References

* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public section

namespace CategoryTheory.MonoidalCategory

open CategoryTheory MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]

/-- A two-sided tensor inverse for an object `X` of a monoidal category: an object `inv`
together with isomorphisms `X ⊗ inv ≅ 𝟙_ C` and `inv ⊗ X ≅ 𝟙_ C`. -/
@[stacks_fixed 0FFN]
structure HasInverse (X : C) where
  /-- The candidate inverse object. -/
  inv : C
  /-- The isomorphism `X ⊗ inv ≅ 𝟙_ C`. -/
  isoLeft : X ⊗ inv ≅ 𝟙_ C
  /-- The isomorphism `inv ⊗ X ≅ 𝟙_ C`. -/
  isoRight : inv ⊗ X ≅ 𝟙_ C

/-- An object of a monoidal category is *invertible* if it has a two-sided tensor inverse. -/
@[stacks 0FFN]
def IsInvertible (X : C) : Prop := Nonempty (HasInverse X)

namespace HasInverse

/-- Two two-sided tensor inverses `X'` and `X''` of `X` are isomorphic, via
`X' ≅ X' ⊗ 𝟙_ C ≅ X' ⊗ (X ⊗ X'') ≅ (X' ⊗ X) ⊗ X'' ≅ 𝟙_ C ⊗ X'' ≅ X''`. -/
noncomputable def invIso {X : C} (h₁ h₂ : HasInverse X) : h₁.inv ≅ h₂.inv :=
  (ρ_ h₁.inv).symm ≪≫ tensorIso (Iso.refl h₁.inv) h₂.isoLeft.symm ≪≫
    (α_ h₁.inv X h₂.inv).symm ≪≫ tensorIso h₁.isoRight (Iso.refl h₂.inv) ≪≫ λ_ h₂.inv

/-- The equivalence `tensorLeft X` given by a tensor inverse of `X`, with quasi-inverse
`tensorLeft h.inv`. -/
noncomputable def tensorLeftEquivalence {X : C} (h : HasInverse X) : C ≌ C :=
  .mk (tensorLeft X) (tensorLeft h.inv)
    ((leftUnitorNatIso C).symm
      ≪≫ (tensoringLeft C).mapIso h.isoRight.symm
      ≪≫ tensorLeftTensor h.inv X)
    ((tensorLeftTensor X h.inv).symm
      ≪≫ (tensoringLeft C).mapIso h.isoLeft
      ≪≫ leftUnitorNatIso C)

/-- The equivalence `tensorRight X` given by a tensor inverse of `X`, with quasi-inverse
`tensorRight h.inv`. -/
noncomputable def tensorRightEquivalence {X : C} (h : HasInverse X) : C ≌ C :=
  .mk (tensorRight X) (tensorRight h.inv)
    ((rightUnitorNatIso C).symm
      ≪≫ (tensoringRight C).mapIso h.isoLeft.symm
      ≪≫ tensorRightTensor X h.inv)
    ((tensorRightTensor h.inv X).symm
      ≪≫ (tensoringRight C).mapIso h.isoRight
      ≪≫ rightUnitorNatIso C)

end HasInverse

/-- If `tensorLeft X` is an equivalence, then an essential preimage of `𝟙_ C` is a
two-sided tensor inverse of `X`. -/
noncomputable def hasInverseOfTensorLeftIsEquivalence {X : C}
    [(tensorLeft X).IsEquivalence] : HasInverse X :=
  let X' : C := (tensorLeft X).objPreimage (𝟙_ C)
  let isoLeft : X ⊗ X' ≅ 𝟙_ C := (tensorLeft X).objObjPreimageIso (𝟙_ C)
  { inv := X'
    isoLeft := isoLeft
    isoRight := (tensorLeft X).preimageIso <|
      (associator X X' X).symm
        ≪≫ tensorIso isoLeft (Iso.refl X)
        ≪≫ leftUnitor X
        ≪≫ (rightUnitor X).symm }

/-- If `tensorRight X` is an equivalence, then an essential preimage of `𝟙_ C` is a
two-sided tensor inverse of `X`. -/
noncomputable def hasInverseOfTensorRightIsEquivalence {X : C}
    [(tensorRight X).IsEquivalence] : HasInverse X :=
  let X' : C := (tensorRight X).objPreimage (𝟙_ C)
  let isoRight : X' ⊗ X ≅ 𝟙_ C := (tensorRight X).objObjPreimageIso (𝟙_ C)
  { inv := X'
    isoLeft := (tensorRight X).preimageIso <|
      associator X X' X
        ≪≫ tensorIso (Iso.refl X) isoRight
        ≪≫ rightUnitor X
        ≪≫ (leftUnitor X).symm
    isoRight := isoRight }

/-- For an object `X` of a monoidal category, the following are equivalent:
1. `tensorLeft X` is an equivalence;
2. `tensorRight X` is an equivalence;
3. `X` is invertible, i.e. it has a two-sided tensor inverse. -/
@[stacks 0FFM]
theorem invertible_tfae (X : C) :
    [ (tensorLeft X).IsEquivalence,
      (tensorRight X).IsEquivalence,
      IsInvertible X ].TFAE := by
  tfae_have 1 → 3 := fun _ => ⟨hasInverseOfTensorLeftIsEquivalence⟩
  tfae_have 2 → 3 := fun _ => ⟨hasInverseOfTensorRightIsEquivalence⟩
  tfae_have 3 → 1 := fun ⟨h⟩ => h.tensorLeftEquivalence.isEquivalence_functor
  tfae_have 3 → 2 := fun ⟨h⟩ => h.tensorRightEquivalence.isEquivalence_functor
  tfae_finish

/-- If `X ≅ X'`, then an inverse of `X` is an inverse of `X'`. -/
def hasInverseOfIso {X X' : C} (e : X ≅ X') (h : HasInverse X) : HasInverse X' where
  inv := h.inv
  isoLeft := whiskerRightIso e.symm h.inv ≪≫ h.isoLeft
  isoRight := whiskerLeftIso h.inv e.symm ≪≫ h.isoRight

/-- An object that is isomorphic to an invertible object is invertible. -/
theorem isInvertible_of_iso {X X' : C} (e : X ≅ X') (h : IsInvertible X) : IsInvertible X' :=
  Nonempty.elim h fun hX ↦ ⟨hasInverseOfIso e hX⟩

end CategoryTheory.MonoidalCategory
