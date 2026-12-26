/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Full subcategories of full subcategories

For object properties `P` and `Q` of a category `C`, the full subcategory of
`P.FullSubcategory` on the objects satisfying `Q` is equivalent to the full subcategory of `C` on
the objects satisfying `P ⊓ Q`.

## Main definitions

* `CategoryTheory.ObjectProperty.inverseImageιEquivalence`:
  `(Q.inverseImage P.ι).FullSubcategory ≌ (P ⊓ Q).FullSubcategory`.
-/

@[expose] public section

namespace CategoryTheory.ObjectProperty

variable {C : Type*} [Category C] (P Q : ObjectProperty C)

/-- The full subcategory of `P.FullSubcategory` on the objects satisfying `Q` is the full
subcategory of `C` on the objects satisfying `P ⊓ Q`; both functors are the identity on underlying
objects and morphisms. -/
@[simps]
def inverseImageιEquivalence :
    (Q.inverseImage P.ι).FullSubcategory ≌ (P ⊓ Q).FullSubcategory where
  functor := (P ⊓ Q).lift ((Q.inverseImage P.ι).ι ⋙ P.ι) fun K ↦ ⟨K.obj.2, K.2⟩
  inverse := (Q.inverseImage P.ι).lift (P.lift (P ⊓ Q).ι fun K ↦ K.2.1) fun K ↦ K.2.2
  unitIso := Iso.refl _
  counitIso := Iso.refl _

end CategoryTheory.ObjectProperty
