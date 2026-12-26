/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# The lift of a functor to a full subcategory

If a functor `F : C ⥤ D` takes its values in the objects with the property `P`, the composite of
its lift `P.lift F hF : C ⥤ P.FullSubcategory` with the inclusion `P.ι` is `F`.  The components of
the isomorphism `P.liftCompιIso F hF` that says so are identities.

## Main results

* `CategoryTheory.ObjectProperty.liftCompιIso_hom_app`
* `CategoryTheory.ObjectProperty.liftCompιIso_inv_app`

## Tags

full subcategory, object property
-/

public section

namespace CategoryTheory.ObjectProperty

variable {C D : Type*} [Category* C] [Category* D] (P : ObjectProperty D) (F : C ⥤ D)
  (hF : ∀ X, P (F.obj X))

/-- The isomorphism `P.lift F hF ⋙ P.ι ≅ F` is the identity on each object. -/
@[simp]
theorem liftCompιIso_hom_app (X : C) : (P.liftCompιIso F hF).hom.app X = 𝟙 (F.obj X) :=
  rfl

/-- The isomorphism `F ≅ P.lift F hF ⋙ P.ι` is the identity on each object. -/
@[simp]
theorem liftCompιIso_inv_app (X : C) : (P.liftCompιIso F hF).inv.app X = 𝟙 (F.obj X) :=
  rfl

end CategoryTheory.ObjectProperty
