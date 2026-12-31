/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Functor
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.Categories.Monoidal.InternalHomUnitHomothety

/-!
# The unit of a monoidal adjunction at the tensor unit

Let `L ⊣ R` be an adjunction of monoidal categories with `L` monoidal.  Then `R (L 𝟙)` is a monoid
object whose unit is, up to an isomorphism, the unit of the adjunction at `𝟙`.

## Main results

* `CategoryTheory.MonObj.isIso_one_of_iso`: the unit of a monoid object that is isomorphic to the
  tensor unit is an isomorphism.
* `CategoryTheory.Adjunction.isIso_unit_app_tensorUnit_of_iso`: if `R (L 𝟙)` is isomorphic to `𝟙`,
  the unit of the adjunction is an isomorphism at `𝟙`.
-/

public section

open CategoryTheory MonoidalCategory MonObj

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [MonoidalCategory C] [MonoidalCategory D]

/-- The unit of a monoid object that is isomorphic to the tensor unit, as an object, is an
isomorphism. -/
theorem MonObj.isIso_one_of_iso (A : C) [MonObj A] (e : A ≅ 𝟙_ C) : IsIso η[A] :=
  MonoidalCategory.isIso_unit_of_iso_tensorUnit η μ (MonObj.one_mul A) e

/-- Let `L` be a monoidal functor with a right adjoint `R`.  If `R (L 𝟙)` is isomorphic to `𝟙`, by
any isomorphism, then the unit of the adjunction is an isomorphism at `𝟙`. -/
theorem Adjunction.isIso_unit_app_tensorUnit_of_iso {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    [L.Monoidal] (e : R.obj (L.obj (𝟙_ C)) ≅ 𝟙_ C) : IsIso (adj.unit.app (𝟙_ C)) := by
  let := adj.rightAdjointLaxMonoidal
  let : MonObj (R.obj (𝟙_ D)) := R.monObjObj (𝟙_ D)
  have h := MonObj.isIso_one_of_iso (R.obj (𝟙_ D)) (R.mapIso (Functor.Monoidal.εIso L) ≪≫ e)
  have h' : η[R.obj (𝟙_ D)] = adj.unit.app (𝟙_ C) ≫ R.map (Functor.OplaxMonoidal.η L) := by
    simp [Functor.obj.η_def, Adjunction.rightAdjointLaxMonoidal_ε, Adjunction.homEquiv_unit]
  rw [h'] at h
  exact IsIso.of_isIso_comp_right _ (R.map (Functor.OplaxMonoidal.η L))

end CategoryTheory
