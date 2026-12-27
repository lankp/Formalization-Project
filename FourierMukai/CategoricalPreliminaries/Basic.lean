/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Defs

/-!
# Characterizing lemmas for restrictions of functors

Lemmas on the definitions of `FourierMukai/CategoricalPreliminaries/Defs.lean`: the conditions that
a functor restricts to an equivalence, or to a fully faithful functor, between two properties of
objects.  Other files use them, and not the bodies of the definitions.
-/

@[expose] public section

namespace FourierMukai.CategoricalPreliminaries

open CategoryTheory

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

/-- `F` restricts to an equivalence `P → Q` if and only if it maps `P` into `Q` and the induced
functor `P ⥤ Q` is an equivalence. -/
theorem isEquivalenceOn_iff_exists {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    IsEquivalenceOn P Q F ↔ ∃ h : ∀ X, P X → Q (F.obj X),
      (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).IsEquivalence :=
  .rfl

/-- If `F` restricts to an equivalence `P → Q`, then it maps `P` into `Q`. -/
theorem IsEquivalenceOn.prop_obj {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D}
    (h : IsEquivalenceOn P Q F) : ∀ X, P X → Q (F.obj X) :=
  (isEquivalenceOn_iff_exists.1 h).choose

/-- `F` restricts to a fully faithful functor `P → Q` if and only if it maps `P` into `Q` and the
induced functor `P ⥤ Q` is fully faithful. -/
theorem fullyFaithfulOn_iff_exists {P : ObjectProperty C} {Q : ObjectProperty D} {F : C ⥤ D} :
    FullyFaithfulOn P Q F ↔ ∃ h : ∀ X, P X → Q (F.obj X),
      (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).Full ∧
        (Q.lift (P.ι ⋙ F) fun X ↦ h X.obj X.property).Faithful :=
  Iff.rfl

/-- For the value `false` of the parameter, `FFOrEquivOn` says that `F` restricts to a fully
faithful functor from `P` to `Q`. -/
@[simp] theorem fFOrEquivOn_false (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) :
    FFOrEquivOn false P Q F = FullyFaithfulOn P Q F := rfl

/-- For the value `true` of the parameter, `FFOrEquivOn` says that `F` restricts to an equivalence
from `P` to `Q`. -/
@[simp] theorem fFOrEquivOn_true (P : ObjectProperty C) (Q : ObjectProperty D) (F : C ⥤ D) :
    FFOrEquivOn true P Q F = IsEquivalenceOn P Q F := rfl

end FourierMukai.CategoricalPreliminaries
