/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedInGroupoids/OfPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.Categories.FiberedInGroupoidsEquiv

public import Preliminaries.Categories.FiberedInGroupoids.Split
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The category fibred in groupoids attached to a presheaf of groupoids

Let `𝒞` be a category and let `F : 𝒞ᵒᵖ ⥤ Grpd` be a presheaf of groupoids. The objects of the
category `𝒮_F` are the pairs `(U, x)` with `x` an object of `F(U)`; the morphisms `(V, y) ⟶ (U, x)`
are the pairs `(f, φ)` with `φ : y ⟶ f^* x` in `F(V)`. With the projection `(U, x) ↦ U` it is fibred
in groupoids over `𝒞`.

## Main results

* `CategoryTheory.isGroupoid_fiber_presheafOfGroupoids`: every fibre category of `𝒮_F` over `𝒞` is
  a groupoid, being equivalent to the groupoid `F(U)`;
* `CategoryTheory.isFiberedInGroupoids_presheafOfGroupoids`, Stacks 0049: `𝒮_F` is fibred in
  groupoids over `𝒞`.
-/

@[expose] public section

namespace CategoryTheory

open Opposite Pseudofunctor Pseudofunctor.CoGrothendieck

universe v₁ v₂ u₁ u₂

variable {𝒞 : Type u₁} [Category.{v₁} 𝒞] (F : 𝒞ᵒᵖ ⥤ Grpd.{v₂, u₂})

/-- The fibres of the category `𝒮_F` of a presheaf of groupoids `F` are groupoids. -/
theorem isGroupoid_fiber_presheafOfGroupoids (U : 𝒞) :
    IsGroupoid ((presheafOfGroupoids F).p.Fiber U) :=
  have : IsGroupoid ((F ⋙ Grpd.forgetToCat).toPseudofunctor'.obj ⟨op U⟩) :=
    inferInstanceAs (IsGroupoid (Grpd.forgetToCat.obj (F.obj (op U))))
  have key : IsGroupoid
      ((CoGrothendieck.forget (F ⋙ Grpd.forgetToCat).toPseudofunctor').Fiber U) :=
    isGroupoid_of_reflects_iso
      (Functor.Fiber.inducedFunctor
        (CoGrothendieck.comp_const (F ⋙ Grpd.forgetToCat).toPseudofunctor'
          U)).asEquivalence.inverse
  key

/-- The category `𝒮_F` of a presheaf of groupoids `F` is fibred in groupoids. -/
@[stacks 0049, sga "4 VI 6.1.3" "strict, groupoid fibers", sga "7 VI 1.1(a)" "groupoid-valued F"]
theorem isFiberedInGroupoids_presheafOfGroupoids :
    (presheafOfGroupoids F).p.IsFiberedInGroupoids :=
  Functor.IsFiberedInGroupoids.mk' (isGroupoid_fiber_presheafOfGroupoids F)

end CategoryTheory
