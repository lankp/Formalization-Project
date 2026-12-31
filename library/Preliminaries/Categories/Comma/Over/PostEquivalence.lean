/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Functors that induce equivalences of slices

For an object `W` a functor `F : C ⥤ D` induces a functor `Over.post F : C/W ⥤ D/F(W)`. It is an
equivalence for `F = Over.forget U`, and for a composite if it is one for both functors.

## Main results

* `CategoryTheory.Over.isEquivalence_post_forget`, `CategoryTheory.Over.isEquivalence_post_comp`.
-/

@[expose] public section

namespace CategoryTheory.Over

variable {C D E : Type*} [Category* C] [Category* D] [Category* E]

/-- The slice of `C/U` over `W` is equivalent to the slice of `C` over the source of `W`. -/
instance isEquivalence_post_forget (U : C) (W : Over U) :
    (Over.post (X := W) (Over.forget U)).IsEquivalence :=
  have : W.iteratedSliceForward.IsEquivalence := W.iteratedSliceEquiv.isEquivalence_functor
  Functor.isEquivalence_of_iso (iteratedSliceForwardIsoPost U W).symm

/-- A composite of functors that induce equivalences of slices induces equivalences of slices. -/
instance isEquivalence_post_comp (F : C ⥤ D) (G : D ⥤ E) (W : C)
    [(Over.post (X := W) F).IsEquivalence] [(Over.post (X := F.obj W) G).IsEquivalence] :
    (Over.post (X := W) (F ⋙ G)).IsEquivalence :=
  Functor.isEquivalence_of_iso (Over.postComp (X := W) F G).symm

end CategoryTheory.Over

end
