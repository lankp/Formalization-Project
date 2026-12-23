/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive functors and finite direct sums

Mathlib's `CategoryTheory.Functor.preservesFiniteBiproductsOfAdditive` is about index sets in the
lowest universe; here the finite index set is in any universe.

## Main results

* `CategoryTheory.Functor.preservesBiproductsOfShape_of_additive`: an additive functor preserves
  finite direct sums.
-/

universe w v v' u u'

namespace CategoryTheory

open Limits

/-- An additive functor preserves the direct sums over a finite index set in any universe. -/
theorem Functor.preservesBiproductsOfShape_of_additive {C : Type u} [Category.{v} C]
    [Preadditive C] {D : Type u'} [Category.{v'} D] [Preadditive D] (F : C ⥤ D) [F.Additive]
    (ι : Type w) [Finite ι] : PreservesBiproductsOfShape ι F where
  preserves {f} :=
    { preserves := fun {b} hb ↦ by
        cases nonempty_fintype ι
        exact ⟨isBilimitOfTotal _ <|
          (Finset.sum_congr rfl fun j _ ↦ (F.map_comp (b.π j) (b.ι j)).symm).trans
            ((F.map_sum _ _).symm.trans
              ((congrArg F.map (IsBilimit.total hb)).trans (F.map_id _)))⟩ }

end CategoryTheory
