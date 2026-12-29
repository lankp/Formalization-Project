/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Types.Limits

/-!
# Products of two functors to the category of types

Two functors `F G : C ⥤ Type u` have a product.  Mathlib derives this from the limits of `Type u`;
the instance here shortens the search, which is long for presheaves on a small étale site.

## Main results

* `CategoryTheory.Functor.instHasLimitPairType`: the product of `F` and `G` exists.

## Tags

functor category, presheaf, binary product
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

/-- Two functors to the category of types have a product.  This instance shortens a search. -/
instance instHasLimitPairType {C : Type*} [Category* C] (F G : C ⥤ Type u) :
    HasLimit (pair F G) :=
  have : HasBinaryProducts (C ⥤ Type u) := inferInstance
  inferInstance

end CategoryTheory.Functor
