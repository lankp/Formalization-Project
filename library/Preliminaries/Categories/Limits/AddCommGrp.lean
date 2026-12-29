/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.Grp.Limits

/-!
# The forgetful functor of abelian groups and limits

The forgetful functor from abelian groups to types preserves the limit of each diagram.  Mathlib
derives this from the preservation of all limits; the instance here shortens the search, which is
long for the diagrams of a sheaf on a small étale site.

## Main results

* `CategoryTheory.Functor.instPreservesLimitForgetAddCommGrpCat`: the forgetful functor preserves
  the limit of `K`.

## Tags

abelian group, forgetful functor, limit
-/

public section

universe w

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

/-- The forgetful functor of abelian groups preserves the limit of a diagram.  This instance
shortens a search. -/
instance instPreservesLimitForgetAddCommGrpCat {J : Type*} [Category* J]
    (K : J ⥤ AddCommGrpCat.{w}) :
    PreservesLimit K (forget AddCommGrpCat.{w}) :=
  inferInstance

end CategoryTheory.Functor
