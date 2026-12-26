/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.LeraySectionsCollapse.OverField

/-!
# Additivity of the right derived functors

The functors $R^nF$ which the right derived functor of an additive functor $F$ on the bounded below
derived category defines are additive.

## Main results

* `instAdditiveRightDerivedPlus`: $R^nF$ is additive for $F$ additive.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {C D : Type*} [Category C] [Abelian C] [EnoughInjectives C] [HasDerivedCategory C]
  [Category D] [Abelian D] [HasDerivedCategory D]

/-- The functor $R^nF$ is additive. -/
instance instAdditiveRightDerivedPlus (F : C ⥤ D) [F.Additive] (n : ℤ) :
    (F.rightDerivedPlus n).Additive :=
  inferInstanceAs (DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D n).Additive

end CategoryTheory.Functor
