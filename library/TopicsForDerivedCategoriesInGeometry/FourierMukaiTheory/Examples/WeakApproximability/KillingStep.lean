/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Preliminaries.Categories.ObjectProperty.FiniteSums
public import TriangulatedCategories.WeakApproximability.CompactlyGeneratedTStructure
import DerivedCategoriesInGeometry.Scheme.WeakApproximability.ModuleDerivedCategory

/-!
# Examples: killing steps and finite direct sums in the derived category of a ring

In the derived category of a ring `A`, every morphism has a killing step for the module `A` in
degree zero, and the direct sum of two copies of `A` is a finite direct sum of copies of `A`.

## Main results

* `DCAG.Examples.nonempty_killStep_regularModule`: a killing step.
* `DCAG.Examples.finiteSums_biprod_regularModule`: a finite direct sum.
-/

public section

universe u

namespace DCAG.Examples

open CategoryTheory Limits
open DCAG.WeakApproximability

variable (A : Type u) [CommRing A]

/-- For the module `A` in degree zero, every morphism of the derived category of `A` has a killing
step. -/
theorem nonempty_killStep_regularModule [HasDerivedCategory.{u} (ModuleCat.{u} A)]
    {M N : DerivedCategory (ModuleCat.{u} A)} (a : M ⟶ N) :
    Nonempty (KillStep
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) a) :=
  nonempty_killStep _ a

/-- The direct sum of two copies of the module `A` is a finite direct sum of objects isomorphic to
`A`. -/
theorem finiteSums_biprod_regularModule :
    (ObjectProperty.singleton (ModuleCat.of A A)).finiteSums
      (ModuleCat.of A A ⊞ ModuleCat.of A A) :=
  .biprod _ _ (.of _ (by simp)) (.of _ (by simp))

end DCAG.Examples
