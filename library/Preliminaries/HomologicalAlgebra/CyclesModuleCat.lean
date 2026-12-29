/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# The cycles of a complex of modules

## Main results

* `HomologicalComplex.iCycles_injective`: the map from the cycles of degree $i$ of a complex of
  modules to its term of degree $i$ is injective.

## Tags

homological complex, cycle, module
-/

public section

open CategoryTheory

namespace HomologicalComplex

universe v u

/-- The map from the cycles of degree `i` of a complex of modules to its term of degree `i` is
injective. -/
theorem iCycles_injective {R : Type u} [Ring R] {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (i : ι) : Function.Injective (K.iCycles i) :=
  (ModuleCat.mono_iff_injective _).1 inferInstance

end HomologicalComplex
