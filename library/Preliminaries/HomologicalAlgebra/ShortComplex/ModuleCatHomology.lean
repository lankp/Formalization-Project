/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.RingTheory.Ideal.Maps

/-!
# The annihilator of the homology of a short complex of modules

## Main results

* `CategoryTheory.ShortComplex.annihilator_X₂_le_annihilator_homology`: the homology is
  annihilated by the annihilator of the middle term.

## Tags

short complex, homology, annihilator
-/

public section

universe v u

namespace CategoryTheory.ShortComplex

variable {R : Type u} [CommRing R] (S : ShortComplex (ModuleCat.{v} R))

/-- The homology of a short complex of modules is annihilated by the annihilator of the middle
term. -/
theorem annihilator_X₂_le_annihilator_homology :
    Module.annihilator R S.X₂ ≤ Module.annihilator R S.homology :=
  ((LinearMap.annihilator_le_of_injective _ (LinearMap.ker S.g.hom).injective_subtype).trans
    (LinearMap.annihilator_le_of_surjective _
      (LinearMap.range S.moduleCatToCycles).mkQ_surjective)).trans
    S.moduleCatHomologyIso.toLinearEquiv.annihilator_eq.ge

end CategoryTheory.ShortComplex
