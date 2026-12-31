/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.CompactGenerationAdjunction

/-!
# Compact objects under an equivalence

An additive equivalence of preadditive categories preserves and reflects compact objects in
AxiomMath's sense (`CategoryTheory.IsCompactObject`, [Stacks, Tag 07LS]).

## Main results

* `CategoryTheory.Equivalence.isCompactObject_functor_obj_iff`: `K` is compact if and only if
  `e.functor.obj K` is.

## References

* [Stacks Project, Tag 07LS](https://stacks.math.columbia.edu/tag/07LS)
-/

public section

namespace CategoryTheory.Equivalence

universe w

variable {C D : Type*} [Category C] [Category D] [Preadditive C] [Preadditive D]

/-- For an additive equivalence `e : C ≌ D` of preadditive categories, an object `K` of `C` is
compact ([Stacks, Tag 07LS]) if and only if `e.functor.obj K` is.  Both directions are
AxiomMath's `isCompactObject_map_of_adjunction`: the left adjoint of a coproduct-preserving
functor preserves compact objects. -/
theorem isCompactObject_functor_obj_iff (e : C ≌ D) [e.functor.Additive] (K : C) :
    IsCompactObject.{w} (e.functor.obj K) ↔ IsCompactObject.{w} K := by
  have : e.symm.functor.Additive := e.inverse_additive
  exact ⟨fun h ↦ isCompactObject_of_iso (e.unitIso.app K)
    (isCompactObject_map_of_adjunction e.symm.toAdjunction h),
    fun h ↦ isCompactObject_map_of_adjunction e.toAdjunction h⟩

end CategoryTheory.Equivalence
