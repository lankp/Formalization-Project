/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import TriangulatedCategories.Generation.CompactObjects
import DerivedCategoriesInGeometry.Scheme.WeakApproximability.ModuleDerivedCategory
import TriangulatedCategories.Generation.ClassicalGenerators

/-!
# Compact generation of the derived category of a ring

The ring, as a module over itself in degree zero, singly compactly generates the derived category of
modules.  For an exact functor between such categories whose right adjoint preserves coproducts,
being an equivalence can be tested on the compact objects
(`isEquivalence_iff_isEquivalenceOn_compactObjectProperty`, [GL26, Lemma 2.5]).

## Main results

* `DCAG.Examples.singlyCompactlyGenerated_singleFunctor_regularModule`: the regular
  module `A` in degree zero singly compactly generates `D(A)`.

## References

* [GL26] Lemma 2.5.
-/

public section

universe u

namespace DCAG.Examples

open DCAG.WeakApproximability.Affine
open CategoryTheory Limits Pretriangulated

variable (A : Type u) [CommRing A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- The regular module `A` in degree zero singly compactly generates `D(A)`.  This is the hypothesis
on the categories in `isEquivalence_iff_isEquivalenceOn_compactObjectProperty` ([GL26, Lemma 2.5]).
-/
theorem singlyCompactlyGenerated_singleFunctor_regularModule :
    DCAG.CategoricalPreliminaries.SinglyCompactlyGenerated
      (DerivedCategory (ModuleCat.{u} A))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) :=
  (DCAG.CategoricalPreliminaries.singlyCompactlyGenerated_iff _).2
    ⟨isCompactAb_singleFunctor_regularModule A, isZeroDetecting_singleFunctor_regularModule A⟩

end DCAG.Examples
