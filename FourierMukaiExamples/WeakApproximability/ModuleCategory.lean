/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Affine.ModuleWeakApproximability

/-!
# Compact generation of the derived category of a ring

The ring, as a module over itself in degree zero, singly compactly generates the derived category of
modules; this is the hypothesis of [GL26, Lemma 2.5].

## Main results

* `FourierMukai.Examples.singlyCompactlyGenerated_singleFunctor_regularModule`: non-vacuity of the
  hypothesis of [GL26] Lemma 2.5 (`lem:equivalence_or_fully_faithful_via_compacts`): the regular
  module `A` in degree zero singly compactly generates `D(A)`.

## References

* [GL26] Lemma 2.5.
-/

universe u

namespace FourierMukai.Examples

open FourierMukai.WeakApproximability.Affine
open FourierMukai.PreferredEquivalence
open CategoryTheory Limits Pretriangulated

variable (A : Type u) [CommRing A] [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- Non-vacuity of the hypothesis of [GL26] **Lemma 2.5**
(`lem:equivalence_or_fully_faithful_via_compacts`): the regular module `A` in degree zero singly
compactly generates `D(A)`. -/
theorem singlyCompactlyGenerated_singleFunctor_regularModule :
    FourierMukai.CategoricalPreliminaries.SinglyCompactlyGenerated
      (DerivedCategory (ModuleCat.{u} A))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) :=
  (FourierMukai.CategoricalPreliminaries.singlyCompactlyGenerated_iff _).2
    ⟨isCompactAb_singleFunctor_regularModule A, isZeroDetecting_singleFunctor_regularModule A⟩

end FourierMukai.Examples
