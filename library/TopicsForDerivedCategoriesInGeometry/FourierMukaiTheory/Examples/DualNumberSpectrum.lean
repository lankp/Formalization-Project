/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Preliminaries.CommutativeAlgebra.TrivSqZeroExt

/-!
# The spectrum of the dual numbers over a field

For a field `k` the scheme `Spec k[ε]`, with `ε² = 0`, is finite over `Spec k`.

## Main definitions

* `DCAG.Examples.dualNumberHom`: the structure morphism `Spec k[ε] ⟶ Spec k`.
* `DCAG.Examples.dualNumberPoint`: the closed point of `Spec k[ε]`.

## Main results

* `DCAG.Examples.instIsFiniteDualNumberHom`: the structure morphism is finite.

## Tags

dual numbers, finite morphism
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory
open scoped DualNumber

universe u

namespace DCAG.Examples

/-- The structure morphism `Spec k[ε] ⟶ Spec k`.  An abbreviation, so that the properties of a
morphism of spectra, among them properness, apply. -/
abbrev dualNumberHom (k : Type u) [Field k] : Spec (.of k[ε]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[ε]))

/-- The scheme `Spec k[ε]` is finite over `k`, hence proper. -/
instance instIsFiniteDualNumberHom (k : Type u) [Field k] : IsFinite (dualNumberHom k) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

/-- The closed point of `Spec k[ε]`, as a rational point over `k`. -/
def dualNumberPoint (k : Type u) [Field k] :
    𝟙_ (Over (Spec (.of k))) ⟶ Over.mk (dualNumberHom k) :=
  Over.homMk (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) (by
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    rfl)

/-- The morphism of schemes of the closed point of `Spec k[ε]` is the spectrum of `k[ε] ⟶ k`, `ε ↦
0`. -/
@[simp]
theorem dualNumberPoint_left (k : Type u) [Field k] : (dualNumberPoint k).left =
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom) := rfl

end DCAG.Examples
