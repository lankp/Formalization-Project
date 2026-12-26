/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.TrivSqZeroExt.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

/-!
# The spectrum of the dual numbers over a field

For a field `k` the scheme `Spec k[ε]`, with `ε² = 0`, is finite over `Spec k`.

## Main definitions

* `FourierMukai.Examples.dualNumberHom`: the structure morphism `Spec k[ε] ⟶ Spec k`.

## Main results

* `FourierMukai.Examples.instIsFiniteDualNumberHom`: the structure morphism is finite.

## Tags

dual numbers, finite morphism
-/

@[expose] public noncomputable section

open AlgebraicGeometry
open scoped DualNumber

universe u

namespace FourierMukai.Examples

/-- The structure morphism `Spec k[ε] ⟶ Spec k`.  An abbreviation, so that the properties of a
morphism of spectra, among them properness, apply. -/
abbrev dualNumberHom (k : Type u) [Field k] : Spec (.of k[ε]) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k k[ε]))

/-- The scheme `Spec k[ε]` is finite over `k`, hence proper. -/
instance instIsFiniteDualNumberHom (k : Type u) [Field k] : IsFinite (dualNumberHom k) :=
  (IsFinite.SpecMap_iff _).2 (RingHom.finite_algebraMap.2 inferInstance)

end FourierMukai.Examples
