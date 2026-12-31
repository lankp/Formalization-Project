/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/Separable/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.TranscendentalSeparable
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Separable field extensions

A field extension `K/k` is separably generated if it has a transcendence basis `s` such that `K` is
separable algebraic over `k(s)`; this is Mathlib's `Algebra.IsSeparablyGenerated`.

## Main definitions

* `Algebra.IsSeparableExtension`: every subextension of `K/k` that is finitely generated over `k` is
  separably generated over `k`.

## Implementation notes

Mathlib's `Algebra.IsSeparable` is separability of an algebraic extension.  "Finitely generated" is
`Algebra.EssFiniteType` (`IntermediateField.essFiniteType_iff`).

## References

* [Stacks 030O](https://stacks.math.columbia.edu/tag/030O)
-/

@[expose] public section

namespace Algebra

attribute [sga "1 II 5.6"] IsSeparablyGenerated

/-- A field extension `K/k` is *separable* if every subextension that is finitely generated over `k`
is separably generated over `k`. For algebraic extensions this is Mathlib's
`Algebra.IsSeparable`. -/
@[stacks 030O "part (2)"]
class IsSeparableExtension (k K : Type*) [Field k] [Field K] [Algebra k K] : Prop where
  /-- Every subextension of `K/k` that is finitely generated over `k` is separably generated. -/
  isSeparablyGenerated (K' : IntermediateField k K) [Algebra.EssFiniteType k K'] :
    IsSeparablyGenerated k K'

attribute [instance] IsSeparableExtension.isSeparablyGenerated

end Algebra
