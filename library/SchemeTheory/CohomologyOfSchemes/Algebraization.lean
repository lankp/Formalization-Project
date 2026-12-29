/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Algebraization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint

/-!
# Adic thickenings and adic base change

Let `A` be a ring and `I ⊆ A` an ideal. The positive-order infinitesimal thickenings
attached to `I` are the affine schemes `Spec (A / I ^ (n + 1))`, which sit inside one
another along the canonical surjections `A / I ^ (n + 2) → A / I ^ (n + 1)` and map to
`Spec A`. Base changing a scheme over `Spec A` along these thickenings produces the
system of adic reductions of that scheme, and base changing a morphism over `Spec A`
produces a compatible system of morphisms between the reductions.

Positive powers are indexed by natural numbers starting with `I ^ (n + 1)`, and
compatibility is expressed with the canonical maps from the reduction modulo `I ^ (n + 1)`
to that modulo `I ^ (n + 2)`.

## Main definitions

* `AlgebraicGeometry.adicThickening`: `Spec (A / I ^ (n + 1))`, with structure morphism
  `AlgebraicGeometry.adicThickeningι` to `Spec A` and the closed immersion
  `AlgebraicGeometry.adicThickeningSucc` into the next thickening.

## References

* [Stacks Project, Tag 0A42](https://stacks.math.columbia.edu/tag/0A42)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

/-- The `n`-th positive-order infinitesimal thickening associated to `I`; its ring is
`A / I ^ (n + 1)`. -/
public abbrev adicThickening (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    Scheme.{u} := Spec (.of (A ⧸ I ^ (n + 1)))

/-- The structure morphism from an adic thickening to `Spec A`. -/
public def adicThickeningι (A : Type u) [CommRing A] (I : Ideal A) (n : ℕ) :
    adicThickening A I n ⟶ Spec (.of A) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))

end AlgebraicGeometry

end
