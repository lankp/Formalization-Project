/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Affine/FiberMaximalSpectrum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Affine.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Localization.Integral

/-!
# The fibre of an integral morphism and the maximal spectrum of the pushforward stalk

For an integral morphism of schemes `f : X ⟶ Y` and a point `y : Y`, this file identifies the
set-theoretic fibre `f ⁻¹' {y}` with the *maximal* spectrum of the stalk `(f_* 𝒪_X)_y`,
compatibly with residue fields: the residue field of a point of the fibre is the quotient of
`(f_* 𝒪_X)_y` by the corresponding maximal ideal.

The companion file `library/SchemeTheory/MorphismsOfSchemes/Affine/Fiber.lean` describes the
fibre of a general *affine* morphism as `Spec (κ(y) ⊗_{𝒪_{Y,y}} (f_* 𝒪_X)_y)`.  Integrality
sharpens that description twice over: the primes of the fibre ring are all maximal, and the
residue field at such a point needs no further localization.  Both sharpenings come from the
same source, namely that `(f_* 𝒪_X)_y` is integral over the local ring `𝒪_{Y,y}`, so a prime
of `(f_* 𝒪_X)_y` is maximal exactly when it lies over the maximal ideal.

The route taken here is direct and does not pass through the tensor-product description.  The
bijection is given by sending a point `x` of the fibre to the kernel of the evaluation map
`(f_* 𝒪_X)_y ⟶ κ(x)`; everything else is then forced, because that kernel determines (and is
determined by) the prime of `Γ(X, f⁻¹V)` cut out by `x`, for `V` an affine open neighbourhood
of `y`.  Surjectivity of the evaluation map — which is what makes the residue field a *quotient*
rather than a localization of a quotient — is where maximality of the kernel is used.

## Implementation notes

`fiberResidue` is stated at `f x` for a point `x : X`, which is the form in which it is proved
about; `fiberResidueOfEq` is the form in which it is used, where the base point `y : Y` is
fixed and the fibre is the subtype `{x : X // f x = y}`.  The transport between the two is by
`eqToHom`, and every lemma about `fiberResidueOfEq` is proved by substituting the equality
away, so no transport survives in a proof.

The three auxiliary lemmas about `IsAffineOpen.primeIdealOf` (that the maximal ideal of the
stalk pulls back to it along the germ map, and that it is injective and surjective) are
general facts about affine opens with no bearing on integrality; they are stated here because
Mathlib has `IsAffineOpen.fromSpec_primeIdealOf` but neither direction of the bijection.

This module carries no Stacks tag.  The statement it proves is the fibre description used by
the Stacks Project inside the proof of Tag 0C3B, and it is the set-level content of the
normalization fibre, but it is not itself a numbered Stacks result and no tag was invented
for it.

## References

* [Stacks Project, Tag 01WG](https://stacks.math.columbia.edu/tag/01WG), integral morphisms.
* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B), the stalk of the
  pushforward along a normalization, which is the intended consumer.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory TopologicalSpace IsLocalRing

namespace AlgebraicGeometry

/-- A point of an affine open is determined by the prime ideal of the sections it cuts out. -/
lemma IsAffineOpen.primeIdealOf_injective {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U) :
    Function.Injective hU.primeIdealOf := fun z z' h ↦
  Subtype.ext (((hU.fromSpec_primeIdealOf z).symm.trans (congrArg hU.fromSpec h)).trans
    (hU.fromSpec_primeIdealOf z'))

/-- Every prime ideal of the sections over an affine open is cut out by a point of it. -/
lemma IsAffineOpen.primeIdealOf_surjective {Z : Scheme.{u}} {U : Z.Opens} (hU : IsAffineOpen U) :
    Function.Surjective hU.primeIdealOf :=
  (Scheme.homeoOfIso hU.isoSpec).surjective

end AlgebraicGeometry

end
