/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FiniteTypeApproximation/MapToFiniteType.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.ChowLemma

/-!
# Morphisms from a limit into a scheme of finite type over the integers

Let `T = lim T_i` be the limit of an inverse system of schemes over a directed set, with affine
transition morphisms and with every stage of finite type over the integers, and let `Y` be a
scheme of finite type over the integers.  Then every morphism `T ⟶ Y` factors through some
stage, and two morphisms out of stages that induce the same morphism on `T` already agree at
some later stage.  In other words, the canonical map
`colim Hom(T_i, Y) ⟶ Hom(lim T_i, Y)` is bijective.

## Implementation notes

Both statements are the case of a terminal base of the corresponding results of
`Mathlib.AlgebraicGeometry.AffineTransitionLimit`, namely
`AlgebraicGeometry.Scheme.exists_π_app_comp_eq_of_locallyOfFinitePresentation` and
`AlgebraicGeometry.Scheme.exists_hom_hom_comp_eq_comp_of_locallyOfFiniteType`, which together
are the implication (1) ⇒ (3) of [Stacks, Tag 01ZC].  Over a terminal base the structure
morphisms carry no information, so the hypotheses expressing that the diagram and `Y` live over
the base become automatic: the transformation to the constant diagram at the terminal scheme is
the unique one, and all the required commutativities hold by `CategoryTheory.Limits.terminal`'s
universal property.

That the stages are quasi-compact and quasi-separated as schemes, which both results require, is
not an extra assumption either: a quasi-compact scheme of finite type over the integers is
Noetherian, by `AlgebraicGeometry.isNoetherian_of_locallyOfFiniteType_terminal_from`.  The same
Noetherianness of the terminal scheme is what upgrades finite type to finite presentation, as
required by the factorization half.

## References

* [Stacks Project, Tag 01ZC](https://stacks.math.columbia.edu/tag/01ZC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The terminal scheme `Spec (ULift ℤ)` is locally Noetherian. -/
instance isLocallyNoetherian_terminal : IsLocallyNoetherian (⊤_ Scheme.{u}) := by
  let e : (⊤_ Scheme.{u}) ≅ Spec (CommRingCat.of (ULift.{u} ℤ)) :=
    (specULiftZIsTerminal.uniqueUpToIso terminalIsTerminal).symm
  have : IsNoetherianRing (ULift.{u} ℤ) := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  exact LocallyOfFiniteType.isLocallyNoetherian e.hom

end AlgebraicGeometry

end
