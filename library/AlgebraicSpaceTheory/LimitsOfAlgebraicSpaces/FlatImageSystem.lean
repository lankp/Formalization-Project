/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FlatImageSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticDensity.Density
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IdentityMorphismProperties
public import SchemeTheory.Divisors.NormInvertible.Recognition

/-!
# Isomorphisms of algebraic spaces are flat

An isomorphism of algebraic spaces over `S` is flat, in the sense of the charts.  It is used where a
descended morphism is compared with its limit.

## Main results

* `AlgebraicGeometry.Space.isFlat_of_isIso`: an isomorphism of algebraic spaces over `S` is flat.

## References

* [Stacks Project, Tag 0CPC](https://stacks.math.columbia.edu/tag/0CPC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-! ### Flatness and finite presentation of isomorphisms -/

/-- An isomorphism of algebraic spaces over `S` is flat. -/
theorem isFlat_of_isIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G) [IsIso e]
    (algG : IsAlgebraicSpace B S hS G) : IsFlat B S hS e :=
  isFlat_of_isPullback_of_isAlgebraicSpace B S hS
    (IsPullback.of_horiz_isIso (fst := e) (snd := e) (f := 𝟙 G) (g := 𝟙 G) ⟨by simp⟩)
    algG algG (isFlat_id B S hS algG)

end AlgebraicGeometry.Space

end
