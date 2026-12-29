/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/ProperComplementExtension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.RingHomProperties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.MorphismsOfSchemes.ProperCoproduct

/-!
# Making a proper morphism surjective by glueing on the complement

A morphism `π₀ : V₀ ⟶ U` which is proper and whose image contains an open `O ⊆ U` is made
*surjective* by adding to `V₀` a closed subscheme of `U` supported on the complement of `O`:
the resulting morphism out of the binary coproduct is still proper, is surjective, and its
part over `O` is unchanged.

This is the last step of stage 1 of the proof of Stacks 0DBF part (2) — "and glueing on a
closed subscheme structure on `U ∖ U_i` makes it surjective" — and it is the only part of that
stage which needs no input from Chow's lemma. See
`StacksFrontier.AlgebraicGeometry.Topologies.Ph.StandardRefinementFibreProduct` for the hypothesis
these results are built to discharge.

## Main results

* `AlgebraicGeometry.isProper_coprodDesc`: a *binary* coproduct of proper morphisms with a
  common target is proper. The finite-coproduct statement is
  `AlgebraicGeometry.isProper_sigmaDesc`; the binary one is not an instance of it on the nose,
  because the binary and the indexed coproduct of two schemes are two different colimits of
  one and the same functor.

## Implementation notes

`AlgebraicGeometry.coprodIsoSigma` identifies `X ⨿ Y` with the coproduct of the family
`ULift WalkingPair → Scheme` taking the two values `X` and `Y`, and that index type is finite,
so `AlgebraicGeometry.isProper_sigmaDesc` applies to it. Only the two component equations
`AlgebraicGeometry.ι_left_coprodIsoSigma_inv` and
`AlgebraicGeometry.ι_right_coprodIsoSigma_inv` are needed to transport the statement across.

## References

* [Stacks Project, Tag 0DBF](https://stacks.math.columbia.edu/tag/0DBF)
* [Stacks Project, Tag 01W6](https://stacks.math.columbia.edu/tag/01W6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe w v u

namespace AlgebraicGeometry

section Coprod

variable {T X Y : Scheme.{u}} (a : X ⟶ T) (b : Y ⟶ T)

/-- The two morphisms `a : X ⟶ T` and `b : Y ⟶ T` as a family indexed by the two-element type
`ULift WalkingPair` over which `AlgebraicGeometry.coprodIsoSigma` presents `X ⨿ Y`. -/
abbrev coprodDescFamily :
    ∀ i : ULift.{u} WalkingPair, (WalkingPair.casesOn i.down X Y : Scheme.{u}) ⟶ T :=
  fun i => i.down.casesOn a b

/-- A morphism out of a binary coproduct, read through `AlgebraicGeometry.coprodIsoSigma` as a
morphism out of the coproduct of a two-element family. -/
theorem coprodIsoSigma_inv_comp_coprodDesc :
    (coprodIsoSigma X Y).inv ≫ coprod.desc a b = Sigma.desc (coprodDescFamily a b) := by
  refine Sigma.hom_ext _ _ fun i => ?_
  obtain ⟨i⟩ := i
  rw [← Category.assoc]
  cases i
  · rw [ι_left_coprodIsoSigma_inv, coprod.inl_desc, Sigma.ι_comp_desc]
  · rw [ι_right_coprodIsoSigma_inv, coprod.inr_desc, Sigma.ι_comp_desc]

/-- A property holding for `a` and `b` holds for every member of `coprodDescFamily a b`. -/
private theorem prop_coprodDescFamily (P : MorphismProperty Scheme.{u}) (ha : P a) (hb : P b)
    (i : ULift.{u} WalkingPair) : P (coprodDescFamily a b i) := by
  obtain ⟨i⟩ := i
  cases i
  exacts [ha, hb]

/-- **A binary coproduct of proper morphisms with a common target is proper.** -/
theorem isProper_coprodDesc [IsProper a] [IsProper b] : IsProper (coprod.desc a b) := by
  have h := prop_coprodDescFamily a b (P := @IsProper) inferInstance inferInstance
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsProper (coprodIsoSigma X Y).inv,
    coprodIsoSigma_inv_comp_coprodDesc]
  exact isProper_sigmaDesc _

end Coprod

end AlgebraicGeometry

end
