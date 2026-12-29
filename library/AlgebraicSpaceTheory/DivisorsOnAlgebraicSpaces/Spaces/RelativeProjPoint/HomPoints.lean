/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeProjPoint/HomPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjPoint.AlgebraHom
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeProjHomBaseChange
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymHom

/-!
# A map of graded algebras on an algebraic space, over the scheme points of the base

In Situation 0849 let `ψ : 𝒜₁ ⟶ 𝒜₂` be a map of quasi-coherent graded `𝒪_X`-algebras, and let
`P = Proj_X(𝒜₁)` and `Q = Proj_X(𝒜₂)` be the relative Projs of Stacks 084C, presented through
their base changes to the scheme points of `X` by the second assertion of Stacks 084B
(`AlgebraicGeometry.Space.RelativeProjSituation.relativeProjPoints`).

The restrictions `f^*ψ : f^*𝒜₁ ⟶ f^*𝒜₂` of `ψ` to the scheme points `f : T ⟶ X`
(`AlgebraicGeometry.Space.RelativeProjSituation.restrictHom`) commute with the identifications
`(f ∘ τ)^*𝒜ᵢ ≅ τ^*(f^*𝒜ᵢ)` of the restriction data of Stacks 084A of the two situations
(`AlgebraicGeometry.Space.RelativeProjSituation.restrictHom_comp_restrict_app`). So the family
`T, f ↦ f^*ψ` is a map of graded algebras over the scheme points of the base in the sense of
`AlgebraicGeometry.Space.RelativeProjHomPoints`, whose two compatibility conditions —
that the open `U(f^*ψ)` and the morphism `r_{f^*ψ}` of Tag 07ZG are compatible with base change in
the test object — are proved by
`AlgebraicGeometry.Space.GradedAlgebraRestriction.homPoints` from the canonicity of the
identifications of Stacks 084B. This is `AlgebraicGeometry.Space.RelativeProjSituation.homPoints`:
the data of Tag 085F attached to `ψ` itself, with nothing assumed.

The construction carries a composite to the composite
(`AlgebraicGeometry.Space.RelativeProjSituation.homPoints_comp`).

## Implementation notes

The commutation `restrictHom_comp_restrict_app` is the inverted form of
`AlgebraicGeometry.Space.pointComparison_comp_pointAlgebraHom_app`. The restriction data of the
two situations unfold to inverses of the comparisons `AlgebraicGeometry.Space.pointComparison`
of the two shrunk situations, each spelled through its own situation; the proof first rewrites
each side, by lemmas stated in exactly the spelling the restriction data produce, into the spelling
of `pointComparison_comp_pointAlgebraHom_app`, and only then compares, so that no definitional
unfolding across the two spellings is asked of the elaborator.

## References

* [Stacks Project, Tag 0849](https://stacks.math.columbia.edu/tag/0849)
* [Stacks Project, Tag 084A](https://stacks.math.columbia.edu/tag/084A)
* [Stacks Project, Tag 084B](https://stacks.math.columbia.edu/tag/084B)
* [Stacks Project, Tag 085F](https://stacks.math.columbia.edu/tag/085F)
* [Stacks Project, Tag 07ZG](https://stacks.math.columbia.edu/tag/07ZG)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.AlgebraicGeometry.RelativeProjMapDomain
open DCAG.AlgebraicGeometry.RelativeProjQcohSheaf (ringedSpaceHom)

universe u m

namespace AlgebraicGeometry.Space.RelativeProjSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-! ### The restrictions of a map commute with the restriction data -/

section Map

variable {𝒜₁ 𝒜₂ : SheafOfModules.GradedAlgebra.{u, m, u, u + 1} (structureRingSheaf B S hS X)}
  (h₁c : ∀ (i j : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : (𝒜₁.piece i).val.obj U)
    (b : (𝒜₁.piece j).val.obj U), HEq ((𝒜₁.mul i j).app U a b) ((𝒜₁.mul j i).app U b a))
  (h₁n : ∀ n : ℤ, n < 0 → Limits.IsZero (𝒜₁.piece n))
  (h₁q : ∀ n : ℤ, (𝒜₁.piece n).IsQuasicoherentOnSite)
  (h₁k : ∀ (n : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ),
    HasCardinalLT ↥((𝒜₁.piece n).val.obj U) B.cutoff)
  (h₂c : ∀ (i j : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ) (a : (𝒜₂.piece i).val.obj U)
    (b : (𝒜₂.piece j).val.obj U), HEq ((𝒜₂.mul i j).app U a b) ((𝒜₂.mul j i).app U b a))
  (h₂n : ∀ n : ℤ, n < 0 → Limits.IsZero (𝒜₂.piece n))
  (h₂q : ∀ n : ℤ, (𝒜₂.piece n).IsQuasicoherentOnSite)
  (h₂k : ∀ (n : ℤ) (U : (SmallEtale B S hS X.1)ᵒᵖ),
    HasCardinalLT ↥((𝒜₂.piece n).val.obj U) B.cutoff)
  (ψ : SheafOfModules.GradedAlgebra.UnitalHom 𝒜₁ 𝒜₂)

local notation "Φ" => shrinkMap h₁c h₁n h₁q h₁k h₂c h₂n h₂q h₂k ψ
local notation "α" => restrictHom h₁c h₁n h₁q h₁k h₂c h₂n h₂q h₂k ψ

end Map

end AlgebraicGeometry.Space.RelativeProjSituation

end
