/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalSpace/EtaleCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Preliminaries.Categories.Pullback
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.CategoryTheory.Yoneda
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.SitesAndSheaves.Density
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.ShrinkYoneda
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Étale coverings by formal algebraic spaces

Let `S` be a scheme contained in a big fppf site `B`, and let `{Xᵢ ⟶ X}` be a family of maps
of fppf sheaves on the big fppf site of `S` with each `Xᵢ` a formal algebraic space over `S`,
each map representable by algebraic spaces and étale, and `∐ Xᵢ ⟶ X` a surjection of sheaves.
**Stacks 0AJ1** says that `X` is then a formal algebraic space over `S`.

## Implementation notes

The set-theoretic condition of Stacks 0AIS is a hypothesis rather than a conclusion: the
source imposes it on `X` as part of the definition of a formal algebraic space, and it does
not follow from the corresponding conditions on the members of the covering family.

The atlas of `X` is assembled from the atlases of the `Xᵢ`: an affine formal algebraic space
`Y` over some `Xᵢ` maps to `X` by composition, and the composite is again representable by
algebraic spaces (Stacks 0APY) and étale. Étaleness of the composite is the only real work.
It is obtained by base changing to a scheme-valued point `ξ` of `X`, choosing a surjective
étale chart `q` of the resulting algebraic space, and descending étaleness along that chart:
over the chart the base change of `Y ⟶ Xᵢ` is étale by hypothesis, and étaleness of a morphism
of schemes descends along a surjective étale morphism (Stacks 02KM). Surjectivity of the
assembled atlas is epimorphy of the induced map from the coproduct, which follows from
epimorphy of the two stages.

Étaleness of the charts is recorded by the universe-independent notions of
`StacksFrontier.AlgebraicGeometry.Spaces.LargeValued`, since the sheaves carrying formal
algebraic spaces take values in `Type (u + 1)`.

## References

* [Stacks Project, Tag 0AJ1](https://stacks.math.columbia.edu/tag/0AJ1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.FormalSpace

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Étale morphisms of schemes are stable under base change along a morphism of the big fppf
site of `S`, since that site's structure functor to schemes preserves fibre products. -/
public instance inverseImage_etale_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  ⟨fun hs hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Etale.{u}) (hs.map (BigFppfOver.toScheme B S hS)) hg⟩

/-- Surjective morphisms of schemes are stable under base change along a morphism of the big
fppf site of `S`. -/
public instance inverseImage_surjective_isStableUnderBaseChange :
    (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderBaseChange :=
  ⟨fun hs hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (P := @Surjective.{u}) (hs.map (BigFppfOver.toScheme B S hS)) hg⟩

end AlgebraicGeometry.FormalSpace

end
