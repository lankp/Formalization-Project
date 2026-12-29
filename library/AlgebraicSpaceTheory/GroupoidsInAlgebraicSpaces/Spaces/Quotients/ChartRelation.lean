/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Quotients/ChartRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAtlas02WRb
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Restriction
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.RestrictionComparison
public import Preliminaries.Tags.StacksAttribute

/-!
# Restricting a relation of algebraic spaces to a scheme chart

Let `Z` be a presheaf on the big fppf site of a scheme `S`, let `j : R ⟶ U ×_Z U` be a
pre-relation of presheaves over `Z` whose target and source maps are representable and étale,
and let `a : h_{U₀} ⟶ U` be a morphism from a representable presheaf. Then the restriction of
`j` along `a` is again *representable*: there are an object `R₀` of the site and two étale
morphisms `t₀, s₀ : R₀ ⟶ U₀` such that `h_{R₀}` is the restricted relation `R|_{U₀}`, with
`t₀` and `s₀` its target and source.

## Main definitions

* `AlgebraicGeometry.Space.chartInSlice` and `AlgebraicGeometry.Space.chartInSliceMap`: a
  morphism from a representable presheaf to `U`, read as an object of the slice over `Z` and a
  morphism of that slice.

## Main results

* `AlgebraicGeometry.Space.isIso_restrictQuotientSheafMap_chartInSliceMap`: the quotient sheaf
  of the restriction along a surjective étale chart is the quotient sheaf of the original
  relation.

## Implementation notes

The restricted relation is again an equivalence relation by the instance
`AlgebraicGeometry.Space.PreRelation.isEquivalenceRelation_restrict` and monic by
`CategoryTheory.Limits.pullback.fst_of_mono`, so neither is restated here.

Nothing here is tagged: this is a step in the proof of the quotient theorem for a relation of
algebraic spaces, and not an assertion of Stacks 02WW.

## References

* [Stacks Project, Tag 043D](https://stacks.math.columbia.edu/tag/043D)
* [Stacks Project, Tag 046P](https://stacks.math.columbia.edu/tag/046P)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : Over Z}

/-- A morphism `a : h_{U₀} ⟶ U` from the presheaf represented by an object of the site, read as
an object of the slice over `Z` by composing with the structure map of `U`. -/
abbrev chartInSlice (U : Over Z) {U₀ : BigFppfOver B S hS} (a : yoneda.obj U₀ ⟶ U.left) :
    Over Z :=
  Over.mk (a ≫ U.hom)

/-- A morphism `a : h_{U₀} ⟶ U` from the presheaf represented by an object of the site, read as
a morphism of the slice over `Z`. -/
abbrev chartInSliceMap (U : Over Z) {U₀ : BigFppfOver B S hS} (a : yoneda.obj U₀ ⟶ U.left) :
    chartInSlice U a ⟶ U :=
  Over.homMk a rfl

/-- The quotient sheaf of the restriction of a pre-equivalence relation along a surjective étale
chart is the quotient sheaf of the relation itself. -/
theorem isIso_restrictQuotientSheafMap_chartInSliceMap
    [HasSheafify (BigFppfOver.topology B S hS) (Type u)]
    (j : PreRelation R U) (hj : IsPreEquivalenceRelation j)
    (hU : Presheaf.IsSheaf (BigFppfOver.topology B S hS) U.left)
    {U₀ : BigFppfOver B S hS} (a : yoneda.obj U₀ ⟶ U.left)
    (hasurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (haet : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    IsIso (restrictQuotientSheafMap j (chartInSliceMap U a)) :=
  restrictQuotientSheafMap_isIso j (chartInSliceMap U a) hj
    (isLocallySurjective_of_presheaf_surjective_etale B S hS (G := ⟨U.left, hU⟩) hasurj haet)
    hU (isAlgebraicSpace_yoneda B S hS U₀).isSheaf

end AlgebraicGeometry.Space

end
