/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicFunctionsPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Sheafification
public import Mathlib.RingTheory.Localization.Basic
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The comparison of sheaves of meromorphic functions along a morphism of algebraic spaces

Let `f : X ⟶ Y` be a representable morphism of algebraic spaces over a scheme `S` for which
pullbacks of meromorphic functions are defined, in the sense of
`AlgebraicGeometry.Space.PullbacksMeromorphicSections` (Stacks 0EN8).  Base change of étale
scheme charts along `f` is a continuous functor `Y_étale ⥤ X_étale` (Stacks 03G2, part (4)), so
restriction along it carries sheaves on the small étale site of `X` to sheaves on that of `Y`;
write `f_*` for that direct image.  This file builds the comparison

`𝒦_Y ⟶ f_* 𝒦_X`

of sheaves of meromorphic functions, and shows it is the unique morphism of sheaves of rings
lying over the structure map `f^♯ : 𝒪_Y ⟶ f_* 𝒪_X` of small-chart base change.

That structure map is `AlgebraicGeometry.Space.smallBaseChangeSharpCommRingCat`: over a chart
`V` of `Y` it is pullback of functions along the cartesian projection `V ×_Y X ⟶ V`.  The
hypothesis on `f` says exactly that it carries the regular sections `𝒮_Y(V)` into
`𝒮_X(V ×_Y X)`, so the comparison is the functoriality of the sheafified localization of
Stacks 0EMC, `AlgebraicGeometry.RingedSite.MultiplicativeSubpresheaf.localizationSheafMap`,
applied to the small étale ringed sites and to the multiplicative subpresheaves of regular
sections.

## Main definitions

* `AlgebraicGeometry.Space.baseChangeChartDiagram` is the commuting square of étale charts
  formed by a chart of `Y` and its base change.

## Implementation notes

The route through the universal property of the sheafified localization is taken because the
chartwise fraction rule `a/b ↦ f^♯a/f^♯b` of
`AlgebraicGeometry.Space.chartPullbackMeromorphicFunctions` is a map out of the *presheaf*
`𝒮_Y⁻¹𝒪_Y`, and turning such an `f`-map into a homomorphism into the direct image needs
`AlgebraicGeometry.Space.chartCorrespondence` (Stacks 03G4) for a presheaf source, which is
available only for a sheaf.  The universal property needs no `f`-map at all: only a morphism of
*sheaves* `𝒪_Y ⟶ f_* 𝒪_X` carrying `𝒮_Y` into `𝒮_X`, which is what the structure map of
small-chart base change already is.

Continuity of base change is taken as an *explicit* argument of
`localizationSheafMapOfContinuous`, and the two ringed sites are passed by name at the
application site.  Both are needed.  Continuity of base change is a theorem rather than an
instance, and the topology of a ringed site is reached only through the site's projection, so
instance search at such an application has to reconcile
`(smallEtaleRingedSite B S hS Y.1 Y.2).J` with `AlgebraicGeometry.Space.SmallEtale.topology`;
with the ringed sites left to be inferred as well, that defeq problem exhausts the heartbeat
limit, and with them supplied the search simply fails, since the registered form of the
hypothesis is keyed on the second spelling.  With both supplied the construction elaborates in
seconds.

The chart diagram of a base-changed chart has the representability square `hr.w` as its
commutativity on the nose: the chart of `X` underlying it is the base-changed chart, whose
structure morphism *is* the first projection, so no transport along an identification of
objects is involved.

Both sheaves of meromorphic functions are taken at the universe of the schemes, which is where
sheafification of presheaves of commutative rings on the small étale site is available.

## References

* [Stacks Project, Tag 0EN8](https://stacks.math.columbia.edu/tag/0EN8)
* [Stacks Project, Tag 0EMC](https://stacks.math.columbia.edu/tag/0EMC)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory Opposite

universe v₁ v₂ v₃ v₄ w u

namespace AlgebraicGeometry.Space

attribute [local instance] AlgebraicGeometry.Space.isContinuous_smallBaseChange

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hr : yoneda.relativelyRepresentable f.hom)

/-- The commuting square of étale charts formed by a chart `V` of `Y` and its base change along
a representable morphism: the chart of `X` is the base-changed chart, the vertical morphism is
the cartesian projection `V ×_Y X ⟶ V`, and the square commutes because it is the
representability square of `f` at `V`. -/
noncomputable def baseChangeChartDiagram (V : SmallEtale B S hS Y.1) :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := (smallBaseChange B S hS f hr).obj V
  V := V
  g := hr.snd V.1.hom
  comm := hr.w V.1.hom

end AlgebraicGeometry.Space

end
