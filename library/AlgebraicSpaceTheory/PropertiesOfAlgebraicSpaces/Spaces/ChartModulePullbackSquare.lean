/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartModulePullbackSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartModuleGlueing

/-!
# Base change of the chart restriction of a module along a morphism of algebraic spaces

Let `a : X ⟶ Z` be a morphism of algebraic spaces over a scheme `S` of a big fppf site, let `V`
be an étale scheme chart of `Z` and `W` an étale scheme chart of `X`, and let `g` be a morphism
of the underlying objects of the site which commutes with the two chart structure morphisms
through `a`.  Restricting an `𝒪_Z`-module to `V` and pulling back along `g` then agrees with
pulling back along `a` and restricting to `W`.  This file proves that compatibility in the
inverse-image reading of the chart restriction, that is for
`AlgebraicGeometry.Space.chartModuleRestriction`, where it is a consequence of the composition
comparison of Stacks 03LU alone: no quasi-coherence, no étaleness and no cartesianness of the
square is used.

## Main definitions

* `AlgebraicGeometry.Space.chartSpaceMapOver` is the morphism of represented algebraic spaces
  attached to a morphism of the underlying objects of an étale chart of `X` and an étale chart
  of `Z`.

## Main results

* `AlgebraicGeometry.Space.modulePullbackCommSquareIso`: for a *commuting* square of algebraic
  spaces, the two composites of inverse images of modules around it are isomorphic.
* `AlgebraicGeometry.Space.chartSpaceMapOver_comp_chartToSpace`: a morphism of chart schemes
  which commutes with the structure morphisms through `a` represents a morphism of algebraic
  spaces over `a`.
* `AlgebraicGeometry.Space.chartModuleRestrictionBaseChangeIso`: the base-change compatibility
  of the chart restriction of modules, in the inverse-image reading, and
  `AlgebraicGeometry.Space.chartModuleRestrictionBaseChange`, the same statement written in the
  shape of `AlgebraicGeometry.Space.ChartRestrictionBaseChange`.

## Implementation notes

`AlgebraicGeometry.Space.modulePullbackSquareIso` of
`PropertiesOfAlgebraicSpaces/Spaces/ModulePushforwardEtaleBaseChange.lean` is the same
comparison for a square assumed *cartesian*, and its implementation notes record that only the
commutation of the square is consumed.  The commuting-square form is what a square of étale
charts over a morphism needs, since such a square is not cartesian: the two charts are chosen
independently.  Both are the mate of the composition comparison and neither is derived from the
other here, so that no pre-existing module acquires an import.

The comparison is stated as an isomorphism of functors rather than of modules so that it can be
transported along further natural transformations; the base change of a single module is the
component of this isomorphism, and
`AlgebraicGeometry.Space.chartModuleRestrictionBaseChangeIso` is stated in the direction in
which `AlgebraicGeometry.Space.ChartRestrictionBaseChange` of
`StacksFrontier/AlgebraicGeometry/Spaces/Descent/ModuleFiniteness.lean` is stated.

This is *not* `AlgebraicGeometry.Space.ChartRestrictionBaseChange`, which is the same
compatibility for the Zariski reading `AlgebraicGeometry.Space.restrictToChart` of the chart
restriction — a sheaf of modules on the chart scheme — and takes the pullback inside the
schemes.  What separates the two is no longer anything about the square: it is the comparison
of the small étale and the Zariski descriptions of a module, in the two square-free forms

* the identification, at a single étale chart, of `AlgebraicGeometry.Space.restrictToChart`
  with the Zariski reading of `AlgebraicGeometry.Space.chartModuleRestriction`, and
* the compatibility of that Zariski reading with pullback along a single morphism of the
  underlying schemes of two charts,

both of which are instances of the equivalence clause of Descent, Proposition 03DX(2).  What is
shown here is that the square itself costs nothing, so a comparison indexed by charts and by
morphisms of chart schemes is all that the square-indexed statement can still be asking for.

Those two forms are now available — the first as
`AlgebraicGeometry.Space.restrictToChartIsoRestrictToChartScheme` together with
`AlgebraicGeometry.Space.restrictToChartSchemeIsoIdEtaleChart`, the second as
`AlgebraicGeometry.Space.nonempty_restrictToChartScheme_baseChange_of_isQuasicoherent` — and
together with the comparison of this file they do suffice:
`AlgebraicGeometry.Space.restrictToChartBaseChangeIso` of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ChartRestrictionBaseChange.lean`
proves
`AlgebraicGeometry.Space.ChartRestrictionBaseChange`, consuming
`AlgebraicGeometry.Space.chartModuleRestrictionBaseChangeIso` below for the square.  Both forms
need the module to be quasi-coherent, which is where the clause of 03DX(2) enters; it is carried
in this development as
`AlgebraicGeometry.Space.QuasicoherentIsEssImageAssociatedModule` of
`library/SchemeTheory/Descent/AssociatedModule/SmallEtaleEssentialImage.lean`, and the
route taken does not need it, the counit of the associated-module adjunction being an
isomorphism at a quasi-coherent module.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Inverse images of modules around a commuting square -/

/-- **Inverse images of modules around a commuting square of algebraic spaces.** For a square
`γ ≫ cZ = cX ≫ a` of morphisms of algebraic spaces, restricting along `cZ` and pulling back
along `γ` agrees with pulling back along `a` and restricting along `cX`.

Both composites are the inverse image along the diagonal of the square, by the composition
comparison of Stacks 03LU; the square enters only through its commutation. -/
def modulePullbackCommSquareIso {X' X Z' Z : AlgebraicSpaces B S hS} {γ : X' ⟶ Z'}
    {cZ : Z' ⟶ Z} {cX : X' ⟶ X} {a : X ⟶ Z} (hsq : γ ≫ cZ = cX ≫ a) :
    modulePullback B S hS cZ ⋙ modulePullback B S hS γ ≅
      modulePullback B S hS a ⋙ modulePullback B S hS cX :=
  modulePullbackCompIso B S hS γ cZ ≪≫
    eqToIso (congrArg (fun k ↦ modulePullback B S hS k) hsq) ≪≫
      (modulePullbackCompIso B S hS cX a).symm

/-! ### Squares of étale scheme charts over a morphism of algebraic spaces -/

variable {X Z : AlgebraicSpaces B S hS}

/-- The morphism of represented algebraic spaces attached to a morphism of the underlying
objects of the site of an étale chart `W` of `X` and an étale chart `V` of `Z`. -/
def chartSpaceMapOver {V : SmallEtale B S hS Z.obj} {W : SmallEtale B S hS X.obj}
    (g : W.obj.left ⟶ V.obj.left) :
    chartSpace B S hS X W ⟶ chartSpace B S hS Z V :=
  ObjectProperty.homMk (yoneda.map g)

/-- A morphism of the underlying objects of two étale charts which commutes with their
structure morphisms through `a` represents a morphism of algebraic spaces over `a`. -/
theorem chartSpaceMapOver_comp_chartToSpace (a : X ⟶ Z)
    {V : SmallEtale B S hS Z.obj} {W : SmallEtale B S hS X.obj}
    (g : W.obj.left ⟶ V.obj.left)
    (hg : yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom) :
    chartSpaceMapOver B S hS g ≫ chartToSpace B S hS Z V =
      chartToSpace B S hS X W ≫ a :=
  ObjectProperty.hom_ext _ hg

/-- **The base-change compatibility of the chart restriction of modules, in the inverse-image
reading.** For a morphism `a : X ⟶ Z` of algebraic spaces, an étale chart `V` of `Z` and an
étale chart `W` of `X` joined by a morphism `g` of the underlying objects of the site over `a`,
the inverse image along `g` of the restriction of an `𝒪_Z`-module to `V` is the restriction to
`W` of its inverse image along `a`.

No quasi-coherence of the module is needed, and the square of charts is not assumed cartesian:
this is the composition comparison of Stacks 03LU and nothing else. -/
def chartModuleRestrictionBaseChangeIso (a : X ⟶ Z)
    {V : SmallEtale B S hS Z.obj} {W : SmallEtale B S hS X.obj}
    (g : W.obj.left ⟶ V.obj.left)
    (hg : yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom) :
    chartModuleRestriction B S hS Z V ⋙
        modulePullback B S hS (chartSpaceMapOver B S hS g) ≅
      modulePullback B S hS a ⋙ chartModuleRestriction B S hS X W :=
  modulePullbackCommSquareIso B S hS
    (chartSpaceMapOver_comp_chartToSpace B S hS a g hg)

/-- **The base-change compatibility of the chart restriction, written in the shape of
`AlgebraicGeometry.Space.ChartRestrictionBaseChange`.** The two differ in the reading of the
chart restriction and of the pullback: here the restriction to a chart is the inverse image of
modules along the represented morphism of algebraic spaces and the base change is taken along
the represented morphism as well, whereas
`AlgebraicGeometry.Space.ChartRestrictionBaseChange` reads the restriction as a sheaf of
modules on the chart scheme and takes the base change inside the schemes.

In this reading the comparison is constructed rather than assumed, and the quasi-coherence of
the module, which the Zariski form asks for, is not needed. -/
def chartModuleRestrictionBaseChange :
    ∀ {X Z : AlgebraicSpaces B S hS} (a : X ⟶ Z)
      (G : Modules.{u, u} B S hS Z.obj Z.property)
      (V : SmallEtale B S hS Z.obj) (W : SmallEtale B S hS X.obj)
      (g : W.obj.left ⟶ V.obj.left),
      yoneda.map g ≫ V.obj.hom = W.obj.hom ≫ a.hom →
      ((modulePullback B S hS (chartSpaceMapOver B S hS g)).obj
          ((chartModuleRestriction B S hS Z V).obj G) ≅
        (chartModuleRestriction B S hS X W).obj ((modulePullback B S hS a).obj G)) :=
  fun a G _ _ g hg ↦ (chartModuleRestrictionBaseChangeIso B S hS a g hg).app G

end AlgebraicGeometry.Space

end
