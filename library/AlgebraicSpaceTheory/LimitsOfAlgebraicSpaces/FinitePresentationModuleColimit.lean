/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationModuleColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStackPullbackStability
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward

/-!
# Finitely presented modules over an inverse limit of algebraic spaces

Let `D` be a cofiltered inverse system of algebraic spaces over a scheme `S` with affine
transition morphisms, small enough for the big fppf site, and let `X = lim D`. Stacks 07V7
asserts that the category of `𝒪_X`-modules of finite presentation is the colimit over the
index category of the categories of `𝒪_{X_i}`-modules of finite presentation, the comparison
functor being induced by the inverse images along the projections of the limit.

This file sets up that limit situation in the vocabulary of Stacks 07SK — the same index
category, the same diagram of presheaves, the same projections — and proves the **faithfulness
clause** of the colimit assertion.

## Main definitions

* `AlgebraicGeometry.Space.limitAlgebraicSpace` and `AlgebraicGeometry.Space.stageAlgebraicSpace`
  read the limit and the stages of the system as objects of the category of algebraic spaces,
  so that the inverse image of modules of Stacks 03LU applies to the projections.
* `AlgebraicGeometry.Space.limitProjection` and `AlgebraicGeometry.Space.stageTransition` are
  the projections of the limit and the transition morphisms, as morphisms of algebraic spaces.
* `AlgebraicGeometry.Space.EventualModuleMapEqOverAffineSystem` is the affine case of the
  faithfulness clause, carried as a named hypothesis; see below.

## What of Stacks 07V7 is covered

The colimit assertion has three halves: essential surjectivity (every finitely presented
`𝒪_X`-module is an inverse image from a stage), fullness (a morphism between inverse images
comes from a later stage) and faithfulness. Only faithfulness is proved here, over the carried
affine case below; this declaration carries no `stacks` attribute. The complete statement of
Stacks 07V7, all three clauses with nothing carried, is
`AlgebraicGeometry.Space.finitePresentationModule_isColimit_of_isLimit` in
`library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/FinitePresentationModuleColimitTheorem.lean`.

That the system of categories and comparison functors exists at all — that the inverse image
along a morphism of algebraic spaces carries finitely presented modules to finitely presented
modules — is not restated here: it is the library's Stacks 03DO for Stacks 03DL(7),
`AlgebraicGeometry.Space.isFinitePresentationOnSite_modulePullback`, and it is what supplies
the finite presentation hypotheses of the carried affine case below.

The other two halves are not reached by the route of this file, for a reason worth recording.
The source proves Stacks 07V7 by choosing an étale presentation `X = U/R` with `U = lim U_i`
affine and `R = lim R_i`, applying the scheme-level colimit statement Stacks 01ZR on `U`, `R`
and `R ×_{s, U, t} R`, and transporting the result along the equivalence
`QCoh(𝒪_X) = QCoh(U, R, s, t, c)` of Properties of Spaces, Proposition 66.32.1 (Stacks 03M3).
Of that equivalence this tree has only the functor in one direction,
`AlgebraicGeometry.Space.quasicoherentFromSpaceBase`, whose own tag records that neither its
full faithfulness nor its essential surjectivity is available. Faithfulness needs no descent of
objects or of morphisms, only that an equality of morphisms of modules may be checked on a
surjective étale chart, which *is* available as
`AlgebraicGeometry.Space.faithful_modulePullback`; that is why this half goes through and the
other two do not.

## The carried affine case

`AlgebraicGeometry.Space.EventualModuleMapEqOverAffineSystem` is the faithfulness clause for an
inverse system of *affine* schemes of the site: for a cofiltered diagram `E` of objects of the
big fppf site with affine underlying schemes whose underlying schemes form a limit at a cone
`c`, two morphisms of finitely presented modules on the algebraic space of a stage whose
inverse images to the algebraic space of `c.pt` agree have equal inverse images at a later
stage.

This is Stacks 01ZR, part (3), read on the small étale ringed sites of those representable
algebraic spaces. The tree proves Stacks 01ZR(3) —
`DCAG.AlgebraicGeometry.ModuleLimits.exists_pullback_map_eq_of_isLimit` — for Mathlib's
`AlgebraicGeometry.Scheme.Modules`, the sheaves of modules on the *Zariski* site of opens of a
scheme, whereas the modules of an algebraic space are sheaves on its small étale site.

What is missing is exactly the change of site, and not the two renderings of finite
presentation: `SheafOfModules.isFinitePresentation_of_isFinitePresentationOnSite'` in
`library/SchemeTheory/TopologiesOnSchemes/FinitePresentationOnSiteUniverses.lean` passes from
the on-site notion of Stacks 03DL(7) to Mathlib's `SheafOfModules.IsFinitePresentation` on an
arbitrary site and in an arbitrary module universe.

The change of site is a functor with no inverse. Both directions exist for the algebraic space
a scheme of the site represents — `AlgebraicGeometry.Space.representedAssociatedModule` in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/RepresentedModuleComparison.lean`
and
`AlgebraicGeometry.Space.representedZariskiRestrictionFunctor` in
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/RepresentedZariskiRestriction.lean`
— and the notes of
the second say that "no adjunction between the two directions is claimed and neither composite
is identified with an identity: that is Stacks 03DX (2)". What Stacks 03DX(2) is missing is one
step: `AlgebraicGeometry.SmallEtale.fullyFaithfulAssociatedModuleQcohOnSite` is unconditional,
and the equivalence is proved over the essential surjectivity
`AlgebraicGeometry.SmallEtale.QuasicoherentIsEssImageAssociatedModule`, which
`library/SchemeTheory/Descent/AssociatedModule/SmallEtaleEssentialImage.lean` does
not have. Supplying that would discharge the hypothesis below, after the compatibility of the
comparison with inverse images, which those notes also record as unproved. So the affine case
is carried, as Stacks 07VT carries its three cited inputs in
`LimitsOfAlgebraicSpaces/Spaces/AffineOfUniversallyClosedSurjection.lean`.

The carried statement is about inverse systems all of whose stages are affine schemes of the
site; the conclusion below is about a system of arbitrary quasi-compact algebraic spaces, and
the step between the two — the only content here — is the reduction to a surjective étale
affine chart, which is the first paragraph of the source's proof.

## Implementation notes

The chart system is `AlgebraicGeometry.Space.affineChartSystem` and its limit
`AlgebraicGeometry.Space.AffineChartSystem.limitBridge`, from
`library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/AffineChartSystem.lean`: it is indexed by the
slice `CategoryTheory.Over i` at the stage `i` carrying the two morphisms, and the carried
affine case is instantiated there, at the slice's base object `Over.mk (𝟙 i)`. That object's
chart is the base change of the chosen chart along `D.map (𝟙 i)` rather than the chart itself;
as in `library/SchemeTheory/LimitsOfSchemes/EventualMapEq.lean` no isomorphism is
transported to repair this, the argument simply runs with the base change throughout.

All identifications of iterated inverse images are the canonical composition comparisons
`AlgebraicGeometry.Space.modulePullbackCompIso` of Stacks 03LU, and they are used only through
`DCAG.AlgebraicGeometry.ModuleLimits.map_eq_of_natIso`: an equality of images of two parallel
morphisms under one functor passes to any isomorphic functor, so no coherence between the
comparisons is needed.

## References

* [Stacks Project, Tag 07V7](https://stacks.math.columbia.edu/tag/07V7)
* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M3](https://stacks.math.columbia.edu/tag/03M3)
* [Stacks Project, Tag 03DO](https://stacks.math.columbia.edu/tag/03DO)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {I : Type u} [Category.{u} I] [IsCofiltered I]
    (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
variable (hSize : #I < B.cutoff.ord.cof)
    (hHomSize : ∀ i j : I, #(i ⟶ j) < B.cutoff.ord.cof)
variable (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))

/-! ### The limit situation of Stacks 07SK, read in the category of algebraic spaces -/

/-- A stage of the system, as an object of the category of algebraic spaces over `S`. -/
def stageAlgebraicSpace (i : I) : AlgebraicSpaces B S hS := ⟨D.obj i, hD i⟩

/-- A transition morphism of the system, as a morphism of algebraic spaces over `S`. -/
def stageTransition {i j : I} (e : i ⟶ j) :
    stageAlgebraicSpace B S hS D hD i ⟶ stageAlgebraicSpace B S hS D hD j :=
  ObjectProperty.homMk (D.map e)

/-! ### The affine case, as a named hypothesis -/

/-- **Stacks 01ZR, part (3) on the small étale ringed sites of affine schemes of the big fppf
site**, as a named hypothesis: for a cofiltered inverse system `E` of objects of the big fppf
site of `S` with affine underlying schemes whose underlying schemes form a limit at a cone `c`,
two morphisms of finitely presented modules on the algebraic space of a stage whose inverse
images to the algebraic space of `c.pt` agree already have equal inverse images at a later
stage.

The module documentation records why this is carried rather than deduced: the tree's Stacks
01ZR(3) concludes about Mathlib's Zariski `AlgebraicGeometry.Scheme.Modules`, and the
comparison with the small étale modules of an algebraic space is not available. -/
def EventualModuleMapEqOverAffineSystem : Prop :=
  ∀ {J : Type u} [Category.{u} J] [IsCofiltered J] (E : J ⥤ BigFppfOver B S hS),
    (∀ j : J, IsAffine ((BigFppfOver.toScheme B S hS).obj (E.obj j))) →
      ∀ c : Cone E, IsLimit ((BigFppfOver.toScheme B S hS).mapCone c) → ∀ j : J,
        ∀ M N : Modules.{u, u} B S hS (schemeSpace (E.obj j)).1
            (schemeSpace (E.obj j)).2,
          M.IsFinitePresentationOnSite → N.IsFinitePresentationOnSite → ∀ φ ψ : M ⟶ N,
            (modulePullback B S hS (schemeSpaceMap (c.π.app j))).map φ =
                (modulePullback B S hS (schemeSpaceMap (c.π.app j))).map ψ →
              ∃ (k : J) (e : k ⟶ j),
                (modulePullback B S hS (schemeSpaceMap (E.map e))).map φ =
                  (modulePullback B S hS (schemeSpaceMap (E.map e))).map ψ

/-! ### The reduction to an affine chart -/

section Chart

variable {i₀ : I} (U₀ : BigAffineFppf B S hS)
    (f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀)

/-- The projection of a chart to its stage, as a morphism of algebraic spaces over `S`. -/
noncomputable def chartStageMap (C : AffineChartSystem B S hS i₀ D U₀ f₀) (j : Over i₀) :
    schemeSpace (C.siteDiagram.obj j) ⟶ stageAlgebraicSpace B S hS D hD j.left :=
  ObjectProperty.homMk (C.stageMap j)

end Chart

end AlgebraicGeometry.Space

end
