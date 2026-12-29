/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardChartRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.ModulesOnSites.Sheaf.PullbackModuleNatIso
public import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of the direct image of modules to an étale chart, for an arbitrary morphism

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` contained in a big fppf
site `B`, and let `V` be an étale scheme chart of `Y`.  Stacks 04CF asserts the identity

`f'_*(F|_U) = (f_*F)|_V`,

where `U = V ×_Y X` and `f' : U ⟶ V` is the base change of `f`.  This file supplies that
identity for `AlgebraicGeometry.Space.modulePushforward`, the direct image of modules of
Stacks 03LU, with **no representability hypothesis on `f`** — which is the form in which the
proof of Stacks 03M9 invokes it.

`AlgebraicGeometry.Space.smallBaseChangeModulePushforward`
(`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleBaseChangeRestriction.lean`) carries the same
equation for a *representable* `f`, as an equality of functors.  That form cannot be extended to
an arbitrary `f`: it is phrased through `AlgebraicGeometry.Space.smallBaseChange`, base change on
étale *scheme* charts, which exists only when `f` is representable.  For an arbitrary `f` the
fibre product `U = V ×_Y X` is an algebraic space and not an étale scheme chart of `X`, so it is
not an object of the small étale site of `X` and the restriction `F|_U` cannot be taken there.
Here `U` is therefore `AlgebraicGeometry.Space.chartBaseChange`, the base change of the chart on
the *spaces-étale* site of Stacks 03G0, and `F|_U` is restriction to the slice of the
spaces-étale site of `X` at `U` — the same reading of Stacks' Equation 03LW as in the
representable file, one site up.

## Main definitions

* `AlgebraicGeometry.Space.chartBaseChangeRestriction` is the restriction `F ↦ F|_U` of sheaves
  of sets, and `AlgebraicGeometry.Space.chartLocalizedDirectImage` is the localized direct image
  `f'_*` of sheaves of sets, both at the universe of the structure rings.
* `AlgebraicGeometry.Space.chartBaseChangeRingSheaf` is the restriction `𝒪_X|_U` of the
  structure sheaf, and `AlgebraicGeometry.Space.moduleChartBaseChangeRestriction` the
  restriction `F ↦ F|_U` of modules.
* `AlgebraicGeometry.Space.overStructureSharp` is the restriction of the structure map `f^♯` of
  Stacks 03G8 to the slice at `V`, `AlgebraicGeometry.Space.chartLocalizedStructureSharp` is the
  structure map `(f')^♯ : 𝒪_V ⟶ f'_*(𝒪_X|_U)` of the base-changed morphism, and
  `AlgebraicGeometry.Space.chartLocalizedModulePushforward` is the resulting direct image
  `f'_*` of modules, in the shape of Stacks 03D6, part (1).

## Main results

* `AlgebraicGeometry.Space.modulePushforward_comp_overFunctorIso` is Stacks 04CF for
  `AlgebraicGeometry.Space.modulePushforward` and an arbitrary morphism of algebraic spaces.

## Implementation notes

The identity is proved directly for `AlgebraicGeometry.Space.modulePushforward` rather than by
transporting the representable form, for the reason recorded above: the representable form
quantifies over a functor that does not exist for a general `f`.

Three of the four steps are definitional identities, and are used as such.  Writing `Λ_V` for
restriction of sheaves of sets to the slice at `V` and `Φ_f` for
`AlgebraicGeometry.Space.smallEtaleDirectImage`,

* restriction of scalars commutes with restriction to a slice, because both only reindex
  sections;
* `DCAG.Sheaves.ToposPullback.pullbackRingSheaf` and
  `DCAG.Sheaves.ToposPullback.pullbackModuleFunctor` commute with restriction to a slice, the
  localized transporting functor being `Φ_f ⋙ Λ_V`, because the sections of a restricted sheaf
  over an object of the slice are the sections of the sheaf over its underlying object, on the
  nose;
* and restriction of scalars along a composite is the composite of the restrictions.

Together these make `AlgebraicGeometry.Space.modulePushforward_comp_overFunctor_eq` a `rfl`,
and the mathematical content is confined to the remaining step, the comparison
`Φ_f ⋙ Λ_V ≅ (F ↦ F|_U) ⋙ f'_*` of transporting functors.  That comparison is two instances of
the Stacks 03CF localization comparison
`AlgebraicGeometry.RingedSite.MorphismLocalization.localizationComparisonIso`: one for the
comparison functor of Stacks 03G1 at the chart `V`, one for spaces-étale base change at the
corresponding object of the spaces-étale site.  Each needs the continuity of `Over.post` of the
functor in question, which is `Functor.isContinuous_overPost_of_preservesPullbacks` applied to
`AlgebraicGeometry.Space.preservesPullbacks_comparisonFunctor` and to
`AlgebraicGeometry.Space.preservesPullbacks_spacesBaseChange`.

The comparison of the transporting functors is then carried to modules by
`DCAG.Sheaves.ToposPullback.pullbackModuleFunctorIsoOfNatIso`, and the composite transporting
functor is split into its two factors by
`DCAG.Sheaves.ToposPullback.pullbackModuleCompIso`.  Both of those transports read the scalars
through a comparison of the transported sheaves of rings, so the two sides of the final
isomorphism are modules over *a priori* different, canonically isomorphic, sheaves of rings; the
composite of the two ring comparisons with `(f)^♯` restricted to the slice is exactly the
structure map `AlgebraicGeometry.Space.chartLocalizedStructureSharp` of `f'`, and
`AlgebraicGeometry.Space.chartLocalizedStructureSharp_comp_comparison` is the one equation
needed to make the two transports meet.

Unlike the representable form this is an isomorphism and not an equality of functors:
`AlgebraicGeometry.Space.smallEtaleDirectImage` is conjugated by the comparison equivalence of
Stacks 03G1, whose quasi-inverse is a chosen one, so the two sides are not restrictions along
one functor of sites.

The module universe is the universe `u` of the structure rings, not a free one, for the reason
recorded in the implementation notes of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ModuleDirectImage.lean`: the direct
image of modules
applies the direct image of sheaves of *sets* to the sheaf underlying the module, and on the
small étale site of an algebraic space that direct image is available only at `Type u`.

Every intermediate isomorphism is a *named* declaration whose type is written out, and the
composites are kept un-reassociated: `AlgebraicGeometry.Space.modulePushforwardOverIsoLeft`,
`...Middle` and `...Right` meet at syntactically identical functors, and the two reassociations
and the two collapses of iterated restriction of scalars are done explicitly, by
`CategoryTheory.Functor.associator` and by `SheafOfModules.restrictScalars_comp`.  That is not
cosmetic.  Composing these isomorphisms with the reassociation left to the unifier asks it to
solve `?F ⋙ ?G ≟ (P ⋙ A) ⋙ B` with `?F`, `?G` unknown; the first-order match fails, and the
fallback unfolds the transporting functors, hence
`AlgebraicGeometry.Space.smallEtaleDirectImage` and the comparison equivalence of Stacks 03G1,
whose quasi-inverse is a `CategoryTheory.Functor.objPreimage`, i.e. a `Classical.choose` — and
that reduction does not terminate.  With the intermediate types written out no metavariable
reaches that position and no reduction happens at all; **no raised heartbeat budget is needed**,
and no `set_option` appears in this file.  For the same reason
`AlgebraicGeometry.Space.chartLocalizedStructureSharp_comp_comparison` is proved in term mode:
`rw` and `simp` fail to fire `CategoryTheory.Category.assoc` on its goal, whose implicit
arguments are the transported sheaves of rings.

`SheafOfModules.restrictScalars_comp` is stated outside the namespace
`AlgebraicGeometry.Space`: it is a general fact about restriction of scalars for sheaves of
modules over a site and belongs with that notion.

What this file does *not* supply is the identification of the slice of the spaces-étale site of
`X` at `U` with the small étale site of the algebraic space `U` itself.  Until that is available
the right-hand side is `f'_*` read on that slice, and not
`AlgebraicGeometry.Space.modulePushforward` of a morphism `U ⟶ V` of algebraic spaces.

## References

* [Stacks Project, Tag 04CF](https://stacks.math.columbia.edu/tag/04CF)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03CF](https://stacks.math.columbia.edu/tag/03CF)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback

universe v w u

/-- Restriction of scalars along a composite of morphisms of sheaves of rings is the composite of
the restrictions, in the opposite order. -/
theorem SheafOfModules.restrictScalars_comp {C : Type*} [Category* C]
    {J : GrothendieckTopology C} {R R' R'' : Sheaf J RingCat.{w}} (a : R ⟶ R') (b : R' ⟶ R'') :
    SheafOfModules.restrictScalars.{v} b ⋙ SheafOfModules.restrictScalars.{v} a =
      SheafOfModules.restrictScalars.{v} (a ≫ b) :=
  rfl

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-! ### Continuity of the two localized functors -/

/-- **Stacks 03CF, the continuity of `u'`, for the comparison functor of Stacks 03G1.** The
localization of the comparison functor at an étale scheme chart `V` of an algebraic space is
continuous for the localized topologies.

The comparison functor preserves fibre products
(`AlgebraicGeometry.Space.preservesPullbacks_comparisonFunctor`) and the small étale site has
them, so this is `CategoryTheory.Functor.isContinuous_overPost_of_preservesPullbacks`. -/
instance isContinuous_overPost_comparisonFunctor (Z : AlgebraicSpaces B S hS)
    (V : SmallEtale B S hS Z.1) :
    (Over.post (X := V) (comparisonFunctor B S hS Z)).IsContinuous
      ((SmallEtale.topology B S hS Z.1).over V)
      ((SpacesEtale.topology B S hS Z).over ((comparisonFunctor B S hS Z).obj V)) :=
  haveI := preservesPullbacks_comparisonFunctor B S hS Z
  Functor.isContinuous_overPost_of_preservesPullbacks _ _ _ V

/-- **Stacks 03CF, the continuity of `u'`, for spaces-étale base change.** The localization
`Y_{spaces,étale}/W ⥤ X_{spaces,étale}/(W ×_Y X)` of spaces-étale base change along an arbitrary
morphism of algebraic spaces is continuous for the localized topologies.

Spaces-étale base change preserves fibre products
(`AlgebraicGeometry.Space.preservesPullbacks_spacesBaseChange`) and the spaces-étale site has
them, so this is `CategoryTheory.Functor.isContinuous_overPost_of_preservesPullbacks`.  No
representability of `f` is used. -/
instance isContinuous_overPost_spacesBaseChange (f : X ⟶ Y) (W : SpacesEtale B S hS Y) :
    (Over.post (X := W) (spacesBaseChange B S hS f).functor).IsContinuous
      ((SpacesEtale.topology B S hS Y).over W)
      ((SpacesEtale.topology B S hS X).over ((spacesBaseChange B S hS f).functor.obj W)) :=
  Functor.isContinuous_overPost_of_preservesPullbacks _ _ _ W

end AlgebraicGeometry.Space

end
