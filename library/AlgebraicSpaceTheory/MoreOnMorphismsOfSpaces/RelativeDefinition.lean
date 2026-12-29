/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/RelativeDefinition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Relative pseudo-coherence on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` which is locally of finite
type, let `E` be an object of `D_QCoh(𝒪_X)` and let `m` be an integer. Then `E` is
*`m`-pseudo-coherent relative to `Y`* when, for every commuting square of étale scheme charts

```
U ⟶ V
↓    ↓
X ⟶ Y
```

with `U` and `V` affine, the complex `RΓ(U, E)` of `𝒪_X(U)`-modules is `m`-pseudo-coherent
relative to the ring `𝒪_Y(V)`; and *pseudo-coherent relative to `Y`* when that holds for every
`m`. A quasi-coherent `𝒪_X`-module is called relatively `m`-pseudo-coherent, resp. relatively
pseudo-coherent, when the complex it determines in degree zero is.

## Main definitions

* `AlgebraicGeometry.Space.chartDerivedSections` is `RΓ(U, E)`, the derived sections of a
  complex of `𝒪_X`-modules over an étale scheme chart, as a complex of modules over the ring
  of regular functions on the chart.
* `AlgebraicGeometry.Space.IsRelativelyPseudoCoherentFrom` and
  `AlgebraicGeometry.Space.IsRelativelyPseudoCoherent` are parts (1) and (2) of Stacks 0CSY,
  for an object of `D_QCoh(𝒪_X)`.
* `AlgebraicGeometry.Space.IsModuleRelativelyPseudoCoherentFrom` and
  `AlgebraicGeometry.Space.IsModuleRelativelyPseudoCoherent` are parts (3) and (4) of
  Stacks 0CSY, for a quasi-coherent `𝒪_X`-module.

## Main results

* `AlgebraicGeometry.Space.hasRightDerivedFunctor_chartSections`: sections over an étale chart
  have an unbounded right derived functor, so `RΓ(U, -)` exists with no hypothesis.
* `AlgebraicGeometry.Space.isRelativelyPseudoCoherent_iff_forall` and
  `AlgebraicGeometry.Space.isModuleRelativelyPseudoCoherent_iff_forall` expose parts (2) and
  (4) as the conjunction over all `m` of parts (1) and (3), by definition.

## Which of the equivalent conditions of Tag 0CSX is taken as the definition

Stacks 0CSY defines relative `m`-pseudo-coherence by "the equivalent conditions of Lemma
0CSX are satisfied", so any one of the three conditions of that lemma defines the notion.
**Condition (3) is taken here**: the affine one, on the derived sections `RΓ(U, E)` over the
affine étale charts.

Condition (3) is the only one of the three that is a statement of this development. Conditions
(1) and (2) are about `E|_U`, an object of the derived category of the *scheme* `U`, and that
restriction does not exist here. The obstruction is located, and it is not an artefact of the
formalization:

* On all `𝒪_X`-modules there is no restriction to the Zariski site of a chart inducing a
  functor of derived categories. `AlgebraicGeometry.Space.restrictToChartSchemeFunctor`
  (`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/ChartModuleRestriction.lean`)
  restricts the sections
  of a module to the Zariski opens of the chart's scheme and sheafifies, and it is only *left*
  exact: an epimorphism of modules on the small étale site is a surjection of sections only
  after étale refinement, which Zariski sheafification on the chart does not see.
  `CategoryTheory.Functor.mapDerivedCategory` asks for
  `CategoryTheory.Limits.PreservesFiniteColimits` as well, so the abuse of notation `E|_U` of
  the source is not that functor.

* On `D_QCoh` the restriction does exist — that is why the source confines itself to `D_QCoh`
  in Tag 0CSV and passes through Tag 071Q in Remark 0CSW. The comparison
  `D_QCoh(𝒪_T) ≌ D_QCoh(T_étale, 𝒪)` of Tag 071Q is
  `AlgebraicGeometry.SmallEtale.derivedAssociatedModule_isEquivalence`
  (`AlgebraicSpace/DerivedCategoriesOfSpaces/Descent/AssociatedModule/SmallEtaleDerivedEquivalence.lean`),
  for the small étale site of a scheme. What is missing here is the identification of `D_QCoh`
  of the small étale site of the representable algebraic space `U^a` with `D_QCoh` of the small
  étale site of the scheme `U`: `AlgebraicGeometry.Space.representedModuleRestriction`
  (`PropertiesOfAlgebraicSpaces/Spaces/RepresentedModuleComparison.lean`) transports
  *modules* across `AlgebraicGeometry.Space.representedSmallEtaleEquivalence` and is known
  only to be additive, with no exactness and no derived form.

Condition (3) needs none of that. `RΓ(U, -)` is the unbounded right derived functor of
evaluation at the chart, which exists for every algebraic space by
`AlgebraicGeometry.Space.hasRightDerivedFunctor_chartSections` below, and "`m`-pseudo-coherent
relative to a ring" is `DCAG.PseudoCoherence.IsRelativelyPseudoCoherentFrom`, Tag
065I (1), formalized unconditionally.

**Tag 0CSX itself is not available here and nothing below claims it.** Its proof turns
conditions (2) and (3) into condition (1) using More on Morphisms, Lemmas 0CSN, 0CSP, 09US and
0695, none of which is formalized, and its Remark 0CSW rests on Tag 071Q as above. So the three
conditions are not known to be equivalent in this development; what is defined below is the
notion of Stacks 0CSY, read through the condition of Tag 0CSX the source itself offers for
affine charts.

## Implementation notes

An étale scheme chart is an object of `AlgebraicGeometry.Space.SmallEtale`, the small étale
site of Tag 03ED, rather than a pair of an object of the big fppf site and a proof of the
chart condition: the scheme of the chart is then `AlgebraicGeometry.Space.chartScheme`, its
ring of regular functions is `AlgebraicGeometry.Space.structurePresheaf` at the chart — the two
being `Scheme.Γ` of the same scheme, definitionally — and the morphism of charts is a morphism
`g` of the big fppf site together with the commutation of its triangle over `f`. The defining
chart condition of `AlgebraicGeometry.Space.IsLocallyOfFiniteType` is applied at exactly that
square, which is what makes `g` locally of finite type on schemes; with the two charts affine,
`AlgebraicGeometry.HasRingHomProperty.appTop` turns that into `RingHom.FiniteType` of the map
of section rings, which is by definition the `Algebra.FiniteType` instance that Tag 065I
consumes. No finiteness hypothesis is therefore imposed beyond the source's own "`f` is
locally of finite type".

The `𝒪_X(U)`-module structure on `RΓ(U, E)` is not imposed either: evaluation of a sheaf of
modules at an object of a ringed site takes values in modules over the ring of sections there,
so `DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.derivedSections` already lands in
`D(𝒪_X(U))`.

The module universe is `u`, the universe of the structure rings. This is forced twice over:
`AlgebraicGeometry.Space.derivedCategoryB_singleFunctor_obj` — which places the degree-zero
complex of a quasi-coherent module in `D_QCoh(𝒪_X)`, and so is what parts (3) and (4) are
stated through — is available only there, and Tag 065I is stated for a ring and an algebra
in one universe.

The derived categories are the ones of `CategoryTheory.HasDerivedCategory.standard`, made a
local instance as in `library/SchemeTheory/MoreOnMorphisms/PseudoCoherent/Relative.lean`.

## References

* [Stacks Project, Tag 0CSY](https://stacks.math.columbia.edu/tag/0CSY)
* [Stacks Project, Tag 0CSX](https://stacks.math.columbia.edu/tag/0CSX)
* [Stacks Project, Tag 0CSW](https://stacks.math.columbia.edu/tag/0CSW)
* [Stacks Project, Tag 0CSV](https://stacks.math.columbia.edu/tag/0CSV)
* [Stacks Project, Tag 065I](https://stacks.math.columbia.edu/tag/065I)
* [Stacks Project, Tag 09UI](https://stacks.math.columbia.edu/tag/09UI)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 071X](https://stacks.math.columbia.edu/tag/071X)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 03XF](https://stacks.math.columbia.edu/tag/03XF)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-! ### Derived sections over an étale chart -/

/-- **`RΓ(U, -)` exists on an algebraic space**: sections of `𝒪_X`-modules over an étale chart
`U`, followed by localization, have an unbounded right derived functor, with no hypothesis
beyond `X` being an algebraic space.

Sections at an object of a ringed site are left exact and additive, and every complex of
`𝒪_X`-modules admits a quasi-isomorphism to a K-injective complex
(`AlgebraicGeometry.Space.exists_quasiIso_isKInjective_modules`), which is what the derived
functor is computed by. -/
theorem hasRightDerivedFunctor_chartSections (U : SmallEtale B S hS X) :
    Functor.HasRightDerivedFunctor
      (DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homotopySections.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)) U)
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X hX) (ComplexShape.up ℤ)) :=
  have := (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u + 1, u + 1, u + 1, u + 1, u + 1, u + 1}
    (DCAG.Cohomology.HypercohomologyEdge.HomologyComparison.homotopySections.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O)) U)
    (exists_quasiIso_isKInjective_modules B S hS X hX)).1
  Functor.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor _ _

end AlgebraicGeometry.Space

end
