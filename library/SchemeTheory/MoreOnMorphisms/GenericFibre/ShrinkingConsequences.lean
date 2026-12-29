/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ShrinkingConsequences.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.GenericFibre.GenericResidueField
public import SchemeTheory.MoreOnMorphisms.GenericFibre.ConnectedAfterShrinking
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricallyConnectedFibres
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstant
public import SchemeTheory.MoreOnMorphisms.GenericFibre.GeometricComponentCountConstructible
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.ComponentCount
public import SchemeTheory.LimitsOfSchemes.IntegralFamily
public import SchemeTheory.MoreOnMorphisms.ConnectedComponentSection.GeneralizationStableLocus
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.FromGenericFibreIrreducibility
public import Preliminaries.Tags.StacksAttribute

/-!
# Connected components and geometrically irreducible fibres, unconditionally

The results of Stacks chapter 37 sections 28 and 29 were proved carrying two hypotheses that
their sources do not have: the conclusion of Tag 0559, and stability of the locus `X⁰` under
generalization. Both are now theorems, so this file states each of those results with the
hypotheses of its source and nothing more.

## Main results

* `AlgebraicGeometry.exists_etaleNeighborhood_geometricallyIntegral` (Tag 057J)
* `AlgebraicGeometry.exists_finite_over_smooth` (Tag 057K)

## Implementation notes

The statements are the `Prop`s the conditional results were phrased against, so each proof here
is one application. Those `Prop`s were checked clause by clause against the `statement_latex` of
the corresponding row of the Stacks source before the tags were placed; in particular Tag 055Q
is recorded on the form whose reducedness hypothesis is about the single fibre over the chosen
point, matching its source, rather than on the form assuming every fibre reduced.

Tag 0554, which Tags 055A and 055B were also stated conditionally on, is discharged by
`AlgebraicGeometry.irreducibleComponentsLowerBoundAfterShrinking`.
-/

@[expose] public section

open CategoryTheory Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 057J.** A geometrically irreducible open in a fibre of a normal,
finitely presented morphism spreads, after an affine elementary étale base change, to a
quasi-compact open with geometrically integral fibres. -/
@[stacks 057J]
theorem exists_etaleNeighborhood_geometricallyIntegral : GeometricallyIrreducibleFibreSpreads.{u} :=
  geometricallyIrreducibleFibreSpreads_of_geometricallyIrreducibleAfterShrinking
    geometricallyIrreducibleAfterShrinking
    locusStableUnderGeneralization

/-- **Stacks Project, Tag 057K.** A morphism locally of finite type is, in elementary étale
neighbourhoods of a point and of its image, finite over a smooth morphism of relative dimension
the dimension of the fibre at that point, with geometrically integral fibres and purely
transcendental residue field extension; and the finite morphism is of finite presentation as
soon as the original one is. -/
@[stacks 057K]
theorem exists_finite_over_smooth : LocallyFiniteOverSmooth.{u} :=
  locallyFiniteOverSmooth_of_geometricallyIrreducibleAfterShrinking
    geometricallyIrreducibleAfterShrinking
    locusStableUnderGeneralization

end AlgebraicGeometry

end
