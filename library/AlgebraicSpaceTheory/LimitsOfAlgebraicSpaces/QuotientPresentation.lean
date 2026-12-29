/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/QuotientPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import Preliminaries.SetTheory.Topologies.Etale
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation

/-!
# The quotient presentation of a limit of algebraic spaces

For a cofiltered inverse system of algebraic spaces over `S` whose transition morphisms are
affine, the quotient of the limiting étale equivalence relation is canonically the limit
sheaf. Concretely, a surjective étale atlas `U₀ → X₀` of one stage pulls back to an atlas
`U = lim (U₀ ×_{X₀} X_i)` of the limit, its kernel pair `R` is an étale equivalence relation,
and the induced map `U/R → lim X_i` is an isomorphism of fppf sheaves.

## Implementation notes

The atlas `U` is built as the limit of the pullbacks `U₀ ×_{X₀} X_i` and `R` as the limit of
their kernel pairs; the cartesian-square conclusions characterize both, so no cardinality
hypothesis on the index category is needed. Surjectivity of `U → lim X_i` is expressed as an
epimorphism of fppf sheaves, and the quotient is identified with the limit by checking that
the comparison map out of the presheaf quotient is locally bijective.

The system of stages `AlgebraicGeometry.Space.exists_pullbackStages_of_affine_transition` is
stated for an arbitrary object of the site, not only an affine one as in
`AlgebraicGeometry.Space.AffineChartSystem`, and gives the atlas and the relation as limits of
schemes rather than only as vertices of cartesian squares.

## References

* [Stacks Project, Tag 07SG](https://stacks.math.columbia.edu/tag/07SG)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : AlgebraicGeometry.BigFppfSite.{u}) (S : Scheme.{u})
  (hS : B.Contains S)

private instance schemeCutoff_hasFiniteLimits : HasFiniteLimits B.Schemes :=
  hasFiniteLimits_of_hasTerminal_and_pullbacks

private instance bigFppfOver_hasFiniteLimits : HasFiniteLimits (BigFppfOver B S hS) :=
  inferInstance

private instance pointsFunctor_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan (BigFppfOver.toOver B S hS) := by
  let : PreservesFiniteLimits B.inclusion :=
    preservesFiniteLimits_of_preservesTerminal_and_pullbacks B.inclusion
  let : PreservesFiniteLimits (BigFppfOver.toOver B S hS) :=
    PreservesFiniteLimits.overPost (F := B.inclusion) (X := B.obj hS)
  infer_instance

/-- The functor `BigFppfOver.toOver` is full: it is `Over.post` of the inclusion of the site's
schemes, which is fully faithful. -/
local instance : (BigFppfOver.toOver B S hS).Full :=
  inferInstanceAs ((Over.post (X := B.obj hS) B.inclusion).Full)

/-- The functor `BigFppfOver.toOver` is faithful: it is `Over.post` of the inclusion of the site's
schemes, which is fully faithful. -/
local instance : (BigFppfOver.toOver B S hS).Faithful :=
  inferInstanceAs ((Over.post (X := B.obj hS) B.inclusion).Faithful)

end AlgebraicGeometry.Space

end
