/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpaceRationalFunctionChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseOpenChartSubspace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicAffineOpenSeparated
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AlgebraSheafImageQuasicoherent
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Embedded
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Local
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.LocallyFinite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DimensionEtaleInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleSchematicLocus
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Normalization
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import Preliminaries.Topology.Sober.SurjectionComponents
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeRestriction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.SheavesOfModules.MeromorphicGenericPointDecomposition.Coproduct
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SliceAffineComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions

/-!
# A rational function is a meromorphic function

Let `X` be an algebraic space over a scheme `S` satisfying the three hypotheses of Stacks
0ENA — every weakly associated point has codimension `0`, the irreducible components are
locally finite, and the codimension-zero points are representable by monomorphisms from
fields — and let `P` be a presentation of its schematic locus at the codimension-zero points.

This file builds the canonical ring homomorphism

`R(X) ⟶ Γ(X, 𝒦_X)`

from the rational functions of Stacks 0EMP to the meromorphic functions, and proves that it is
**injective**.

The construction rests on one observation: every dense open subspace of `X` contains a *generic
chart* for `P` in the sense of
`AlgebraicGeometry.Space.CodimensionZeroPresentation.IsGenericChart`, namely a dense Zariski
open of the chart presenting the schematic locus.  A meromorphic function is determined by, and
may be prescribed as, its value at such a chart, so a rational function represented by a
morphism `ν` on a dense open subspace `W` is sent to the unique meromorphic function whose
value at a generic chart `C` inside `W` is the image in `𝒦_X(C)` of the coordinate of `ν`
at `C`.

## Main definitions

* `AlgebraicGeometry.Space.GenericChartIn` is a generic chart together with a factorization of
  its structure morphism through a given subfunctor of `X`, and
  `AlgebraicGeometry.Space.chosenGenericChart` is a choice of one inside a dense open subspace.
* `AlgebraicGeometry.Space.chartCoord` is the coordinate, at an étale chart lying in a
  subfunctor `W`, of a morphism from `W` to the relative affine line.

## Implementation notes

The data produced by shrinking a chart into a dense open subspace is packaged as the structure
`AlgebraicGeometry.Space.GenericChartIn` rather than returned as an iterated existential: the
construction of `AlgebraicGeometry.Space.meromorphicOfPartial` has to *choose* that data and
then refer to four of its components, which through `Exists.choose` would mean four nested
`choose_spec` projections at every use.  The existential form is recorded as
`AlgebraicGeometry.Space.exists_isGenericChart_factoring`.  The structure carries two properties
beyond being a generic chart — that the structure morphism is an open immersion and that its
point set is dense — because both come out of the construction and both are needed for
injectivity, where the subfunctor cut out by the chart has to be exhibited as a dense open
subspace.

`AlgebraicGeometry.Space.chartCoord` does not take the factorization equation as an argument,
only the factorizing morphism: the coordinate makes sense without it, and the equation is what
makes the morphism *unique*, by `AlgebraicGeometry.Space.factor_unique`.  That uniqueness is the
engine of `AlgebraicGeometry.Space.val_eq_chartCoord`: the two ways of mapping `U ×_X C` into
the domain — through `U` and through the generic chart `C` — agree because the inclusion of the
domain is a monomorphism, which is why the value at an arbitrary chart `U` is forced by the
value at `C`.

The ring structure on `AlgebraicGeometry.Space.rationalFunctions` is available only through the
characterization `AlgebraicGeometry.Space.rationalFunctionsRing`, which for representatives on
a common dense open subspace supplies a representative of the sum and of the product whose
coordinates are the pointwise sum and product.  The ring axioms are therefore checked by
comparing the two sides at a single generic chart, where
`AlgebraicGeometry.Space.CodimensionZeroPresentation.IsGenericChart.bijective_val_genericChart`
makes that comparison faithful.  Note that the instance on
`AlgebraicGeometry.Space.rationalFunctions` *is* the ring produced by that characterization, so
its `Exists.choose_spec` does speak about the instance; even so each ring axiom first transports
its statement to an explicit representative and only then rewrites, so that the operations
coming from `choose_spec` are never matched syntactically against the ones in the goal.

## References

* [Stacks Project, Tag 0ENA](https://stacks.math.columbia.edu/tag/0ENA)
* [Stacks Project, Tag 0EMP](https://stacks.math.columbia.edu/tag/0EMP)
* [Stacks Project, Tag 0EMM](https://stacks.math.columbia.edu/tag/0EMM)
* [Stacks Project, Tag 0EN3](https://stacks.math.columbia.edu/tag/0EN3)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Zariski opens of an open immersion chart -/

/-- The inclusion of a Zariski open of an object of the big fppf site of `S` is an open
immersion of presheaves. -/
theorem isOpenImmersion_yoneda_map_openSubHom (A : BigFppfOver B S hS)
    (O : ((BigFppfOver.toScheme B S hS).obj A).Opens) :
    IsOpenImmersion B S hS (yoneda.map (openSubHom A O)) := by
  refine presheaf_yoneda_map_of_inverseImage B S hS inferInstance (openSubHom A O) ?_
  rw [toScheme_map_openSubHom]
  exact inferInstanceAs (AlgebraicGeometry.IsOpenImmersion O.ι)

/-- A Zariski-open chart of an open immersion chart is again an open immersion chart. -/
theorem isOpenImmersion_openChart {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (C : SmallEtale B S hS F) (hC : IsOpenImmersion B S hS C.1.hom)
    (O : (chartScheme C).Opens) :
    IsOpenImmersion B S hS (openChart B S hS F C O).1.hom := by
  change IsOpenImmersion B S hS (yoneda.map (openSubHom C.obj.left O) ≫ C.1.hom)
  exact isOpenImmersion_comp B S hS _ _ (isOpenImmersion_yoneda_map_openSubHom _ O) hC

end AlgebraicGeometry.Space

end
