/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleSheafSpaceCoverCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.IsomorphismLocusOnBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiFinite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafAlgebraic
public import Preliminaries.Categories.Pullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleDescent
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import SchemeTheory.Descent.LocalOnSourceTopologies.Fppf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.Fppf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.EtaleFppfSourceLocalityTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.SeparatedQuasiFiniteDescent
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Pullbacks
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ImmersionQuasiAffineTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SeparatedFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedQuasiFiniteEtaleDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import Preliminaries.Stacks.StructureSheaf
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Limits
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Quotients.CoveringMap
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MoreOnMorphisms.ResidueField
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.Schemes.ResidueFieldEvaluation
public import SchemeTheory.Varieties.SmoothOverField.SeparableClosedPoints
public import Preliminaries.SetTheory.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SurjectivePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty

/-!
# Algebraic spaces in the etale topology

Let `S` be a scheme contained in a chosen big fppf site `B`.  Its underlying category is the
common underlying category of the big fppf and the big etale site of Stacks 03FF, so a
presheaf `F` on the big category over `S` may be asked to be a sheaf for either topology
without any transport: `AlgebraicGeometry.BigFppfSite.toBigEtaleSite` carries `B`'s own cutoff
and covering bound by `rfl`, and `AlgebraicGeometry.etaleTopology B` is a topology on `B`'s own
category of schemes.

Stacks 07WF and Stacks 0BH4 are the two criteria of the section: an *etale* sheaf is already an
algebraic space as soon as it has a diagonal representable by algebraic spaces together with a
surjective smooth cover by a scheme, or a cover by an algebraic space which is representable by
algebraic spaces, surjective and etale.  Their value is that the sheaf hypothesis is only the
etale one; the fppf sheaf condition of Algebraic Spaces, Definition 025Y is part of the
conclusion.

## Implementation notes

The proof is the source's.  With `R = X \times_F X` the kernel pair of the given cover, the fppf
quotient sheaf `X/R` of Stacks 044J is an algebraic space by **Stacks 04S6**, part (1); the two
projections of a kernel pair are flat and locally of finite presentation because the cover is
smooth.  Stacks 06PG and Stacks 046O then make `X \to X/R` surjective with kernel pair `R`
again, and Stacks 0429 (resp. Stacks 042B) makes it smooth (resp. etale), so both `X \to F` and
`X \to X/R` are locally surjective for the etale topology with the same kernel pair.  Stacks
086K identifies their targets, and `F` inherits the algebraic-space condition from `X/R`.

Part (1) of Stacks 04S6 is carried as the explicit hypothesis
`AlgebraicGeometry.Space.QuotientSheafIsAlgebraicSpace` -- the clause the proofs of both tags cite.
What this library has of Stacks 04S6 is conditions (5) and (6), in
`StacksFrontier/AlgebraicGeometry/Spaces/Representable/Bootstrap/FinalBootstrap.lean`, and neither
discharges part (1): both ask the diagonal of the presheaf concluded about to be representable,
which for `X/R` is not available, and both are themselves conditional on condition (3), carried
there as `AlgebraicGeometry.Space.IsBootstrapAlgebraicSpaceAlongFlatSurjection`.  The docstring
of `AlgebraicGeometry.Space.QuotientSheafIsAlgebraicSpace` records in full why condition (3) does
not apply either.  Carrying a clause of Stacks 04S6 as a hypothesis is what that module,
`StacksFrontier/AlgebraicGeometry/Stacks/FlatPresentationRepresentableDiagonal.lean` and
`StacksFrontier/AlgebraicGeometry/Spaces/RepresentableFromDiagonal.lean` already do.

The grant is taken *only* for the quotient sheaf `X/R`, which is an fppf sheaf by construction;
the etale sheaf hypothesis on `F` is what identifies `F` with `X/R`, and no fppf descent for `F`
is assumed anywhere.

The comparison of the two quotients is carried out after composing with
`CategoryTheory.uliftFunctor`, since `CategoryTheory.coequalizer_of_surjection` is stated at the
universe `max v u` of a site with objects in `Type u` and morphisms in `Type v`, while the big
category over `S` has objects in `Type (u + 1)` and morphisms in `Type u`.

## References

* [Stacks Project, Tag 03FF](https://stacks.math.columbia.edu/tag/03FF)
* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
* [Stacks Project, Tag 044J](https://stacks.math.columbia.edu/tag/044J)
* [Stacks Project, Tag 046O](https://stacks.math.columbia.edu/tag/046O)
* [Stacks Project, Tag 0429](https://stacks.math.columbia.edu/tag/0429)
* [Stacks Project, Tag 042B](https://stacks.math.columbia.edu/tag/042B)
* [Stacks Project, Tag 04S6](https://stacks.math.columbia.edu/tag/04S6)
* [Stacks Project, Tag 06PG](https://stacks.math.columbia.edu/tag/06PG)
* [Stacks Project, Tag 086K](https://stacks.math.columbia.edu/tag/086K)
* [Stacks Project, Tag 0CFV](https://stacks.math.columbia.edu/tag/0CFV)
* [Stacks Project, Tag 07WF](https://stacks.math.columbia.edu/tag/07WF)
* [Stacks Project, Tag 0BH4](https://stacks.math.columbia.edu/tag/0BH4)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite DCAG.Groupoids

universe u

namespace AlgebraicGeometry.Space

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site is slow
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance hasPullbacks_presheaf_EtaleSheafSpaceCoverCriterion
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

/-- Fibre products of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance (priority := high) hasPullback_presheaf_EtaleSheafSpaceCoverCriterion
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site is slow
/-- Pullbacks in the slice over a presheaf on the big fppf site over `S` (instance search
times out without this shortcut). -/
local instance hasPullbacks_over_presheaf_EtaleSheafSpaceCoverCriterion
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} :
    HasPullbacks (Over F) := inferInstance

/-- Fibre products in the slice over a presheaf on the big fppf site over `S` (instance
search times out without this shortcut). -/
local instance (priority := high) hasPullback_over_presheaf_EtaleSheafSpaceCoverCriterion
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {X Y Z : Over F} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### The two criteria -/

/-- **Stacks 04S6, part (1)**, carried as an explicit hypothesis: the fppf quotient sheaf of an
equivalence relation of algebraic spaces whose two maps are flat and locally of finite
presentation is an algebraic space.  This is the clause the proofs of Stacks 07WF and
Stacks 0BH4 cite for the algebraicity of `X = U/R`.

It is not implied by what this library carries of Stacks 04S6.  That is conditions (5) and (6)
of the source, `AlgebraicGeometry.Space.isAlgebraicSpace_of_diag_of_flat_chart` and
`AlgebraicGeometry.isAlgebraicSpace_of_relativelyRepresentable_diag_of_flat_scheme_chart`,
and neither applies to a quotient sheaf: both require the diagonal of the presheaf being
concluded about to be representable, which for `U/R` is not available and is of the same order
of difficulty as the conclusion.  Both are moreover themselves conditional on condition (3),
carried there as `AlgebraicGeometry.Space.IsBootstrapAlgebraicSpaceAlongFlatSurjection`, and
condition (3) does not apply either: it needs `U ⟶ U/R` to be representable by algebraic
spaces, which in this library is available only from
`AlgebraicGeometry.Space.relativelyRepresentable_quotientMap_of_isAlgebraicSpace`, gated on the
quotient already being an algebraic space, or from Stacks 0AMP,
`Space.isRepresentableByAlgebraicSpaces_of_comp_of_flat_surjective_unconditional`,
which is downstream of condition (3).  The unconditional quotient-algebraicity results of the
library
(`AlgebraicGeometry.Space.isAlgebraicSpace_quotientSheaf_of_affineBase_unconditional` and the
Stacks 02WW route behind `@[stacks 076M]`) all require the relation to be one of *schemes*, so
they do not cover an equivalence relation of algebraic spaces either.

It does, however, *imply* condition (3), and the two other shapes in which this library carries a
clause of Stacks 04S6: see
`AlgebraicGeometry.Space.isBootstrapAlgebraicSpaceAlongFlatSurjection_of_quotientSheaf`,
`AlgebraicGeometry.Space.theorem04S6Quotient_of_quotientSheaf` and
`AlgebraicGeometry.Stack.bootstrap04S6Spaces_of_quotientSheaf`.  So this is the single statement
to prove, and proving it discharges every carried clause of the tag at once.

Granting it leaves the content of both tags intact.  `quotientSheaf j` is an fppf sheaf by
construction (Stacks 044J), so no fppf descent is assumed for the presheaf `F` of the two
criteria; the étale sheaf hypothesis on `F` is what identifies `F` with `U/R`, and it is
consumed in exactly one place,
`AlgebraicGeometry.Space.iso_of_isLocallySurjective_of_common_kernelPair`. -/
abbrev QuotientSheafIsAlgebraicSpace (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    Prop :=
  letI : HasSheafify (BigFppfOver.topology B S hS) (Type u) := hasSheafify_bigFppfOver B S hS
  ∀ {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : Over Z} (j : PreRelation R U),
    IsAlgebraicSpace B S hS R.left → IsAlgebraicSpace B S hS U.left →
    IsEquivalenceRelation j.target j.source →
    IsFlat B S hS j.target.left → IsLocallyOfFinitePresentation B S hS j.target.left →
    IsFlat B S hS j.source.left → IsLocallyOfFinitePresentation B S hS j.source.left →
    IsAlgebraicSpace B S hS (quotientSheaf j).obj

end AlgebraicGeometry.Space

end
