/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/OpenSubspaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenFiltrationSeparatedNeighbourhoods
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import Mathlib.Algebra.MvPolynomial.Expand
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
public import SchemeTheory.GroupoidSchemes.Spaces.QuotientSheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineFlatChartDescent
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.CommutativeAlgebra.ChangeOfRings.ExtendScalarsRingIso
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.KProjective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomologicalComplexBiprod
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.Algebra.Homology.HomotopyCategory.SingleFunctors
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Preliminaries.MoreOnAlgebra.Locality
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Mathlib.CategoryTheory.EquivalenceRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientSheafAlgebraic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleQuotientPresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.SetTheory.Monomorphism
public import Preliminaries.SetTheory.Pullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteLocalSurjectivity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Continuous
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionCoverRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings

/-!
# Open subspaces of a thickening of algebraic spaces

Let `G ⊂ X` be a thickening of algebraic spaces over a scheme `S`, that is a closed subspace
whose inclusion is surjective on points. Every open subspace `U ⊂ G` is the inverse image of a
unique open subspace `U' ⊂ X`, that is `U = G ×_X U'`. This is Stacks 05ZP; in the notation of
the source `G` is `X` and `X` is `X'`.

## Main results

* `AlgebraicGeometry.Space.isHomeomorph_pointsMap_ι_of_isThickening`: the inclusion of a
  thickening is a homeomorphism on the point spaces of Stacks 03BU.

## Implementation notes

The cartesian condition `U = G ×_X U'` is recorded as the equality of subfunctors
`U'.preimage G.ι = U`, Mathlib's `CategoryTheory.Subfunctor.preimage`. That the inverse-image
subfunctor *is* the fibre product is Stacks 083Q,
`CategoryTheory.Subfunctor.isPullback_preimage`, and
`AlgebraicGeometry.Space.exists_isOpenSubspace_isPullback_ι_of_isThickening` spells the square
out. Phrasing the condition as an equality of subfunctors rather than as "some cartesian
square" is what makes the uniqueness clause of the source a plain `ExistsUnique`.

**Departure from the source's proof route.** The source takes `U'` to be the object of the
spaces-étale site of `X` corresponding to `U → G` under the fundamental equivalence
(76.9.1.1) of the two spaces-étale sites, which is the topological invariance of the
spaces-étale site, Stacks 05ZH, and then observes that `U' → X` is étale and universally
injective, hence an open immersion by Stacks 05W5. That route is **not open here**: Stacks 05ZH
at an arbitrary thickening is available in this library
(`AlgebraicGeometry.Space.isEquivalence_spacesBaseChange_of_isThickening`), but it is proved
*from this theorem* — `AlgebraicGeometry.Space.existsUnique_section_of_isThickening` extends a
section by transporting the open image of a section across the thickening with the theorem
below — so taking it as an input would be circular. Moreover the form of
Stacks 05W5 in this library,
`AlgebraicGeometry.Space.isIso_of_isEtale_of_universallyInjective_of_isSurjective`, concludes
that an étale universally injective *surjective* morphism is an isomorphism rather than that an
étale universally injective morphism is an open immersion.

The route taken here is the restriction of the source's equivalence to the open immersions,
where it is the topological statement and needs nothing from Stacks 05ZH. Open subspaces of an
algebraic space correspond to open subsets of its point space by Stacks 03BZ, part (1)
(`AlgebraicGeometry.Space.openSubspaceOfPoints` and
`AlgebraicGeometry.Space.le_of_range_pointsMap_ι_subset`), the inclusion of a thickening is a
homeomorphism on point spaces — it is a closed immersion, hence an embedding on points by
Stacks 0ABJ, and surjective by definition — and taking inverse images of subspaces matches
taking preimages of point sets on the nose for the subspaces cut out by a set of points
(`AlgebraicGeometry.Space.preimage_openSubspaceOfPoints`). So `U'` is the open subspace cut out
by the image of the point set of `U`, and uniqueness is injectivity of the point-set
correspondence on `X` together with surjectivity of the map on points.

## References

* [Stacks Project, Tag 05ZP](https://stacks.math.columbia.edu/tag/05ZP)
* [Stacks Project, Tag 05ZK](https://stacks.math.columbia.edu/tag/05ZK)
* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
* [Stacks Project, Tag 0ABJ](https://stacks.math.columbia.edu/tag/0ABJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Thickenings

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Inverse images of the subspaces cut out by a set of points -/

/-- The inverse image of the subfunctor cut out by a set of points is the subfunctor cut out by
the preimage of that set: a section of the source lands in the inverse image exactly when all
of its points are carried into the set. -/
alias preimage_openSubspaceOfPoints := preimage_openSubspaceOfPoints'

/-! ### Open subspaces of a thickening -/

variable {X : AlgebraicSpaces B S hS} {G : Subfunctor X.1}

/-- The inclusion of a thickening of an algebraic space over `S` is a homeomorphism on the
point spaces of Stacks 03BU: it is a closed immersion, hence an immersion, hence an embedding
on points by Stacks 0ABJ, and it is surjective on points by the definition of a thickening. -/
theorem isHomeomorph_pointsMap_ι_of_isThickening (hG : IsThickening B S hS X G) :
    IsHomeomorph (pointsMap B S hS G.toFunctor G.ι) :=
  isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨isEmbedding_pointsMap_of_isImmersion B S hS X.2 G.ι
      (isImmersion_of_isClosedImmersion B S hS hG.1.2), hG.2⟩

end AlgebraicGeometry.Space

end
