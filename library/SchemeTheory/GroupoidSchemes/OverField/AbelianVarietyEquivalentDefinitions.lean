/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/AbelianVarietyEquivalentDefinitions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Groupoids.GroupActionRelation
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Preliminaries.Categories.Abelian.DeltaFunctor.Precomp
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.SheavesOfModules.SymmetricSituation.DegreeOnePiece
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import Preliminaries.Topology.Spectral.ConstructiblyClosedStable
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.Invertible
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyComparison.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjInvertibleLocus.Locality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.ClosedSubschemeProjQuotient.Saturation
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.InvertiblePullbackFlat.FiberChart
public import SchemeTheory.Divisors.InvertiblePullbackFlat.Stalks
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.RelativeProjGradedIdeal.ClosedSubscheme
public import SchemeTheory.Divisors.TensorComparison
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.GroupoidSchemes.Differentials
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
public import SchemeTheory.GroupoidSchemes.OverField.Irreducible
public import SchemeTheory.LimitsOfSchemes.EilenbergWattsHypotheses
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.LimitsOfSchemes.InvertibleUnconditional
public import SchemeTheory.LimitsOfSchemes.RestrictPullbackCoherence
public import SchemeTheory.MoreOnFlatness.Divisors.EtaQuasicoherent
public import SchemeTheory.MoreOnMorphisms.Morphisms.Affine.QuasiAffineQuasiFinite
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageValuativeDiagram
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FiniteType.NoetherianSource
public import SchemeTheory.MorphismsOfSchemes.Flat.ClosedSubscheme
public import SchemeTheory.MorphismsOfSchemes.HProjective.AmpleBase
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FiniteOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.SeparatedFiniteType
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.Immersion
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.CanonicalSymSurjective
public import SchemeTheory.MorphismsOfSchemes.Smooth.EtaleAffineSpace
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.FiniteSet
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.MulSecInjective
public import SchemeTheory.Varieties.ClosedCoverGlue.Basic
public import SchemeTheory.Varieties.ComponentDegrees.Basic
public import SchemeTheory.Varieties.LiftInvertible.Surjective
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# Equivalent definitions of an abelian variety

Let `k` be a field and let `A` be a group scheme over `k`. Choose one property from each of

* projective, proper,
* geometrically irreducible, irreducible, geometrically connected, connected,
* smooth, geometrically reduced.

Each of the sixteen choices characterizes abelian varieties. The weakest is proper, connected and
geometrically reduced, the strongest projective, geometrically irreducible and smooth.

## Main results

* `geometricallyIrreducible_of_connectedSpace`: a connected group scheme over a field is
  geometrically irreducible.
* `isAbelianVariety_of_isProper_of_connectedSpace_of_geometricallyReduced`: a proper, connected,
  geometrically reduced group scheme over a field is an abelian variety.
* `smooth_of_isAbelianVariety`: an abelian variety is smooth.

## References

* [Stacks Project, Tag 0H2U](https://stacks.math.columbia.edu/tag/0H2U)
* [Stacks Project, Tag 0BFC](https://stacks.math.columbia.edu/tag/0BFC)
* [Stacks Project, Tag 03RO](https://stacks.math.columbia.edu/tag/03RO)
* [Stacks Project, Tag 03RP](https://stacks.math.columbia.edu/tag/03RP)
* [Stacks Project, Tag 0BFA](https://stacks.math.columbia.edu/tag/0BFA)
* [Stacks Project, Tag 0B7Q](https://stacks.math.columbia.edu/tag/0B7Q)
* [Stacks Project, Tag 047M](https://stacks.math.columbia.edu/tag/047M)
* [Stacks Project, Tag 038K](https://stacks.math.columbia.edu/tag/038K)
* [Stacks Project, Tag 01WC](https://stacks.math.columbia.edu/tag/01WC)
* [Stacks Project, Tag 056T](https://stacks.math.columbia.edu/tag/056T)
-/

public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits
open scoped CategoryTheory.MonObj

universe u

namespace AlgebraicGeometry

open CartesianMonoidalCategory

/-- A connected group scheme over a field is geometrically irreducible. -/
@[ega "IV 15.6.10" "special case",
  sga "3 IX 5.5" "special case",
  sga "3 VIA 2.4" "(i), special case",
  sga "3 VIA 2.6.5" "(ii), special case"]
theorem geometricallyIrreducible_of_connectedSpace
    (k : Type u) [Field k] (A : Over (Spec (.of k))) [GrpObj A]
    [ConnectedSpace A.left] :
    GeometricallyIrreducible A.hom := by
  have : IrreducibleSpace A.left := irreducibleSpace_of_connectedSpace A
  have hred := geometricallyIrreducible_nilradical_of_irreducibleSpace k A
  refine ⟨fun K _ g Z _ _ hpull ↦ ?_⟩
  let e : Z ≅ pullback A.hom g := (Over.forget A.left).mapIso hpull.isoOverPullback
  exact e.hom.homeomorph.irreducibleSpace_iff.mpr
    (irreducibleSpace_pullback_of_geometricallyIrreducible_reduction A.hom hred K g)

/-- A proper, connected, geometrically reduced group scheme over a field is an abelian variety. -/
@[sga "3 IX 5.5" "special case"]
theorem isAbelianVariety_of_isProper_of_connectedSpace_of_geometricallyReduced
    (k : Type u) [Field k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsProper A.hom] [ConnectedSpace A.left] [GeometricallyReduced A.hom] :
    IsAbelianVariety k A := by
  have : GeometricallyIrreducible A.hom :=
    geometricallyIrreducible_of_connectedSpace k A
  have : GeometricallyIntegral A.hom :=
    GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible A.hom
  have hIntegral : IsIntegral A.left :=
    GeometricallyIntegral.isIntegral_of_subsingleton (f := A.hom)
  exact
    { toIsProperVariety := (isProperVariety_iff k A.hom).2
        ⟨{ toIsIntegral := hIntegral
           toIsSeparated := inferInstance
           toLocallyOfFiniteType := inferInstance
           toQuasiCompact := inferInstance }, inferInstance⟩
      toGeometricallyIntegral := inferInstance }

/-- An abelian variety over a field is smooth over that field. -/
@[stacks 0BFC,
  ega "IV 15.6.10" "(iii), special case",
  sga "3 VIB 7.8" "special case",
  sga "3 XV 4.6" "special case",
  sga "7 VIII 4.1" "special case"]
theorem smooth_of_isAbelianVariety
    (k : Type u) [Field k] (A : Over (Spec (.of k))) [GrpObj A]
    [IsAbelianVariety k A] : Smooth A.hom :=
  have : GrpObj (Over.mk A.hom) := inferInstanceAs (GrpObj A)
  smooth_of_grpObj A.hom

end AlgebraicGeometry

end
