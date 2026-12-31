/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/DualOfAPerfectComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.QuasicoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.QuasiCompactBounded
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.InternalHom.PerfectDual
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RingedSiteComparison
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.MappingConeDegreewiseIso
public import Preliminaries.DerivedCategories.StrictlyPerfectRestrictionOfLE
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.KoszulPushforward
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen

/-!
# The dual of a perfect complex on a scheme

Let `X` be a scheme and let `K` be a perfect object of `D(𝒪_X)`. The **dual** of `K` is
`K^∨ = R𝓗om(K, 𝒪_X)`, the derived internal Hom into the structure sheaf placed in degree zero,
read off the ringed site of opens of `X` (`DCAG.SheafOfModules.derivedDual`). Then `K^∨` is
again perfect, its cohomology sheaves are quasi-coherent, and it is bounded above when `X` is
quasi-compact (part of [Stacks, Tag 08DQ]).

## Main results

* `DCAG.DerivedQCoh.isPerfect_derivedDual`: the dual of a perfect object of `D(𝒪_X)` is
  perfect.
* `DCAG.DerivedQCoh.isQuasicoherent_homology_derivedDual`: its cohomology sheaves are
  quasi-coherent.
* `DCAG.DerivedQCoh.exists_isLE_derivedDual`: on a quasi-compact scheme the dual is bounded
  above.

## References

* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08G5](https://stacks.math.columbia.edu/tag/08G5)
* [Stacks Project, Tag 08E5](https://stacks.math.columbia.edu/tag/08E5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.DerivedQCoh

attribute [local instance 100000] HasDerivedCategory.standard

/-- The dual of a perfect object of `D(𝒪_X)` is perfect. -/
theorem isPerfect_derivedDual (X : Scheme.{u}) (K : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace)
      (DCAG.SheafOfModules.derivedDual X.sheaf K) :=
  (DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSite X.toRingedSpace _).2
    (DCAG.SheafOfModules.isPerfect_derivedDual X.sheaf K
      ((DCAG.Cohomology.PerfectComplexes.isPerfect_iff_ringedSite X.toRingedSpace K).1 hK))

/-- The dual of a perfect object of `D(𝒪_X)` has quasi-coherent cohomology sheaves. -/
theorem isQuasicoherent_homology_derivedDual (X : Scheme.{u}) (K : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) (i : ℤ) :
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      (DCAG.SheafOfModules.derivedDual X.sheaf K)).IsQuasicoherent :=
  AlgebraicGeometry.isQuasicoherentDerived_of_isPseudoCoherent X
    (DCAG.SheafOfModules.derivedDual X.sheaf K)
    (DCAG.Cohomology.TorAmplitude.isPseudoCoherent_of_isPerfect
      (DCAG.SheafOfModules.derivedDual X.sheaf K) (isPerfect_derivedDual X K hK)) i

/-- On a quasi-compact scheme the dual of a perfect object of `D(𝒪_X)` lies in cohomological
degrees `≤ b` for some `b`. -/
theorem exists_isLE_derivedDual (X : Scheme.{u}) [CompactSpace X]
    (K : DerivedCategory X.Modules)
    (hK : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := X.toRingedSpace) K) :
    ∃ b : ℤ, (DCAG.SheafOfModules.derivedDual X.sheaf K).IsLE b :=
  DCAG.AlgebraicGeometry.PerfectCohomology.exists_isLE_of_isPerfect X _
    (isPerfect_derivedDual X K hK)

end DCAG.DerivedQCoh
