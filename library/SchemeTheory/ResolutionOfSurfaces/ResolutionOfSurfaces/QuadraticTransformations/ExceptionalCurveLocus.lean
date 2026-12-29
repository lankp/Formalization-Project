/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/QuadraticTransformations/ExceptionalCurveLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.PropertiesOfSchemes.Regular
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import SchemeTheory.Divisors.ExceptionalCartier
public import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.QuotSMulTop
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.Topology.LocallyClosed
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.MorphismsOfSchemes.Closure.DenseOpenImmersion
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import SchemeTheory.Varieties.Geometric.BirationalIsomorphismLocus
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.SurjectiveOnStalks
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import Mathlib.RingTheory.Unramified.Locus
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Local
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Unramified.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.Homology
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.Augment
public import Mathlib.Algebra.Homology.Homotopy
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingAugmentation
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportClosedSubset.AugmentationInvertedByDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.CohomologyOfSheaves.Perfect.SupportedCohomology
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ExactFunctorDerivedHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Functor.Derived.RightDerived
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackLeftExact
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.UnboundedTriangle
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.PushforwardAndRestriction
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.SupportedSectionsCanonicalMaps
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.Divisors.DivisorPicardClass
public import SchemeTheory.Divisors.PicardUFD.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.NormalSheaf
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Divisors.Immersion
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.ModulesOnSites.RingedSite
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
public import SchemeTheory.MorphismsOfSchemes.Conormal.IsoSquare
public import SchemeTheory.ConstructionsOfSchemes.Conormal.Charts
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.NormalCone.Functoriality.AffineChartMap
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import SchemeTheory.MorphismsOfSchemes.Conormal.IdealLift
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineSections
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The exceptional curve lies in the isomorphism locus

This file carries out the last steps of the proof of
[Stacks, Tag 0C5R](https://stacks.math.columbia.edu/tag/0C5R) (Resolution of Surfaces, Lemma
54.17.1) on top of the quasi-finiteness along the exceptional curve established in
`QuasiFiniteAlongExceptionalCurve.lean`.

The source's argument runs as follows. Let `f : X ⟶ Y` be a proper birational morphism of
integral Noetherian schemes regular of dimension two, let `V ⊆ Y` be the maximal open over which
`f` is an isomorphism, and pick a closed point `y ∉ V` (step 1). Blow up `y` to get
`b : Y' ⟶ Y`, dominate the resulting rational map by a chain of blowups (step 2,
[Stacks, Tag 0C5H]), and reduce to the case of a single blowup `π : X' ⟶ X` at a closed point
`x` above `y`, with exceptional curve `E ⊆ X'`. The composite `E ⟶ X' ⟶ Y'` lands in the
exceptional curve `E' ⊆ Y'` of `b`, and either it is constant — in which case
[Stacks, Tag 0C5J] contracts `E` and factors `f` through `b` — or it is an isomorphism onto `E'`
(step 3), and then the conormal comparison map is nonzero, `f'` is unramified and hence
quasi-finite along `E` (step 4), and item (4) of [Stacks, Tag 0BFP] forces `y ∈ V` against its
choice (step 5).

## Main results

* `DCAG.ResolutionOfSurfaces.exists_maximal_isomorphism_open` — the maximal open over which a
  morphism is an isomorphism exists, being an isomorphism being Zariski local on the target.

## What is and is not proved

Everything in this file is proved outright, with the single exception of
`DCAG.ResolutionOfSurfaces.ConormalSequenceSecondArrow`, the second arrow of
[Stacks, Tag 067L], which is threaded through from
`QuasiFiniteAlongExceptionalCurve.lean` exactly as in the other files of this directory. It is
quantified over every triangle of immersions of schemes and mentions none of the objects of Tag
0C5R, so it is not a disguised form of anything proved here.

**No `@[stacks 0C5R]` attribute is placed in this file**, because the statement of that tag —
`DCAG.ResolutionOfSurfaces.FactorsAsPointBlowups Y Set.univ X f` — is not reached. What is
still missing, on top of what this file provides, is exactly the `step` hypothesis of
`DCAG.ResolutionOfSurfaces.factorsAsPointBlowups_of_pointBlowupStep`, and for that:

* the induction on the length of the chain of [Stacks, Tag 0C5H] which reduces step 2 to a
  single blowup `π : X' ⟶ X` (the tag itself is
  `DCAG.ResolutionOfSurfaces.exists_pointBlowupChain_resolving_partialMap_of_dim_two`, with
  [Stacks, Tag 0AGT], [Stacks, Tag 0AHI] and the [Stacks, Tag 0BX7] plus [Stacks, Tag 081T]
  reduction all discharged);
* the data this file consumes as hypotheses, produced from that reduction: that the exceptional
  curve of the blowup of a regular surface at a closed point is an exceptional curve of the first
  kind presented as `𝐏¹_k` (the globalization of [Stacks, Tag 0AGR] and [Stacks, Tag 0C5K]), and
  that the fibre of `b` over `y` is its exceptional curve;
* the dichotomy of step 3 itself, that a morphism `E ⟶ E'` of copies of `𝐏¹_k` is either
  constant or an isomorphism, for which
  `DCAG.ResolutionOfSurfaces.isIso_of_isFinite_of_isBirational_of_iso_projectiveLineProj` is
  the non-constant half;
* the bookkeeping for which the source says "some details omitted": that the measure `μ` of the
  factor `ψ` is strictly smaller than that of `f`.

## References

* [Stacks Project, Tag 0C5R](https://stacks.math.columbia.edu/tag/0C5R)
* [Stacks Project, Tag 0BFP](https://stacks.math.columbia.edu/tag/0BFP)
* [Stacks Project, Tag 0C5J](https://stacks.math.columbia.edu/tag/0C5J)
* [Stacks Project, Tag 0C5H](https://stacks.math.columbia.edu/tag/0C5H)
* [Stacks Project, Tag 067L](https://stacks.math.columbia.edu/tag/067L)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.ResolutionOfSurfaces

/-- **The maximal open over which a morphism is an isomorphism exists**: the property of being
an isomorphism is Zariski local on the target, so the supremum of all opens over which the
restriction is an isomorphism is again such an open. -/
@[sga "3 VIB 2.1" "special case"]
public theorem exists_maximal_isomorphism_open {X Y : Scheme.{u}} (f : Y ⟶ X) :
    ∃ U : X.Opens, IsGreatest {V : X.Opens | IsIso (f ∣_ V)} U := by
  let U : X.Opens := sSup {V : X.Opens | IsIso (f ∣_ V)}
  refine ⟨U, ?_, fun V hV => le_sSup hV⟩
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict
    (P := MorphismProperty.isomorphisms Scheme)
  intro x
  obtain ⟨V, hV, hxV⟩ := TopologicalSpace.Opens.mem_sSup.mp x.2
  refine ⟨U.ι ⁻¹ᵁ V, hxV, ?_⟩
  rw [(MorphismProperty.isomorphisms Scheme).arrow_mk_iso_iff
    (morphismRestrictRestrict f U (U.ι ⁻¹ᵁ V))]
  change IsIso (f ∣_ U.ι ''ᵁ U.ι ⁻¹ᵁ V)
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.mpr (le_sSup hV)]
  exact hV

end DCAG.ResolutionOfSurfaces

end
