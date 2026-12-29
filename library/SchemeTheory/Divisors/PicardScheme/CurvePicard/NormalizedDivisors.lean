/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/NormalizedDivisors.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.SectionDivisor
public import SchemeTheory.PicardSchemesOfCurves.TwoAffineCech.NormalizedSection
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import Mathlib.RingTheory.Nullstellensatz
public import Preliminaries.MoreOnAlgebra.Equidimensional.FlatLocal
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceDimension
public import Preliminaries.Topology.Dimension.Krull
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Topology.JacobsonSpace
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.Varieties.Morphisms.Fibres.BertiniFamilyDivisors
public import SchemeTheory.MoreOnMorphisms.BertiniGenericMember
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.Topology.NoetherianSpace
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.Topology.Dimension.ClosedSubsetDimension
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.Varieties.FibreDimension
public import SchemeTheory.Varieties.ClosedPointFinrank
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.RingTheory.Ideal.Cotangent
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.RingTheory.DualNumber
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Smooth.RegularStalk
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import SchemeTheory.Divisors.ZeroSchemeProperties
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MoreOnMorphisms.BertiniPullbackTrivialization
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Ring.Hom.InjSurj
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.RingTheory.MvPolynomial.Localization
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.Topology.Irreducible
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.CodimensionOpen
public import SchemeTheory.MoreOnMorphisms.BertiniFlatFamily
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.HomogeneousRescale
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.UnitRescale
public import SchemeTheory.MoreOnMorphisms.DenseFlatLocus
public import SchemeTheory.MorphismsOfSchemes.Smooth.LocusBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.Length
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Homology.HomologySequence
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.Topology.Spectral.Prespectral
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.LocalEquation
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import Preliminaries.SheavesOfModules.SheafDescent.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.FibreRegularity
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Colimit
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Extension.Presentation.Submersive
public import Mathlib.RingTheory.RingHom.Flat
public import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
public import SchemeTheory.MorphismsOfSchemes.Smooth.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import Mathlib.Algebra.MvPolynomial.Funext
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.Topology
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.LinearAlgebra.GeneralLinearGroup.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import Preliminaries.CommutativeAlgebra.SymmetricPower.Presentation
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistChain.MY
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Comparison
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
public import SchemeTheory.Divisors.NonvanishingLocusRestrict
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.PinnedTwist
public import SchemeTheory.PropertiesOfSchemes.SectionPowerOverOpen.Basic
public import SchemeTheory.PropertiesOfSchemes.StalkwiseGeneration.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.PropertiesOfSchemes.InvertibleRankOneScheme.Basic
public import SchemeTheory.MorphismsOfSchemes.CoproductImmersion
public import Preliminaries.MoreOnAlgebra.PicardUFD.Affine
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import Mathlib.Topology.KrullDimension
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmpleTwist.DegreeOne
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Unramified.Locus
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Unramified.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Unramified.Local
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Unramified.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjChartRatioPullback
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Morphism
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceModuli.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import SchemeTheory.MorphismsOfSchemes.RelativeAmpleAffineBase.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.QuasiProjective
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import SchemeTheory.CohomologyOfSchemes.AmpleClosedImmersion.Converse
public import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
public import SchemeTheory.PicardSchemesOfCurves.PicardScheme.CurvePicard.DegreeComponents

/-!
# Divisors with the same normalized invertible sheaf

Let `X` be a geometrically irreducible smooth proper curve over a field `k` covered by two
affine opens, `A` a `k`-algebra and `X_A ⟶ Spec A` a base change of `X`. If two closed subschemes
`D₁, D₂ ⊂ X_A`, finite locally free over `A` and effective Cartier, have isomorphic invertible
sheaves `𝒪(D₁) ≅ 𝒪(D₂)`, and every fibre of `𝒪(D₁)` has `H¹ = 0` and `dim H⁰ = 1`, then
`D₁ = D₂`. This is the uniqueness half of the proof of [Stacks, Tag 0B9X]: the canonical
section of `𝒪(D₁)` generates `H⁰(X_A, 𝒪(D₁))` freely, so the canonical section of `𝒪(D₂)`
corresponds to a unit multiple of it, and zero schemes of unit multiples agree.

## Main results

* `DCAG.PicardCurve.zeroScheme_smul_of_isUnit`.
* `DCAG.PicardCurve.pullbackGlobalSections_canonicalSection_ne_zero`.
* `DCAG.PicardCurve.eq_of_invertibleSheaf_iso`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry
open DCAG.Divisors (IsEffectiveCartierDivisor IsRelativeEffectiveCartierDivisor invertibleSheaf'
  canonicalSection')
open DCAG.FibreCohomology (fibreCohomology)

universe u

namespace DCAG.PicardCurve

/-- **The zero scheme of a unit multiple of a section is the zero scheme of the section.** -/
theorem zeroScheme_smul_of_isUnit {Y : Scheme.{u}} (M : Y.Modules)
    [SheafOfModules.IsInvertible Y.sheaf.obj Y.ringCatSheaf.property M] (s : Γ(M, ⊤))
    {v : Γ(Y, ⊤)} (hv : IsUnit v) : zeroScheme Y M (v • s) = zeroScheme Y M s := by
  refine congrArg Scheme.IdealSheafData.ofIdeals (funext fun U => congrArg Ideal.span ?_)
  obtain ⟨w, rfl⟩ := hv
  set vU : Γ(Y, U.1) := Y.presheaf.map (homOfLE le_top).op (w : Γ(Y, ⊤))
  set wU : Γ(Y, U.1) := Y.presheaf.map (homOfLE le_top).op ((w⁻¹ : (Γ(Y, ⊤))ˣ) : Γ(Y, ⊤))
  have hvw : wU * vU = 1 := by
    rw [← map_mul, Units.inv_mul, map_one]
  have hmap : M.presheaf.map (homOfLE le_top).op ((w : Γ(Y, ⊤)) • s) =
      vU • M.presheaf.map (homOfLE le_top).op s := Scheme.Modules.map_smul _ _ _ _
  ext a
  simp only [Set.mem_ofPred_eq]
  rw [hmap]
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨vU • φ, by rw [LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨wU • φ, by rw [LinearMap.smul_apply, LinearMap.map_smul, smul_smul, hvw, one_smul]⟩

/-- **The kernel of the residue map at a point of `Spec A` is the point.** -/
theorem ker_preimage_fromSpecResidueField {A : Type u} [CommRing A] (t : Spec (.of A)) :
    RingHom.ker (Spec.preimage ((Spec (.of A)).fromSpecResidueField t)).hom = t.asIdeal := by
  set φ := Spec.preimage ((Spec (.of A)).fromSpecResidueField t)
  have hφ : Spec.map φ = (Spec (.of A)).fromSpecResidueField t := Spec.map_preimage _
  let c : Spec ((Spec (.of A)).residueField t) :=
    IsLocalRing.closedPoint ((Spec (.of A)).residueField t)
  have h1 : Spec.map φ c = t := by rw [hφ, Scheme.fromSpecResidueField_apply]
  have h2 : (Spec.map φ c).asIdeal = Ideal.comap φ.hom c.asIdeal := rfl
  have hc : c.asIdeal = ⊥ := IsLocalRing.maximalIdeal_eq_bot
  rw [congrArg PrimeSpectrum.asIdeal h1.symm, h2, hc, RingHom.ker_eq_comap_bot]

/-- **A section nonzero on the scheme-theoretic fibre at a point is nonzero at a field point
over that prime.** -/
theorem nonzeroAtFieldPoint_of_fiberι {A : Type u} [CommRing A] {XT : Scheme.{u}}
    (fT : XT ⟶ Spec (.of A)) (L : XT.Modules) (s : Γ(L, ⊤)) (t : Spec (.of A))
    (hs : pullbackGlobalSections (fT.fiberι t) L s ≠ 0) :
    DCAG.TwoAffineCech.NonzeroAtFieldPoint fT L s t := by
  set φ := Spec.preimage ((Spec (.of A)).fromSpecResidueField t)
  refine ⟨(Spec (.of A)).residueField t, inferInstance, φ.hom, ker_preimage_fromSpecResidueField t,
    fT.fiber t, fT.fiberToSpecResidueField t, fT.fiberι t, ?_, hs⟩
  have hφ : Spec.map (CommRingCat.ofHom φ.hom) = (Spec (.of A)).fromSpecResidueField t :=
    Spec.map_preimage _
  rw [hφ]
  exact IsPullback.of_hasPullback _ _

/-- The zero ideal sheaf is not an effective Cartier divisor on a nonempty scheme. -/
theorem not_isEffectiveCartierDivisor_bot {Y : Scheme.{u}} [Nonempty Y] :
    ¬ IsEffectiveCartierDivisor (⊥ : Y.IdealSheafData) := by
  intro h
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨U, hU, hyU, b, hb, hgen⟩ :=
    DCAG.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ h y
  obtain rfl : b = 0 := by
    have : b ∈ (⊥ : Y.IdealSheafData).ideal ⟨U, hU⟩ := by
      rw [hgen]
      exact Ideal.mem_span_singleton_self b
    exact (Submodule.mem_bot _).1 this
  have hnt : Nontrivial Γ(Y, U) := (Y.presheaf.germ U y hyU).hom.domain_nontrivial
  exact not_subsingleton _ (isRegular_iff_subsingleton.1 hb)

open DCAG.Divisors (divisorSheaf divisorSheafGlobalSection) in
/-- **The canonical section of a relative effective Cartier divisor is nonzero on every
fibre**, when the family is surjective: its zero scheme on the fibre is the fibre of the
divisor, an effective Cartier divisor on a nonempty scheme ([Stacks, Tag 056Q]). -/
theorem pullbackGlobalSections_canonicalSection_ne_zero {T XT : Scheme.{u}} (fT : XT ⟶ T)
    [Surjective fT] (D : XT.IdealSheafData) (hD : IsRelativeEffectiveCartierDivisor fT D)
    (t : T) :
    pullbackGlobalSections (fT.fiberι t) (divisorSheaf D) (divisorSheafGlobalSection D) ≠ 0 := by
  have : IsEffectiveCartierDivisor D := hD.1
  have : Flat (D.subschemeι ≫ fT) := hD.2
  have hsnd : IsEffectiveCartierDivisor (D.comap (pullback.snd (T.fromSpecResidueField t) fT)) :=
    isEffectiveCartierDivisor_comap_pullback fT _ D hD.1
  have hfib : fT.fiberι t = (pullbackSymmetry fT (T.fromSpecResidueField t)).hom ≫
      pullback.snd (T.fromSpecResidueField t) fT := (pullbackSymmetry_hom_comp_snd _ _).symm
  have hcomap : IsEffectiveCartierDivisor (D.comap (fT.fiberι t)) := by
    have h := DCAG.Divisors.isPullbackDefined_of_flat
      (pullbackSymmetry fT (T.fromSpecResidueField t)).hom _ hsnd
    unfold DCAG.Divisors.IsPullbackDefined at h
    rwa [← Scheme.IdealSheafData.comap_comp, ← hfib] at h
  obtain ⟨x, hx⟩ := fT.surjective t
  have : Nonempty (fT.fiber t) := by
    obtain ⟨y, -⟩ : x ∈ Set.range (fT.fiberι t) := by
      rwa [Scheme.Hom.range_fiberι]
    exact ⟨y⟩
  intro h0
  have hz := DCAG.Divisors.zeroScheme_pullback (fT.fiberι t) (divisorSheaf D)
    (divisorSheafGlobalSection D)
  rw [h0] at hz
  have hz' : AlgebraicGeometry.zeroScheme (fT.fiber t)
      ((Scheme.Modules.pullback (fT.fiberι t)).obj (divisorSheaf D)) 0 = D.comap (fT.fiberι t) :=
    hz.trans (congrArg (fun I => I.comap (fT.fiberι t))
      (DCAG.Divisors.zeroScheme_canonicalSection D))
  rw [AlgebraicGeometry.zeroScheme_zero] at hz'
  rw [← hz'] at hcomap
  exact not_isEffectiveCartierDivisor_bot hcomap

/-- The canonical section of a relative effective Cartier divisor over a surjective affine family
is nonzero at every field point of the base. -/
theorem nonzeroAtFieldPoint_canonicalSection {A : Type u} [CommRing A] {XT : Scheme.{u}}
    (fT : XT ⟶ Spec (.of A)) [Surjective fT] (D : XT.IdealSheafData)
    (hD : IsRelativeEffectiveCartierDivisor fT D) (p : PrimeSpectrum A) :
    DCAG.TwoAffineCech.NonzeroAtFieldPoint fT (DCAG.Divisors.divisorSheaf D)
      (DCAG.Divisors.divisorSheafGlobalSection D) p :=
  nonzeroAtFieldPoint_of_fiberι fT _ _ p (pullbackGlobalSections_canonicalSection_ne_zero fT D hD p)

section Chart

open DCAG.Divisors (divisorSheaf divisorSheafGlobalSection)

variable {k : Type u} [Field k] {X : Scheme.{u}} (fX : X ⟶ Spec (.of k))
  [IsCurve k fX] [GeometricallyIrreducible fX] [Smooth fX] [IsProper fX]
  (U : DCAG.TwoAffineCech.Cover.{u} → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i)
  (hUaff : ∀ i, IsAffineOpen (U i))
  {A : Type u} [CommRing A] [Algebra k A] {XT : Scheme.{u}} (gT : XT ⟶ X)
  (fT : XT ⟶ Spec (.of A))
  (hT : IsPullback gT fT fX (Spec.map (CommRingCat.ofHom (algebraMap k A))))

omit [GeometricallyIrreducible fX] [Smooth fX] in
include hU hUaff hT in
/-- **Two relative effective Cartier divisors with isomorphic normalized invertible sheaves are
equal.** Over an affine base change of the curve, if `𝒪(D₂) ≅ 𝒪(D₁)` and every fibre of
`𝒪(D₁)` has `H¹ = 0` and `dim H⁰ = 1`, then `D₁ = D₂`. -/
theorem eq_of_divisorSheaf_iso (D₁ D₂ : XT.IdealSheafData)
    (hD₁ : IsRelativeEffectiveCartierDivisor fT D₁) (hD₂ : IsRelativeEffectiveCartierDivisor fT D₂)
    (e : divisorSheaf D₂ ≅ divisorSheaf D₁)
    (h1 : ∀ x : Spec (.of A), Module.finrank ((Spec (.of A)).residueField x)
      (fibreCohomology fT (divisorSheaf D₁) x 1) = 0)
    (h0 : ∀ x : Spec (.of A), Module.finrank ((Spec (.of A)).residueField x)
      (fibreCohomology fT (divisorSheaf D₁) x 0) = 1) :
    D₁ = D₂ := by
  have := hD₁.1
  have := hD₂.1
  have := surjective_of_isPullback fX _ gT fT hT
  have : DCAG.Ample.IsInvertibleModule XT (divisorSheaf D₁) :=
    DCAG.Divisors.isInvertible_divisorSheaf D₁
  have : DCAG.Ample.IsInvertibleModule XT (divisorSheaf D₂) :=
    DCAG.Divisors.isInvertible_divisorSheaf D₂
  have hs₁ := nonzeroAtFieldPoint_canonicalSection fT D₁ hD₁
  have hs₂ := nonzeroAtFieldPoint_canonicalSection fT D₂ hD₂
  have h1' := fun x => (finrank_fibreCohomology_congr fT e x 1).trans (h1 x)
  have h0' := fun x => (finrank_fibreCohomology_congr fT e x 0).trans (h0 x)
  set σ₁ := divisorSheafGlobalSection D₁
  set σ₂ := divisorSheafGlobalSection D₂
  set β := (DCAG.Cech.baseRingHom fT ⊤).hom
  obtain ⟨r, hr, -⟩ := DCAG.TwoAffineCech.existsUnique_smul_eq_of_fibres fX U hU hUaff gT fT hT
    (divisorSheaf D₁) h1 h0 σ₁ hs₁ (e.hom.app ⊤ σ₂)
  obtain ⟨r', hr', -⟩ := DCAG.TwoAffineCech.existsUnique_smul_eq_of_fibres fX U hU hUaff gT fT hT
    (divisorSheaf D₂) h1' h0' σ₂ hs₂ (e.inv.app ⊤ σ₁)
  have key : σ₂ = β (r * r') • σ₂ :=
    calc σ₂ = e.inv.app ⊤ (e.hom.app ⊤ σ₂) := (Scheme.Modules.app_inv_app e ⊤ σ₂).symm
      _ = e.inv.app ⊤ (β r • σ₁) := by rw [← hr]
      _ = β r • e.inv.app ⊤ σ₁ := Scheme.Modules.Hom.app_smul _ _ _
      _ = β r • (β r' • σ₂) := by rw [← hr']
      _ = β (r * r') • σ₂ := by rw [smul_smul, map_mul]
  obtain ⟨a, -, ha⟩ := DCAG.TwoAffineCech.existsUnique_smul_eq_of_fibres fX U hU hUaff gT fT hT
    (divisorSheaf D₂) h1' h0' σ₂ hs₂ σ₂
  have hrr : r * r' = 1 := (ha _ key).trans (ha 1 (by rw [map_one, one_smul] : σ₂ = β 1 • σ₂)).symm
  have hunit : IsUnit (β r) := IsUnit.of_mul_eq_one (β r') (by rw [← map_mul, hrr, map_one])
  have hiso := zeroScheme_eq_of_iso e (s := σ₂) (t := e.hom.app ⊤ σ₂) rfl
  rw [hr, zeroScheme_smul_of_isUnit _ _ hunit,
    DCAG.Divisors.zeroScheme_canonicalSection,
    DCAG.Divisors.zeroScheme_canonicalSection] at hiso
  exact hiso.symm

end Chart

end DCAG.PicardCurve
