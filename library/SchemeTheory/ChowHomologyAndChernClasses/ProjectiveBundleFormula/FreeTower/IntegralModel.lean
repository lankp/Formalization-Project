/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProjectiveBundleFormula/FreeTower/IntegralModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundleFormula.FreeTower.Hyperplane
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicSectionPullback
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPullback
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.CommRingCat
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.GenericFibre
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.Divisors.Picard.RelativeEffectiveCartier
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
public import SchemeTheory.Divisors.ProjectiveBundle.TautologicalRankTwo
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.FlatAndRelativeDimension
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceNoetherian.Basic
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.DeRhamCohomology.DeRham.CoordinateBlowupFormsDirectImage
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison

/-!
# Projective space over the integers is a projective tower

`ℙⁿ_ℤ = Proj ℤ[T₀, …, Tₙ] ⟶ Spec ℤ`, with its twisting sheaf `𝒪(1)`, is a projective tower of
fibre dimension `n` in the sense of `DCAG.Chow.IsProjectiveTower`, and so is `ℙⁿ_S ⟶ S`, with
the pullback of `𝒪(1)`, over every scheme `S`.

## References

* [Stacks Project, Tag 02TX](https://stacks.math.columbia.edu/tag/02TX)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 02OR](https://stacks.math.columbia.edu/tag/02OR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.ProjectiveSpaceModuli DCAG.ProjectiveFromSections
open DCAG.AmpleProjectiveImmersion DCAG.TwistPullbackPinned DCAG.SectionsToProjectiveSpace

universe u

namespace DCAG.Chow.FreeTower

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The integral model -/

attribute [local implicit_reducible] AlgebraicGeometry.projectiveSpaceAtUniverse

variable (n : ℕ)

/-- `ℙⁿ_ℤ` is integral. -/
instance isIntegral_projectiveSpaceAtUniverse : IsIntegral (projectiveSpaceAtUniverse.{u} n) :=
  DCAG.AlgebraicGeometry.ProjPolyChart.isIntegral_proj (ULift.{u} ℤ) n

/-- `ℙⁿ` over the terminal scheme is the integral model. -/
def projectiveSpaceOverTerminalIso :
    projectiveSpaceOver n (⊤_ Scheme.{u}) ≅ projectiveSpaceAtUniverse.{u} n :=
  have : IsIso (terminal.from (⊤_ Scheme.{u})) :=
    isIso_of_isTerminal terminalIsTerminal terminalIsTerminal _
  asIso (pullback.snd (terminal.from (⊤_ Scheme.{u}))
    (terminal.from (projectiveSpaceAtUniverse.{u} n)))

/-- `ℙⁿ_ℤ ⟶ Spec ℤ` is locally of finite type. -/
instance locallyOfFiniteType_terminal_from :
    LocallyOfFiniteType (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  locallyOfFiniteType_terminal_from_projectiveSpaceAtUniverse n

/-- `ℙⁿ_ℤ ⟶ Spec ℤ` is flat. -/
instance flat_terminal_from : Flat (terminal.from (projectiveSpaceAtUniverse.{u} n)) :=
  flat_terminal_from_projectiveSpaceAtUniverse n

/-- `ℙⁿ_ℤ ⟶ Spec ℤ` is proper. -/
instance isProper_terminal_from : IsProper (terminal.from (projectiveSpaceAtUniverse.{u} n)) := by
  have : IsProper (pullback.fst (terminal.from (⊤_ Scheme.{u}))
      (terminal.from (projectiveSpaceAtUniverse.{u} n))) :=
    isProper_projectiveSpaceOver n _
  rw [show terminal.from (projectiveSpaceAtUniverse.{u} n) =
    (projectiveSpaceOverTerminalIso n).inv ≫ pullback.fst (terminal.from (⊤_ Scheme.{u}))
      (terminal.from (projectiveSpaceAtUniverse.{u} n)) from terminal.hom_ext _ _]
  infer_instance

end DCAG.Chow.FreeTower

end
