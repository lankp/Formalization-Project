/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/PicardTorsionInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.Schemes.Reduction
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.Topology.Sheaves.LocallySurjective
public import SchemeTheory.AlgebraicCurves.GlueingSquishing.GlueingPicardSequence
public import Mathlib.Algebra.Squarefree.Basic
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Category.Grp.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.DualNumber
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Limits
public import Mathlib.Topology.Sheaves.Skyscraper
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Derivation.Basic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.PicSurjectiveFinite.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.GeneratorsOfARankOneModule
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.Forget
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import Mathlib.Algebra.Module.NatInt
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Data.Set.Function
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.CohomologyOfSheaves.Sheaves.ClosedImmersion.AbelianCohomology
public import Preliminaries.ModulesOnSites.Sheaf.Picard
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.CohomologyOfSheaves.Torsors.TensorOfGeneratorTorsors
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.Algebra.Lie.OfAssociative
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
public import Mathlib.RingTheory.Ideal.BigOperators
public import Mathlib.RingTheory.Nilpotent.Basic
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
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.NormalBase
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.Varieties.ProperSectionsGeom.ReducedConnected
public import SchemeTheory.MoreOnMorphisms.Pushout.ThickeningPushout
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsFrom02O8
public import SchemeTheory.AlgebraicAndFormalGeometry.CompletionFullyFaithful.SectionsComplete
public import SchemeTheory.AlgebraicAndFormalGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.Nonvanishing
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.UnitStalk
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Picard groups of models: injectivity on torsion of restriction to the reduced special fibre

In the situation of [Stacks, Tag 0C61], let `h` be an integer prime to the characteristic of the
residue field `k`. [Stacks, Tag 0CAE] says that restriction of invertible modules
`Pic(X)[h] ⟶ Pic((X_k)_red)[h]` is injective. This file proves it.

The source's proof runs through the truncations `X_n = X ×_{Spec R} Spec(R/π^{n+1})`.

* `(X_k)_red ⟶ X_n` is a thickening, and restriction is injective on `h`-torsion along it by
  [Stacks, Tag 0C6S]. In this development that tag is stated with the units condition
  `DCAG.Thickenings.GlobalUnitsPowerLift`, without which it fails; the condition holds here by
  `DCAG.Models.RegularProperModelSituation.globalUnitsPowerLift_specialFiberRedToTruncation`,
  because the global functions on `(X_k)_red` form a field purely inseparable over `k`.
* An invertible module `ℒ` trivial on every `X_n` is trivial. The source computes
  `H⁰(X, ℒ)^∧ ≅ R^∧` by the theorem on formal functions and takes a generator. Here the
  stabilization clause of the theorem on formal functions ([Stacks, Tag 02OB] at `p = 0`, with
  [Stacks, Tag 02O8] proved) produces directly a global section `s` of `ℒ` which restricts to a
  generator on the special fibre `X_0`. The nonvanishing locus of `s` is open
  ([Stacks, Tag 01CY]) and contains `X_0` ([Stacks, Tag 0H78]), and `X ⟶ Spec(R)` is proper with
  `R` local, so it is all of `X` and `s` trivializes `ℒ`.

## Implementation notes

The quotient `ℒ / π^{n+1} ℒ` of the theorem on formal functions is identified with the direct
image of `ℒ|_{X_n}` by [Stacks, Tag 0EL1] (`DCAG.Algebraization.idealQuotientPushforwardIso`),
the ideal sheaf of `X_n ⊆ X` being `((π) · 𝒪_X)^{n+1}`; under these identifications lowering the
exponent is restriction along `X_0 ⟶ X_n`. The comparisons of sections are proved for arbitrary
schemes and then instantiated: stated directly for the truncations, the kernel spends its time
unfolding the fibre products when it checks the identifications `Γ(v_* ℳ, ⊤) = Γ(ℳ, ⊤)`.

## References

* [Stacks Project, Tag 0CAE](https://stacks.math.columbia.edu/tag/0CAE)
* [Stacks Project, Tag 0C61](https://stacks.math.columbia.edu/tag/0C61)
* [Stacks Project, Tag 0C6S](https://stacks.math.columbia.edu/tag/0C6S)
* [Stacks Project, Tag 02OB](https://stacks.math.columbia.edu/tag/02OB)
* [Stacks Project, Tag 02OC](https://stacks.math.columbia.edu/tag/02OC)
* [Stacks Project, Tag 0EL1](https://stacks.math.columbia.edu/tag/0EL1)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.FormalFunctions (baseIdealSheaf baseIdealSheaf_pow
  moduleGlobalSectionsRightDerivedZeroIso)
open DCAG.Picard (ofScheme schemePullbackClass schemePullbackClassHom schemePullbackClass_comp picardRepresentative classOf_picardRepresentative pullbackClass_classOf)

open DCAG.SheafOfModules (picardClass picardClass_eq_iff isInvertible_unit)
open DCAG.RingedSpace (structureIsSheaf modulePullback_isInvertible_of)
open DCAG.Algebraization (idealPowerQuotient idealPowerMultiple idealPowerQuotientDrop idealQuotientPushforwardIso idealQuotientPushforwardMap_π idealPowerQuotientDrop_π idealPowerQuotientDrop_π_assoc)

universe u

namespace DCAG.Models

/-! ### Sections along a factorization, and their nonvanishing loci -/

/-- **[Stacks, Tag 0H78] for the pullback of a global section along the adjunction unit.** The
nonvanishing locus of `v^* m` is the inverse image of the nonvanishing locus of `m`. -/
theorem nonvanishingLocus_unit_app_top {Y Z : Scheme.{u}} (v : Y ⟶ Z) (M : Z.Modules)
    (m : Γ(M, ⊤)) :
    DCAG.Ample.nonvanishingLocus ((Scheme.Modules.pullback v).obj M)
        (((Scheme.Modules.pullbackPushforwardAdjunction v).unit.app M).app ⊤ m) =
      v.base ⁻¹' DCAG.Ample.nonvanishingLocus M m :=
  (DCAG.NonvanishingPullback.preimage_nonvanishingLocus v M m).symm

/-- The unit section of the structure sheaf vanishes nowhere. -/
theorem nonvanishingLocus_unit_one (Y : Scheme.{u}) :
    DCAG.Ample.nonvanishingLocus (SheafOfModules.unit Y.ringCatSheaf)
      (show Γ(SheafOfModules.unit Y.ringCatSheaf, ⊤) from (1 : Γ(Y, ⊤))) = Set.univ :=
  Set.eq_univ_of_forall fun x =>
    DCAG.Ample.Γgerm_notMem_maximalSmul_of_eq_one Y x _ rfl

end DCAG.Models

end
