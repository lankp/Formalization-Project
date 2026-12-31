/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/IntegralDivisorMultiplicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.Categories.Limits.InverseSystemDifference
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.Noetherian.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Defs
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.NestedRestriction
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.BoundedComplexes
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Triangle
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.SectionsExact.LongExactSequence
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictPushforward
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteFreeTensor
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.PolynomialRetract
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.MoreOnAlgebra.RightKanExtension
public import Preliminaries.MoreOnAlgebra.TensorComplex.BifunctorSingleRightComplex
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.IsTriangulated
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorComparisonLeft
public import Preliminaries.MoreOnAlgebra.Tor.Flat
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.CohomologyOfSchemes.IdealPowerSmul.Splitting
public import SchemeTheory.CohomologyOfSchemes.IrreducibleDevissage.IntegralSupport
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import SchemeTheory.CohomologyOfSchemes.SectionEpiAffine.Basic
public import SchemeTheory.ConstructionsOfSchemes.IdealSheafStalk
public import SchemeTheory.Divisors.ConstantGenericStalk
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk

/-!
# Effective Cartier divisors on integral schemes

The ideal sheaf of an effective Cartier divisor on an integral scheme is not zero.

## Main results

* `AlgebraicGeometry.ne_bot_of_isEffectiveCartierDivisor`

## References

* [Stacks Project, Tag 0B3T](https://stacks.math.columbia.edu/tag/0B3T)
* [Stacks Project, Tag 02AR](https://stacks.math.columbia.edu/tag/02AR)
* [Stacks Project, Tag 0BE2](https://stacks.math.columbia.edu/tag/0BE2)
* [Stacks Project, Tag 0AG9](https://stacks.math.columbia.edu/tag/0AG9)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- The ideal sheaf of an effective Cartier divisor on an integral scheme is not zero. -/
theorem ne_bot_of_isEffectiveCartierDivisor [IsIntegral X] {D : X.IdealSheafData}
    (hD : DCAG.Divisors.IsEffectiveCartierDivisor D) : D ≠ ⊥ := by
  intro hbot
  obtain ⟨U, hU, hxU, f, hf, hlocal⟩ :=
    DCAG.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor D hD
      (genericPoint X)
  have : Nonempty U := ⟨⟨genericPoint X, hxU⟩⟩
  have : IsDomain Γ(X, U) := IsIntegral.component_integral U
  have hspan : Ideal.span ({f} : Set Γ(X, U)) = ⊥ := by
    rw [← hlocal, hbot]
    simp
  exact isRegular_iff_ne_zero.mp hf (Ideal.span_singleton_eq_bot.mp hspan)

end AlgebraicGeometry

end
