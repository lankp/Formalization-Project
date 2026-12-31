/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Different/TheDifferent/SmoothFormula.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.Tactic.TFAE
public import SchemeTheory.CohomologyOfSchemes.Coherent.NoetherianCoherent
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Divisors.Reflexive.HullExtensionUniqueness
public import Mathlib.RingTheory.KrullDimension.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.MoreOnAlgebra.TorsionFree
public import SchemeTheory.Divisors.Meromorphic.TorsionFree
public import SchemeTheory.PropertiesOfSchemes.FiberRank.LocallyFree
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic
public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import SchemeTheory.PropertiesOfSchemes.StalkSupport
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalkComplexIso
public import SchemeTheory.MorphismsOfSchemes.DifferentialsAndValuative.EtaleFlatUnramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Morphisms.Differentials.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Differentials.Triangle
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsLocallyFree
public import SchemeTheory.MorphismsOfSchemes.Smooth.DifferentialsRank
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Local
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MoreOnMorphisms.Flatness.EtaleNeighborhood
public import SchemeTheory.MoreOnMorphisms.QuasiFiniteEtaleLocalisation
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Unramified.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Unramified.Locus
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import SchemeTheory.Varieties.Smooth.Regular
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.CommutativeAlgebra.Kaehler.Basic
public import Preliminaries.MoreOnAlgebra.TorComparison.Determinant
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import SchemeTheory.AlgebraicCurves.JacobianCriterion
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Preliminaries.CommutativeAlgebra.CohenRing
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Nakayama
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Regular
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import Preliminaries.SheavesOfModules.Differentials
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorLargeUniverse
public import Preliminaries.MoreOnAlgebra.Augmentation
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Functoriality
public import Preliminaries.MoreOnAlgebra.Relations
public import Mathlib.RingTheory.MvPolynomial.Localization
public import SchemeTheory.Divisors.FlatBaseChange
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Relative
public import Preliminaries.MoreOnAlgebra.CompleteIntersection.RingMap.Criteria
public import Preliminaries.CommutativeAlgebra.Different.Formula.SquarePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Smooth.Flat
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationRefinement
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.BaseChange
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Kaehler.Basic
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.Pairing
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleComparison
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement
public import Preliminaries.CommutativeAlgebra.ZariskisMainTheorem
public import Mathlib.Algebra.Algebra.Prod
public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Noetherian.Basic
public import SchemeTheory.DiscriminantsAndDifferents.TargetLocalization
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatBaseChange
public import Mathlib.LinearAlgebra.Contraction
public import SchemeTheory.DiscriminantsAndDifferents.NoetherDifferent.PairingIndependence
public import Mathlib.Algebra.FiveLemma
public import Mathlib.LinearAlgebra.Dual.BaseChange
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Flat.IsBaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeHom
public import SchemeTheory.DiscriminantsAndDifferents.DualizingBaseChange.Tower
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.RingTheory.TensorProduct.Basic
public import SchemeTheory.DiscriminantsAndDifferents.TraceElement.FiniteFlat
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.RingTheory.Localization.BaseChange
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.DiscriminantsAndDifferents.FactorizationIndependence
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleLocalization
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizingModule0BVG
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.SheavesOnSpaces.Sheaves.Modules.ModuleGlueing.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.RingTheory.Ideal.Maximal
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleChange
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Epi
public import Mathlib.RingTheory.Finiteness.Subalgebra
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Localization.Integer
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.AlgebraicAndFormalGeometry.CoherentAdicSystem.AffineComparison
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Descent.FpqcQuasicoherent
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Restrict
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentTFAE.Local
public import Mathlib.Algebra.Module.LocalizedModule.Away
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import Preliminaries.ModulesOnSites.Sheaf.CoherentIffFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomSlice
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomStalk
public import Preliminaries.ModulesOnSites.Presheaf.InternalHom
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.Geometry.RingedSpace.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Spaces
public import SchemeTheory.Divisors.AssociatedPoints.SchemeTheoreticSupport
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
public import SchemeTheory.DiscriminantsAndDifferents.TheDifferent.QuasiFiniteGorenstein
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Discriminant.DualizingModuleCompleteIntersection
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.FiniteCase
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.LocalStructure
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.TargetAway
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.FiniteProjectiveTarget
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange.Bijective
public import SchemeTheory.DiscriminantsAndDifferents.FlatOverBase
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MorphismsOfSchemes.Pullback.AffineOpens
public import Preliminaries.CommutativeAlgebra.Flat.FlatAtPointCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.CommutativeAlgebra.Flat.SyzygyFreeLocus
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Properties
public import SchemeTheory.DiscriminantsAndDifferents.Morphisms.Syntomic.QuasiFinite
public import SchemeTheory.Divisors.FittingIdeals.RelativeDifferentialsStalk
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.IdealSheafSections
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import SchemeTheory.MorphismsOfSchemes.FieldExtensionDescent.FiniteDegree
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.StandardSmooth
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree

/-!
# A formula for the different of a quasi-finite morphism of smooth schemes

Let `X` and `Y` be smooth of relative dimension `n` over a base `S` and let `f : Y ⟶ X` be a
morphism over `S`.  On an affine chart `V = Spec B ⊆ Y` over `U = Spec A ⊆ X` over
`W = Spec R ⊆ S` on which `Ω_{X/S}` and `Ω_{Y/S}` are free of rank `n`, the Kähler different of
`f` is generated by `∧ⁿ(df)`, the determinant of the matrix of `B ⊗_A Ω[A⁄R] → Ω[B⁄R]`.

## Main results

* `DCAG.Discriminant.exists_isAffineOpen_basis_kaehlerDifferential`: such charts exist around
  every point of a scheme smooth of relative dimension `n` over `S`, inside any prescribed open.
* `DCAG.Discriminant.nonempty_tensorIso_invertibleSheaf_kaehlerDifferent_of_etaleAt`
  (in `SmoothBundle.lean`): **[Stacks, Tag 0BWJ]**, the bundle identity
  `f^*Ω^n_{X/S} ⊗ 𝒪_Y(R) ≅ Ω^n_{Y/S}`.
* `DCAG.Discriminant.isFiniteLocallyFreeOfRank_relativeDifferentials`,
  `DCAG.Discriminant.isInvertible_relativeDifferentialForms` and
  `DCAG.Discriminant.isInvertible_pullback_relativeDifferentialForms`: `Ω_{X/S}` has rank `n`,
  so `Ω^n_{X/S}` and its pullback are invertible — the three sheaves the tag's last assertion is
  about.

The same assertions for the different of [Stacks, Tag 0BW4] itself, for `f` locally
quasi-finite, are in `StacksFrontier/AlgebraicGeometry/Different/TheDifferent/SmoothDifferent.lean`.

## Implementation notes

The different of [Stacks, Tag 0BW4] is defined out of a relative dualizing module and a trace
element; the Kähler different of [Stacks, Tag 0BVW] needs neither, and the two are the same
ideal sheaf by [Stacks, Tag 0BWG].  The statements here are therefore about the Kähler
different, so that nothing beyond smoothness of `X` and `Y` over `S` is assumed.

Local quasi-finiteness of `f` is not among the hypotheses: the assertions below hold for any
morphism over `S` between schemes smooth of relative dimension `n`, because the only inputs are
that `Ω_{X/S}` and `Ω_{Y/S}` are free of rank `n` on small enough charts and that `Ω_{Y/X}` is
the cokernel of `f^*Ω_{X/S} → Ω_{Y/S}`.  It is needed for the tag's other two assertions.

Flatness of `f` — the first assertion of the tag — is
`DCAG.Discriminant.flat_of_locallyQuasiFinite`, in
`StacksFrontier/AlgebraicGeometry/Different/TheDifferent/SmoothFlat.lean`, which needs the local
quasi-finiteness that the assertions here do not.

### The bundle identity

The tag's last assertion, `f^*Ω^n_{X/S} ⊗ 𝒪_Y(R) = Ω^n_{Y/S}` as invertible sheaves, is proved
in `StacksFrontier/AlgebraicGeometry/Different/TheDifferent/SmoothBundle.lean`, as
`DCAG.Discriminant.nonempty_tensorIso_invertibleSheaf_kaehlerDifferent_of_etaleAt`.  Its
inputs:

* the three sheaves are invertible (`isInvertible_relativeDifferentialForms`,
  `isInvertible_pullback_relativeDifferentialForms`, and
  `DCAG.Divisors.invertibleSheaf_isInvertible` for `𝒪_Y(R)`), and `R` is an effective Cartier
  divisor (`isEffectiveCartierDivisor_kaehlerDifferent_of_etaleAt`);
* `∧ⁿ(df)` exists as a morphism of the first two, as
  `DCAG.Discriminant.topFormsMap`, and **in a chart both are trivialized and `∧ⁿ(df)` is
  multiplication by the local generator of the Kähler different**: this is
  `DCAG.Discriminant.exists_chart_trivialization_topFormsMap`, which also shrinks the chart
  into any prescribed open;
* **`∧ⁿ(df)` is a tensor product**: a morphism of invertible modules `φ : 𝒩 ⟶ ℒ` always factors
  as an invertible `ℳ`, a global section `σ` of `ℳ` and an isomorphism `𝒩 ⊗ ℳ ≅ ℒ` carrying
  `x ⊗ σ` to `φ(x)`, with `ℳ = 𝒩^{⊗ -1} ⊗ ℒ`.  This is purely formal, and it is
  `DCAG.SheafOfModules.TensorFactorization.exists_tensorFactorization`;
* given that factorization, the zero scheme of `σ` is `R`
  (`DCAG.Discriminant.zeroScheme_eq_kaehlerDifferent_of_tensorFactorization`), so `σ` is a
  nonzerodivisor section and [Stacks, Tag 01X0] (2) gives the stated identity:
  `DCAG.Discriminant.nonempty_tensorIso_invertibleSheaf_kaehlerDifferent_of_tensorFactorization`.

## References

* [Stacks Project, Tag 0BWJ](https://stacks.math.columbia.edu/tag/0BWJ)
* [Stacks Project, Tag 0BVW](https://stacks.math.columbia.edu/tag/0BVW)
* [Stacks Project, Tag 0BW4](https://stacks.math.columbia.edu/tag/0BW4)
* [Stacks Project, Tag 0BWG](https://stacks.math.columbia.edu/tag/0BWG)
* [Stacks Project, Tag 00T7](https://stacks.math.columbia.edu/tag/00T7)
* [Stacks Project, Tag 01P7](https://stacks.math.columbia.edu/tag/01P7)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
* [Stacks Project, Tag 01WS](https://stacks.math.columbia.edu/tag/01WS)
* [Stacks Project, Tag 0BW9](https://stacks.math.columbia.edu/tag/0BW9)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 02OQ](https://stacks.math.columbia.edu/tag/02OQ)
* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped AlgebraicGeometry Matrix

universe u

namespace DCAG.Discriminant

/-! ### Charts on which the relative differentials are free -/

/-- **A chart on which the relative differentials of a smooth morphism of relative dimension `n`
are free of rank `n`.**  Every point of the source has an affine open neighbourhood inside any
prescribed open lying over an affine open `W` of the base, on which `Ω[Γ(X, U)⁄Γ(S, W)]` is free
of rank `n`.

A standard smooth presentation of relative dimension `n` around the point gives a basis of
`Ω` of cardinality `n` on some chart over some affine open of the base ([Stacks, Tag 00T7]);
the differentials are quasi-coherent, so their sections localize to a basic open of that chart
inside the prescribed open, and the basis localizes with them.  The affine open of the base can
then be taken to be the prescribed one, because the sections of `Ω_{X/S}` over an affine open
`U` are `Ω[Γ(X, U)⁄Γ(S, W)]` for every affine open `W` with `U ⊆ p⁻¹W`. -/
@[ega "IV 16.5.8" "special case", sga "3 XI 1.9" "partial"]
theorem exists_isAffineOpen_basis_kaehlerDifferential {X S : Scheme.{u}} (p : X ⟶ S) {n : ℕ}
    [SmoothOfRelativeDimension n p] (x : X) {W : S.Opens} (hW : IsAffineOpen W)
    {T : X.Opens} (hxT : x ∈ T) (hTW : T ≤ p ⁻¹ᵁ W) :
    ∃ (U : X.Opens), IsAffineOpen U ∧ x ∈ U ∧ ∃ (hUT : U ≤ T),
      letI := DCAG.Smooth.algebraAppLE p (hUT.trans hTW)
      Nonempty (Module.Basis (Fin n) Γ(X, U) Ω[Γ(X, U)⁄Γ(S, W)]) := by
  classical
  obtain ⟨W₀, hW₀, U₀, hU₀, hxU₀, e₀, hstd⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := n) (f := p) x
  let := DCAG.Smooth.algebraAppLE p e₀
  have hstd' : Algebra.IsStandardSmoothOfRelativeDimension n Γ(S, W₀) Γ(X, U₀) := hstd
  obtain ⟨ι, σ, hσ, hι, P, hP⟩ := hstd'.out
  have : Finite ι := hι
  have : Finite σ := hσ
  have hcard : Nat.card ((Set.range P.map)ᶜ : Set ι) = n :=
    (DCAG.RelativeDifferentialStalkMap.natCard_compl_range_map P).trans hP
  set F := Scheme.Hom.relativeDifferentials p with hF
  -- the sections of `Ω_{X/S}` on the standard smooth chart are free of rank `n`
  let b₀ : Module.Basis (Fin n) Γ(X, U₀) Γ(F, U₀) :=
    (P.basisKaehler.reindex (Finite.equivFinOfCardEq hcard)).map
      (sectionsRelativeDifferentialsEquiv p hU₀ hW₀ e₀).symm
  -- shrink the chart to a basic open inside `T`
  obtain ⟨g, hgT, hxg⟩ := hU₀.exists_basicOpen_le (V := T) ⟨x, hxT⟩ hxU₀
  refine ⟨X.basicOpen g, hU₀.basicOpen g, hxg, hgT, ?_⟩
  have : IsLocalization (Submonoid.powers g) Γ(X, X.basicOpen g) :=
    hU₀.isLocalization_basicOpen g
  let : Module Γ(X, U₀) Γ(F, X.basicOpen g) :=
    Module.compHom _ (algebraMap Γ(X, U₀) Γ(X, X.basicOpen g))
  have : IsScalarTower Γ(X, U₀) Γ(X, X.basicOpen g) Γ(F, X.basicOpen g) :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let ρ : Γ(F, U₀) →ₗ[Γ(X, U₀)] Γ(F, X.basicOpen g) :=
    { toFun a := F.presheaf.map (homOfLE (X.basicOpen_le g)).op a
      map_add' a b := by exact map_add _ a b
      map_smul' r a := by exact Scheme.Modules.map_smul F (homOfLE (X.basicOpen_le g)) r a }
  have : IsLocalizedModule (Submonoid.powers g) ρ :=
    isLocalizedModule_restrict_basicOpen F hU₀ g ρ fun _ => rfl
  exact ⟨(b₀.ofIsLocalizedModule Γ(X, X.basicOpen g) (Submonoid.powers g) ρ).map
    (sectionsRelativeDifferentialsEquiv p (hU₀.basicOpen g) hW (hgT.trans hTW))⟩

/-! ### The relative differentials of a morphism smooth of relative dimension `n` -/

/-- **The sheaf of relative differentials of a morphism smooth of relative dimension `n` is
finite locally free of rank `n`.**  Finite local freeness of rank `n` is affine-local on
sections for a quasi-coherent module, and the charts of
`DCAG.Discriminant.exists_isAffineOpen_basis_kaehlerDifferential` give a basis of `n` sections
around every point. -/
@[ega "IV 16.5.8" "special case",
  sga "1 II 4.3" "(ii), special case",
  sga "1 III 5.2" "special case",
  sga "3 XI 1.9" "partial",
  sga "6 VIII 2.4" "partial"]
theorem isFiniteLocallyFreeOfRank_relativeDifferentials {S X : Scheme.{u}} (p : X ⟶ S) (n : ℕ)
    [SmoothOfRelativeDimension n p] :
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u}
      (Scheme.Hom.relativeDifferentials p) n := by
  have : (Scheme.Hom.relativeDifferentials p).IsQuasicoherent :=
    Scheme.Hom.isQuasicoherent_relativeDifferentials p
  refine (Scheme.Modules.isFiniteLocallyFreeOfRank_iff _ n).mp
    (DCAG.Modules.isFiniteLocallyFreeOfRank_of_module_affineOpens _ n fun x => ?_)
  obtain ⟨W, hxW, -⟩ := exists_affine_subset (p.base x) ⊤ trivial
  obtain ⟨U, hU, hxU, hUW, hb⟩ :=
    exists_isAffineOpen_basis_kaehlerDifferential (n := n) p x W.2 (T := p ⁻¹ᵁ W.1) hxW le_rfl
  refine ⟨⟨U, hU⟩, hxU, ?_⟩
  let := DCAG.Smooth.algebraAppLE p (hUW.trans (le_refl (p ⁻¹ᵁ W.1)))
  exact Module.IsFiniteLocallyFreeOfRank.of_basis'
    (hb.some.map (sectionsRelativeDifferentialsEquiv p hU W.2 hUW).symm)

end DCAG.Discriminant

end
