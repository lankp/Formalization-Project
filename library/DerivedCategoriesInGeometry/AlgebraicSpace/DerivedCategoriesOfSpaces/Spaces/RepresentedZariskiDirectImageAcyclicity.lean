/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiDirectImageAcyclicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.EtaleCohomology.CechComparison.SmallEtaleHigherDirectImageVanishing
public import SchemeTheory.EtaleCohomology.FppfEtaleComparison.ModuleHigherVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.PushforwardInjectiveAcyclicity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.Relocalization
public import Preliminaries.SitesAndSheaves.Sheaf.HasSheafComposeForgetRing
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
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
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageAdjunction
public import Preliminaries.ModulesOnSites.LocalizationRingedSites.Morphism
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.Presheaf.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Sites.Limits
public import Preliminaries.SitesAndSheaves.RelocalizationMorphism
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Mathlib.CategoryTheory.Sites.CartesianMonoidal
public import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Preliminaries.DividedPowerAlgebra.Extend.Existence
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.RingHom.Flat
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.DividedPowerAlgebra.Criteria
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SitesAndSheaves.CoverLifting
public import SchemeTheory.MoreOnMorphisms.Pushout.ThickeningPushout
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Data.Finset.Basic
public import Preliminaries.DividedPowerAlgebra.Polynomial.Basic
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicQuasicoherent
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import Preliminaries.ModulesOnSites.LocallyRingedSites.InverseImageLocalUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Preliminaries.ModulesOnSites.Tensor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.CategoryTheory.Sites.LocallySurjective
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Kernels
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleToposRingedHom
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsQuasicoherent
public import Preliminaries.Categories.CommutingSquares
public import Mathlib.Algebra.Homology.Additive
public import SchemeTheory.MoreOnMorphisms.SchemeCotangentComplex
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTwoIsoAtlasReduction
public import Mathlib.CategoryTheory.Sites.Continuous
public import Preliminaries.Hypercoverings.Sites.CechNerveHomology
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicCriterion

/-!
# The direct image to the Zariski site of a represented algebraic space, and its acyclic objects

Let `U` be an object of the big fppf site over `S`, with underlying scheme `T`, and let
`h_U = yoneda.obj U` be the algebraic space it represents. Restricting a module on the small
étale site of `h_U` to the Zariski opens of `T` is a functor

`ε_* : Mod(𝒪_{h_U}) ⥤ Mod(𝒪_T)`,

the direct image along the morphism of ringed sites `ε : (h_U)_étale ⟶ T_Zar` of Stacks 08H7
read through the identification of the small étale site of `h_U` with that of `T`. This file
records which modules are acyclic for `ε_*`:

* a quasi-coherent module (Stacks 03DW and 01XB on the affine opens of `T`, in the form
  `AlgebraicGeometry.Space.isZero_rightDerived_evaluation_of_isAffineChart`);
* the direct image of an injective module along any morphism of algebraic spaces into `h_U`
  (Stacks 072Z, `AlgebraicGeometry.Space.isTotallyAcyclic_modulePushforward_of_injective`).

Both come from one criterion (Stacks 072W in the form
`DCAG.Cohomology.ModuleDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve`):
`R ᵖ ε_* M` vanishes as soon as the cohomology of `M` over the étale chart of every affine open of
`T` vanishes in degree `p`, the affine opens forming a basis of `T`.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiDirectImageSchemeModules`: the functor `ε_*`.

## Main results

* `Space.isZero_rightDerived_representedZariskiDirectImage_of_isQuasicoherentOnSite`, in the
  namespace `AlgebraicGeometry`: `R ᵖ ε_* M = 0` for `p > 0` and `M` quasi-coherent.

## References

* [Stacks Project, Tag 072W](https://stacks.math.columbia.edu/tag/072W)
* [Stacks Project, Tag 072Z](https://stacks.math.columbia.edu/tag/072Z)
* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
* [Stacks Project, Tag 08H7](https://stacks.math.columbia.edu/tag/08H7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] AlgebraicGeometry.Space.enoughInjectives_sheaf_smallEtale
  AlgebraicGeometry.Space.hasExt_sheaf_smallEtale
  AlgebraicGeometry.Space.enoughInjectives_sheaf_smallEtaleRingedSite
  AlgebraicGeometry.Space.hasExt_sheaf_smallEtaleRingedSite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- **The direct image to the Zariski site of a represented algebraic space.** A module on the
small étale site of `h_U` is transported to the small étale site of the scheme `T` underlying `U`
and then restricted to the Zariski opens of `T`; this is the direct image `ε_*` of Stacks 08H7. It
is, definitionally, the direct image along the continuous functor taking an open of `T` to its
étale chart of `h_U`. -/
abbrev representedZariskiDirectImageSchemeModules :
    Modules.{u, u} B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U) ⥤
      ((BigFppfOver.toScheme B S hS).obj U).Modules :=
  representedModuleRestriction B S hS U ⋙
    _root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property

/-- The direct image `ε_*` to the Zariski site is additive. -/
instance additive_representedZariskiDirectImageSchemeModules :
    (representedZariskiDirectImageSchemeModules B S hS U).Additive :=
  inferInstanceAs ((representedModuleRestriction B S hS U ⋙
    _root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).Additive)

end AlgebraicGeometry.Space

end
