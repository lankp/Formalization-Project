/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Algebraization/CoherentTripleStalkKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.ModulesOnSites.Presheaf.WellPowered
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.CohomologyOfSchemes.Devissage
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforward
public import Preliminaries.ModulesOnSites.Sheaf.TensorHomAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness
public import Preliminaries.ModulesOnSites.Sheaf.LeftDualSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.DegreeZero.AtPrime
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.EssentiallyFiniteType
public import Mathlib.Algebra.Category.Grp.EpiMono
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.ShortComplex.SnakeLemma
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.Data.List.TFAE
public import Mathlib.LinearAlgebra.Charpoly.BaseChange
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Mathlib.NumberTheory.RamificationInertia.Inertia
public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.HopkinsLevitzki
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.OrderOfVanishing.Noetherian
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.Category
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.RingHom.Surjective
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Mathlib.Tactic
public import Mathlib.Tactic.TFAE
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Localization
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.LinearEquiv
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.CokernelFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Preliminaries.MoreOnAlgebra.Dualizing.Complex
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorExactnessSheafify
public import Preliminaries.SheavesOfModules.Coherent
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.PicardGroup.Basic
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.SheavesOfModules.PicardGroup.Scheme
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOfModules.StalkTensor
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTriple
public import SchemeTheory.AlgebraicAndFormalGeometry.Algebraization.CoherentTripleLength
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplaySurjectivity
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Pasting
public import SchemeTheory.CohomologyOfSchemes.Variety.EulerChar.BaseChange
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSectionsEqualizer.GlobalSections
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealOfClosedSubscheme.Basic
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.QuasicoherentPushforward
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.PropertiesOfSchemes.AlternatingCechModuleSectionsBaseChange
public import SchemeTheory.PropertiesOfSchemes.FormalGeometry.CompletionCriteria.OpenExtension
public import SchemeTheory.PropertiesOfSchemes.IdealPowerMultipleComparison.Basic
public import SchemeTheory.PropertiesOfSchemes.IdealPowerSmul.Coherence
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectExtension
public import SchemeTheory.PropertiesOfSchemes.Scheme.QuasiCoherent.LocallyFreeSite
public import SchemeTheory.PropertiesOfSchemes.SubobjectSubmodule
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import SchemeTheory.Schemes.ResolutionsAndBounds.SubmoduleFactorAffine
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism

/-!
# The closed immersion of the fibre `f = 0`

For a commutative ring `A` and `f ∈ A` the morphism `Spec (A ⧸ (f)) ⟶ Spec A` is a closed immersion.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry IsLocalRing

universe u

namespace DCAG.Algebraization

/-- `Spec (A ⧸ (f)) ⟶ Spec A` is a closed immersion. -/
instance isClosedImmersion_closedImmersion (A : Type u) [CommRing A] (f : A) :
    IsClosedImmersion (closedImmersion A f) :=
  IsClosedImmersion.spec_of_quotient_mk (R := .of A) _

end DCAG.Algebraization
