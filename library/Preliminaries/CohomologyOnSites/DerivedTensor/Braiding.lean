/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedTensor/Braiding.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtalePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Cover.Directed
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.Sites.BigZariski
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Adjunction.AdjointFunctorTheorems
public import Mathlib.CategoryTheory.Adjunction.Comma
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import Mathlib.CategoryTheory.Limits.ConeCategory
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.Geometry.RingedSpace.LocallyRingedSpace
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.Derivation.MapCoeffs
public import Mathlib.RingTheory.DividedPowers.Basic
public import Mathlib.RingTheory.DividedPowers.DPMorphism
public import Mathlib.RingTheory.DividedPowers.SubDPIdeal
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Ideal.NatInt
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.Module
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
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMap
public import Preliminaries.Categories.Monoidal.Reseat
public import Preliminaries.Categories.Monoidal.ReseatConstraints
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.CechVanishingCriteria.OnABasis
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaStalks
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Preliminaries.CommutativeAlgebra.DeRham.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Preliminaries.DifferentialGradedSheaves.DeRham.Complex.ExteriorAlgebraComparison
public import Preliminaries.DividedPowerAlgebra.Criteria
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.DividedPowerAlgebra.Extend.Existence
public import Preliminaries.DividedPowerAlgebra.Polynomial.Basic
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationTransport
public import Preliminaries.ModulesOnSites.Sheaf.GlobalTypesUnderComparison
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorUnitors
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCoherence
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseAlgebras
public import Preliminaries.ModulesOnSites.Sheaf.SectionwiseShortExact
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackGlobalPresentation
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSiteOfPresentation
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Pushout.AffineGluing
public import Preliminaries.SetTheory.FiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorAlgebraPullbackIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFiniteType
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Divisors.IdealSheafSections.DualBasisOne
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaSections
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.SitesAndSheaves.CoproductUniversality
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.CohomologyOfSchemes.Cech.AffineVanishing
public import SchemeTheory.CohomologyOfSchemes.Cech.StandardCoverVanishing
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.SerreAffinenessCriterion.LongExactSequence
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.MoreOnMorphisms.Pushout.ThickeningPushout
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MoreOnMorphisms.Thickenings.Affine
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentials.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
public import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Vanishing
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.ClosedPushforward.Quasicoherent
public import SchemeTheory.MorphismsOfSchemes.Closure.ImageQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.Conormal.RelativeDifferentials
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
public import SchemeTheory.MorphismsOfSchemes.FiberRank.ConstantRank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.LocallyProjectiveCover
public import SchemeTheory.PropertiesOfSchemes.IdealSheafDataSubmodule
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBaseChange
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.ClosedSubspace
public import SchemeTheory.Schemes.ClosedSubspaceExistence
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentDenseSubsite

/-!
# The commutativity constraint of a derived tensor product on a ringed site

Let `(C, O)` be a ringed site whose objects may live one universe above its morphisms and rings,
and let `T` be a derived tensor product on `D(Mod(O))`. For objects `K`, `L` of `D(Mod(O))` there
is an isomorphism `K ⊗^L_O L ≅ L ⊗^L_O K`: the braiding of the symmetric monoidal structure of
Stacks 0FPT on `D(Mod(O))`, conjugated by the comparison
`DCAG.SheafOfModules.DerivedTensorProduct.monoidalTensorIso` of its tensor product with the
bifunctor of `T`.

## Main definitions

* `DCAG.SheafOfModules.DerivedTensorProduct.braiding`: the isomorphism
  `K ⊗^L_O L ≅ L ⊗^L_O K`.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe u w d

namespace CategoryTheory.MonoidalCategory

/-- The braiding of a re-seated monoidal structure is the given braiding conjugated by the
re-seating isomorphism. -/
private theorem reseatBraided_braiding_hom_aux {C : Type*} [Category C] [MonoidalCategory C]
    {T : C ⥤ C ⥤ C} {U : C} [BraidedCategory C] (e : curriedTensor C ≅ T) (ε : 𝟙_ C ≅ U)
    (X Y : C) :
    (@BraidedCategory.braiding C _ (reseat e ε) (reseatBraided e ε) X Y).hom =
      (reseatIso e X Y).inv ≫ (β_ X Y).hom ≫ (reseatIso e Y X).hom :=
  (𝟭 C).map_injective (by
    unfold reseatBraided BraidedCategory.ofFullyFaithful BraidedCategory.ofFaithful
    exact Functor.map_preimage (𝟭 C) _)

end CategoryTheory.MonoidalCategory

namespace DCAG.SheafOfModules.DerivedTensorProduct

open _root_.DCAG.AlgebraicGeometry AlgebraicGeometry.RingedSite

variable {Y : AlgebraicGeometry.RingedSite.{w, u, u}}
  [HasSheafify Y.J AddCommGrpCat.{u}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (AlgebraicGeometry.RingedSite.Modules.{w, u, u} Y)]
  (T : DerivedTensorProduct.{w, u, u, d} Y)

/-- **Commutativity of the derived tensor product**: `K ⊗^L L ≅ L ⊗^L K`, the braiding of the
symmetric monoidal structure of Stacks 0FPT on `D(Mod(O))` read through the comparison of its
tensor product with the bifunctor of `T`. -/
def braiding (K L : AlgebraicGeometry.RingedSite.DerivedModules.{w, u, u, d} Y) :
    (T.tensor.obj K).obj L ≅ (T.tensor.obj L).obj K :=
  ((T.monoidalTensorIso.app K).app L).symm ≪≫
    @BraidedCategory.braiding _ _ (DerivedMonoidal.derivedMonoidal Y.O)
      (DerivedMonoidal.derivedSymmetric Y.O).toBraidedCategory K L ≪≫
    (T.monoidalTensorIso.app L).app K

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  CochainComplex.symmetricCategory

/-- **The commutativity constraint is natural in both objects.** -/
theorem braiding_hom_naturality
    {A A' B B' : AlgebraicGeometry.RingedSite.DerivedModules.{w, u, u, d} Y} (a : A ⟶ A')
    (b : B ⟶ B') :
    (T.tensor.map a).app B ≫ (T.tensor.obj A').map b ≫ (T.braiding A' B').hom =
      (T.braiding A B).hom ≫ (T.tensor.map b).app A ≫ (T.tensor.obj B').map a := by
  let := T.monoidal
  let : BraidedCategory (AlgebraicGeometry.RingedSite.DerivedModules.{w, u, u, d} Y) :=
    @reseatBraided _ _ (DerivedMonoidal.derivedMonoidal Y.O) _ _
      (DerivedMonoidal.derivedSymmetric Y.O).toBraidedCategory T.monoidalTensorIso
      (DerivedMonoidal.canonicalUnitIso Y.O)
  have e (A B : AlgebraicGeometry.RingedSite.DerivedModules.{w, u, u, d} Y) :
      (T.braiding A B).hom = (β_ A B).hom :=
    (@reseatBraided_braiding_hom_aux _ _ (DerivedMonoidal.derivedMonoidal Y.O) _ _
      (DerivedMonoidal.derivedSymmetric Y.O).toBraidedCategory T.monoidalTensorIso
      (DerivedMonoidal.canonicalUnitIso Y.O) A B).symm
  rw [e, e]
  change a ▷ B ≫ A' ◁ b ≫ (β_ A' B').hom = (β_ A B).hom ≫ b ▷ A ≫ B' ◁ a
  rw [← Category.assoc, ← MonoidalCategory.tensorHom_def, BraidedCategory.braiding_naturality,
    MonoidalCategory.tensorHom_def]

/-- **The commutativity constraint is natural in its second object.** -/
theorem braiding_hom_naturality_right
    (A : AlgebraicGeometry.RingedSite.DerivedModules.{w, u, u, d} Y)
    {B B' : AlgebraicGeometry.RingedSite.DerivedModules.{w, u, u, d} Y} (b : B ⟶ B') :
    (T.tensor.obj A).map b ≫ (T.braiding A B').hom =
      (T.braiding A B).hom ≫ (T.tensor.map b).app A := by
  simpa using T.braiding_hom_naturality (𝟙 A) b

omit [HasSheafify Y.J AddCommGrpCat.{u}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{d} (AlgebraicGeometry.RingedSite.Modules.{w, u, u} Y)] in
private lemma conj_comp_eq_of_comp_eq {𝒞 : Type*} [Category 𝒞] {A B A' B' P Q : 𝒞} (e₁ : A ≅ P)
    (e₂ : B ≅ Q) {β : A ⟶ B} {k₁ : A ⟶ A'} {k₂ : B ⟶ B'} {q : A' ⟶ B'}
    (h : β ≫ k₂ = k₁ ≫ q) : (e₁.inv ≫ β ≫ e₂.hom) ≫ e₂.inv ≫ k₂ = (e₁.inv ≫ k₁) ≫ q := by
  simp [h]

/-- **The commutativity constraint of a derived tensor product is the Koszul symmetry of the
total tensor product of complexes**: on K-flat complexes `K`, `L` the K-flat comparisons carry
`DCAG.SheafOfModules.DerivedTensorProduct.braiding` to `Q(β_{K,L})`. -/
theorem comparison_braiding
    (K L : CochainComplex (AlgebraicGeometry.RingedSite.Modules.{w, u, u} Y) ℤ)
    (hK : IsKFlat Y.O K) (hL : IsKFlat Y.O L) :
    (T.braiding (DerivedCategory.Q.obj K) (DerivedCategory.Q.obj L)).hom ≫
        (T.comparison L K hL hK).hom =
      (T.comparison K L hK hL).hom ≫ DerivedCategory.Q.map (β_ K L).hom := by
  have hb := DerivedMonoidal.kFlatComparison_braiding Y.O hK hL
  rw [T.comparison_eq K L hK hL, T.comparison_eq L K hL hK]
  simp only [braiding, Iso.trans_hom, Iso.symm_hom, reseatIso]
  exact conj_comp_eq_of_comp_eq _ _ hb

end DCAG.SheafOfModules.DerivedTensorProduct

end
