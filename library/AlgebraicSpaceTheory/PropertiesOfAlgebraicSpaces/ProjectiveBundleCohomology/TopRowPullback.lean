/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleCohomology/TopRowPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.LocalModel
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulComplex.Exactness
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import Preliminaries.DerivedCategories.RightDerivedDelta
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
public import SchemeTheory.CohomologyOfSchemes.MiddleVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.TopVanishing
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.TopRow
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.GradedIsoCohomology
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import SchemeTheory.PropertiesOfSchemes.AffineSections
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import SchemeTheory.CohomologyOfSchemes.DerivedSections
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.CohomologyOfSchemes.SheafOfModulesEnoughInjectives
public import SchemeTheory.CohomologyOfSchemes.InternalHomCoherent.AffineSections
public import SchemeTheory.Schemes.PullbackSections.Affine
public import SchemeTheory.CohomologyOfSchemes.SchemeOpenRestriction.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Localization
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SlicePowerRestriction
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerArbitraryIndex
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AlgebraBundleStalk
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme
public import Preliminaries.SheavesOfModules.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.HigherDirectImageFiniteLocallyFree
public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Mathlib.Geometry.RingedSpace.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalStrictColimits
public import Mathlib.CategoryTheory.Monoidal.Rigid.OfEquivalence
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.GradedObject.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Preadditive
public import Preliminaries.Categories.Monoidal.Rigid
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Preliminaries.SheavesOfModules.OnSpace
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.DirectImageDelta
public import Preliminaries.SheavesOfModules.ProjectiveBundleCohomology.PullbackWedge
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Composite
public import Preliminaries.CohomologyOfSheaves.RelativeLeray.Basic
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.SingleDegreeUnit
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.ExtendedHomologyDelta
public import Preliminaries.CohomologyOfSheaves.CechDerivedComparison.ConnectingMorphism.MappingConePlusDelta
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Category.TopCat.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.CechDerived.CechIsTheDerivedFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.AcyclicResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.DeltaFunctor
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Localization.CalculusOfFractions
public import Preliminaries.DerivedCategories.DefinedAt
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Leray
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
public import Preliminaries.CohomologyOfSheaves.CechDerivedEffaceability.EffaceabilityInput
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.PresheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.Categories.Abelian.DeltaFunctor.Transport
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
public import Preliminaries.DerivedCategories.HomotopyCategory.InducedCommShift
public import Preliminaries.ModulesOnSites.Sheaf.PullbackStalkMateComp
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPower
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.FunctorsAndMorphisms.IntegralTransformQcoh.Equivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Coherator.QuasiCoherentPushforward
public import SchemeTheory.Schemes.QuasiCoherent.Coherator.FlatPullback
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Abelian.SerreClass.Bousfield
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Preadditive.LeftExact
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.PropertiesOfSchemes.GabberResult.Abelian
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.QcohPushforwardOpen.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.ObjectProperty.ContainsZero
public import Mathlib.CategoryTheory.ObjectProperty.Kernels
public import Mathlib.CategoryTheory.Subobject.Limits
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationPullback
public import SchemeTheory.Schemes.AffineQcohPushforward.Colimits
public import SchemeTheory.Schemes.QcohLimits.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasiCoherent.Coherator.Grothendieck
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.LinearAlgebra.Matrix.Dual
public import SchemeTheory.PropertiesOfSchemes.TildeFiniteness
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal
public import Preliminaries.MoreOnAlgebra.Fitting.Basic
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Exactness
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderKernels
public import SchemeTheory.Schemes.QcohLimits.ClosedUnderCokernels
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaStalks
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import SchemeTheory.CohomologyOfSchemes.LocallyNoetherian.Coherent
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveHull.DualStalk
public import Preliminaries.SheavesOfModules.LocalCohomology.ImprovingCoherentModules.KernelCokernel
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.Divisors.Reflexive.DualMap
public import SchemeTheory.Divisors.Reflexive.DoubleDual
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import SchemeTheory.CohomologyOfSchemes.Coherent.LocalHom
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import SchemeTheory.PropertiesOfSchemes.StalkFiniteType.Basic
public import SchemeTheory.Divisors.ReflexiveHull.StructureSheaf
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import SchemeTheory.ChowHomologyAndChernClasses.BivariantLemmas.DualBaseChangeCompatibility
public import SchemeTheory.ChowHomologyAndChernClasses.BivariantLemmas.VirtualNormalBundleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ProjectiveBundleCohomology.IsoDerived
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.KoszulCohomology
public import Preliminaries.SheavesOfModules.PullbackTensorIso.Invertible
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistTheta.DegreeSection
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.TwistMultiplication
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.Tautological
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ProjectiveBundleCohomology.DegreeZero
public import SchemeTheory.ConstructionsOfSchemes.SymAlgebraQcohPieces.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjBundleSurjection.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraToAlgebraSheaf
public import SchemeTheory.ConstructionsOfSchemes.AffineAlgebraEquivalence2.RelativeSpec
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraSheafQuasicoherent
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.UniversalProperty
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpecEssSurj.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.ConstructionsOfSchemes.PsiCompat.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Basic
public import SchemeTheory.ConstructionsOfSchemes.ChartTransNonNested.RelativeProj
public import Preliminaries.SheavesOnSpaces.ChartTransNonNested.Glue
public import SchemeTheory.ConstructionsOfSchemes.TwistUnique.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompTwistMap.Generic
public import SchemeTheory.ConstructionsOfSchemes.ThetaMultiplicative.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerFunctorial
public import Preliminaries.SheavesOfModules.DeRham.Complex.DifferentialForms
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import SchemeTheory.MorphismsOfSchemes.Differentials.OpenImmersion
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import Preliminaries.ModulesOnSites.Sheaf.TensorPresentations
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionGeneration
public import SchemeTheory.ConstructionsOfSchemes.FibreProductAffineChart.Basic
public import SchemeTheory.PropertiesOfSchemes.PrincipalOpens.Sections
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxProductSections
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseChangeCancellation
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Topology.Sheaves.Functors
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerShortExact

/-!
# The pairing of the top row of Tag 01XX under pullback

For a finite locally free module `A` on a scheme, `L ⊗ A^∨ ≅ SheafHom(A, L)` is adjoint to the
contraction `(L ⊗ A^∨) ⊗ A ⟶ L`, `(l ⊗ λ) ⊗ a ↦ λ(a) l`. The contraction commutes with pullback
along a morphism of schemes, through the dual base-change map `f^*(A^∨) ≅ (f^* A)^∨`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.RingedSpace RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.ReflexiveModules (dualSheaf dualMap)
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

section DualNaturality

open DCAG.Chow in
/-- The pulled-back evaluation pairing is natural in the module. -/
public theorem pullbackEvaluation_naturality {W Y : Scheme.{u}} (t : W ⟶ Y) {M₁ M₂ : Y.Modules}
    (c : M₁ ⟶ M₂) :
    tensorMap (Z := W.toRingedSpace)
        ((Scheme.Modules.pullback t).map (dualMap c)) (𝟙 _) ≫ pullbackEvaluation t M₁ =
      tensorMap (Z := W.toRingedSpace) (𝟙 _)
        ((Scheme.Modules.pullback t).map c) ≫ pullbackEvaluation t M₂ := by
  refine tensor_hom_ext_of_pullbackUnit t (dualSheaf M₂) M₁ (fun U s m => ?_)
  refine (comp_val_app _ _ _ _).trans ?_
  refine Eq.trans ?_ (comp_val_app _ _ _ _).symm
  refine (val_app_congr _ _ ((tensorSheafMap_tensorSheafPure _ _ _ _ _).trans
    (tensorSheafPure_congr _ _ _ (pullback_map_unit_app t (dualMap c) U s) rfl))).trans ?_
  refine Eq.trans ?_ (val_app_congr _ _ ((tensorSheafMap_tensorSheafPure _ _ _ _ _).trans
    (tensorSheafPure_congr _ _ _ rfl (pullback_map_unit_app t c U m)))).symm
  exact (pullbackEvaluation_unit_tmul t M₁ U _ m).trans
    (pullbackEvaluation_unit_tmul t M₂ U s _).symm

open DCAG.Chow in
/-- **The dual base-change map is natural in the module**: for `c : M₁ ⟶ M₂`,
`t^*(c^∨) : t^*(M₂^∨) ⟶ t^*(M₁^∨)` corresponds to `(t^* c)^∨`. -/
public theorem pullbackDualMap_naturality {W Y : Scheme.{u}} (t : W ⟶ Y) {M₁ M₂ : Y.Modules}
    (c : M₁ ⟶ M₂) :
    (Scheme.Modules.pullback t).map (dualMap c) ≫ pullbackDualMap t M₁ =
      pullbackDualMap t M₂ ≫ dualMap ((Scheme.Modules.pullback t).map c) := by
  refine hom_ext_dualSheaf_of_terminal (fun V a b => ?_)
  have e1 : (tensorMap (Z := W.toRingedSpace)
        ((Scheme.Modules.pullback t).map (dualMap c)) (𝟙 _) ≫ pullbackEvaluation t M₁).val.app
          (op V) (tensorSheafPure W _ _ V (a ⊗ₜ[W.presheaf.obj (op V)] b)) =
      (pullbackEvaluation t M₁).val.app (op V) (tensorSheafPure W _ _ V
        (((Scheme.Modules.pullback t).map (dualMap c)).val.app (op V) a ⊗ₜ[W.presheaf.obj (op V)]
          b)) :=
    (comp_val_app _ _ _ _).trans (val_app_congr _ _ (tensorSheafMap_tensorSheafPure _ _ _ _ _))
  have e2 : (tensorMap (Z := W.toRingedSpace) (𝟙 _)
        ((Scheme.Modules.pullback t).map c) ≫ pullbackEvaluation t M₂).val.app
          (op V) (tensorSheafPure W _ _ V (a ⊗ₜ[W.presheaf.obj (op V)] b)) =
      (pullbackEvaluation t M₂).val.app (op V) (tensorSheafPure W _ _ V
        (a ⊗ₜ[W.presheaf.obj (op V)] ((Scheme.Modules.pullback t).map c).val.app (op V) b)) :=
    (comp_val_app _ _ _ _).trans (val_app_congr _ _ (tensorSheafMap_tensorSheafPure _ _ _ _ _))
  refine (pullbackDualMap_eval t M₁ V _ _).trans ?_
  exact e1.symm.trans ((congrArg (fun φ => φ.val.app (op V)
    (tensorSheafPure W _ _ V (a ⊗ₜ[W.presheaf.obj (op V)] b)))
    (pullbackEvaluation_naturality t c)).trans (e2.trans (pullbackDualMap_eval t M₂ V a _).symm))

end DualNaturality

end DCAG.AlgebraicGeometry.ProjectiveBundleCohomology

end
