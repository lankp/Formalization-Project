/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/RingCohomologyMapFlatChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapResolution
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapLocal
public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BrownRepresentability
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.QuasiCoherenceOnAChaoticSite
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Mathlib
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.LinearAlgebra.TensorProduct.Finiteness
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.FinitePresentation
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.LinearAlgebra.TensorProduct.Prod
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.Tor1Vanishing
public import Preliminaries.CommutativeAlgebra.Flat.TorCriterion.NilpotentIdeal
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Abelian.LeftDerived
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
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
public import Mathlib.RingTheory.LocalRing.Pullback
public import Preliminaries.MoreOnAlgebra.FibreProduct
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.CategoricalPullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.MoreOnAlgebra.MilnorPatching.Relative
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.MapDerivedCategoryJunction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RingCohomologyMapMate
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalarsModelComp
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.RestrictScalarsLaxTensorProjection
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomModuleBaseChange
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyComp
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# Flat base change of the cohomology of a tensor product of complexes

Let `A → A₁` be a flat ring map and `P`, `E` complexes of `A`-modules. The map
`Hⁿ(P ⊗_A E) → Hⁿ((A₁ ⊗_A P) ⊗_A E)` induced by the unit `P → A₁ ⊗_A P` exhibits the target, with
`A₁` acting through `A₁ ⊗_A P`, as the base change `A₁ ⊗_A Hⁿ(P ⊗_A E)`.

## Main definitions

* `RingTheory.TorIndependence.projectionMap`: the chain-level projection formula
  `L|_R ⊗_R K ⟶ (L ⊗_S (S ⊗_R K))|_R`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
  CochainComplex.ExtendScalars
open scoped TensorProduct

universe u

namespace RingTheory.TorIndependence

/-! ### The chain-level projection formula -/

section ProjectionMap

variable {R S : Type u} [CommRing R] [CommRing S] (φ : R →+* S)

/-- **The chain-level projection formula** `L|_R ⊗_R K ⟶ (L ⊗_S (S ⊗_R K))|_R`: the unit of
`K` followed by the lax monoidal structure map of restriction of scalars. -/
def projectionMap (L : CochainComplex (ModuleCat.{u} S) ℤ)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (CochainComplex.restrictScalarsLarge.{u, u, u} φ).obj L ⊗ K ⟶
      (CochainComplex.restrictScalarsLarge.{u, u, u} φ).obj (L ⊗ (mapCochainComplex φ).obj K) :=
  (𝟙 _ ⊗ₘ (extendRestrictScalarsComplexAdj φ).unit.app K) ≫
    restrictScalarsLaxTensor φ L ((mapCochainComplex φ).obj K)

instance (L : CochainComplex (ModuleCat.{u} S) ℤ) (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    IsIso (projectionMap φ L K) := by
  rw [projectionMap, ← baseChange_tensor_iso_inv_eq φ K L]
  exact Iso.isIso_inv _

end ProjectionMap

/-! ### Flat base change of the cohomology of a tensor product -/

section FlatChain

variable {A A₁ : Type u} [CommRing A] [CommRing A₁] [Algebra A A₁]

omit [Algebra A A₁] in
/-- Tensoring on the right with a complex is additive. -/
instance tensorRight_additive_cochainComplex (E : CochainComplex (ModuleCat.{u} A) ℤ) :
    (tensorRight E).Additive :=
  inferInstanceAs ((TrightCochain E).Additive)

instance restrictScalarsLarge_additive_flatChain :
    (CochainComplex.restrictScalarsLarge.{u, u, u} (algebraMap A A₁)).Additive :=
  inferInstanceAs ((ModuleCat.restrictScalars.{u} (algebraMap A A₁)).mapHomologicalComplex
    (ComplexShape.up ℤ)).Additive

end FlatChain

end RingTheory.TorIndependence

end
