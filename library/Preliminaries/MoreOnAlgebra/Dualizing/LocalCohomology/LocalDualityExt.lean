/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/LocalCohomology/LocalDualityExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Mathlib.Algebra.Homology.SingleHomology
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.Embedding.ExtendMap
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Localization.Linear
public import Mathlib.RingTheory.Localization.Away.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.Algebra.Homology.Double
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.HomComplex.Currying
public import Preliminaries.MoreOnAlgebra.KFlat.Flat
public import Preliminaries.MoreOnAlgebra.KFlat.LargeUniverse
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Mathlib.Algebra.Homology.DerivedCategory.ShortExact
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.SuccPred.Int
public import Mathlib
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.Construction
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.LiftReflection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.MoreOnAlgebra.Homology.PseudoCoherent
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomBaseChange.Conservative
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.CategoryTheory.Monad.Limits
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Mathlib.RingTheory.Finiteness.Defs
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorShortExact
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Pi
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedColimits
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.Descent
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.LeftMappingCone
public import Preliminaries.MoreOnAlgebra.TensorComplex.ExactFunctor.RightMappingCone
public import Preliminaries.CohomologyOfSheaves.TensorComplex.ExactFunctor.IsTriangulated
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Products
public import Preliminaries.MoreOnAlgebra.TensorComplex.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.ModuleRlimTensorLimit
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Algebra.Homology.HomotopyCategory.ShortExact
public import Mathlib.CategoryTheory.CofilteredSystem
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.RingTheory.Filtration
public import Mathlib.RingTheory.Finiteness.Quotient
public import Mathlib.Tactic.Abel
public import Mathlib.Tactic.Linarith
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MittagLeffler
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Basic
public import Mathlib.CategoryTheory.Preadditive.Yoneda.Limits
public import Mathlib.CategoryTheory.Triangulated.Yoneda
public import Preliminaries.DerivedCategories.HomotopyColimit
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Abelian.FunctorCategory
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.Categories.MittagLefflerSections
public import Preliminaries.MoreOnAlgebra.DerivedComplete.NoetherianKoszulProIso
public import Preliminaries.CommutativeAlgebra.Noetherian.ULift
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulPowerDefs
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Extend
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.MoreOnAlgebra.Tor.Presentation
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.EpiResData
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.BoundedAbove
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.HomotopyCategory.HomologicalFunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.ShiftSequence
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Mathlib.Tactic.Ring.Basic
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
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Group.Basic
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.MoreOnAlgebra.KFlat.Resolution
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteFreeTensor
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomDuality.ExtComparison
public import Preliminaries.MoreOnAlgebra.Dualizing.DualizingDerivedHom
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.Existence
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.IndecomposableInjective
public import Preliminaries.MoreOnAlgebra.Module.InjectiveHull.Basic.DirectSumDecomposition
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteLengthMatlisDuality.DerivedHomHeart
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.FiniteLengthMatlisDuality.MatlisComparison
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.ShortComplex.FunctorEquivalence
public import Mathlib.Algebra.Homology.ShortComplex.Limits
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.PowerTorsionFiltration
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.Endomorphisms
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ResidueFieldHull.ChainConditions
public import Preliminaries.DerivedCategories.HomologyFunctorLinear
public import Mathlib.Algebra.Homology.HomologySequence
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Algebra.Module.Shrink
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RingTheory.Dualizing.DerivedTorsion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.RightAdjoint
public import SchemeTheory.LocalCohomology.BaseChange.Coreflection
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.Coreflection
public import Preliminaries.MoreOnAlgebra.Tor.BaseChangeTensorIso
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Preliminaries.MoreOnAlgebra.KFlat.Iso
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Preliminaries.MoreOnAlgebra.LocalCohomology.DepthVanishing.Supported
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Colim
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.LocalCohomology.ModulesSupportedIn
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle
public import Mathlib.Algebra.Module.Torsion.PrimaryComponent
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Mathlib.Algebra.Category.ModuleCat.Subobject
public import Mathlib.Algebra.Homology.GrothendieckAbelian
public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Exact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Limits.Cokernels
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.MoreOnAlgebra.Homology.KFlat
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.Categories.Subobject.Butterfly
public import Mathlib.Algebra.Category.ModuleCat.Adjunctions
public import Mathlib.Algebra.Homology.HomotopyCategory.DegreewiseSplit
public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.LinearAlgebra.Basis.Prod
public import Preliminaries.DerivedCategories.DerivedCategory.Filtered.Defs
public import Preliminaries.MoreOnAlgebra.HomologyColimit
public import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Defs
public import Preliminaries.MoreOnAlgebra.KFlat.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.Basic
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Mathlib.Algebra.Module.Torsion.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedUniqueness
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TorsionComplete.Complete
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ext
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.Basic
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCohomology.LongExactSequence.Triangulated
import Preliminaries.DerivedCategories.DerivedCategory.HomToInjectiveSingle

/-!
# Local duality between completed Ext and the Matlis dual of local cohomology

Let `(A, 𝔪, κ)` be a Noetherian local ring, let `ω` be a normalized dualizing complex, let `E`
be an injective hull of the residue field, and let `K` be an object of `D_Coh(A)`. Local duality
in its module form is the identification

`Ext^{-i}_A(K, ω)^∧ = Hom_A(H^i_𝔪(K), E)`

of the `𝔪`-adic completion of a negative Ext module with the Matlis dual of a local cohomology
module. Here local cohomology at `𝔪` is `RΓ_Z` for `Z = V(𝔪)`.

For arbitrary `K` in `D(A)` there are `A`-linear isomorphisms

`H^0(RHom_A(K, ω⟦-i⟧)^∧) ≅ Hom_A(H^i_𝔪(K), E)`

natural in `K`, whose left-hand side is `Ext^{-i}_A(K, ω)` before derived completion. Composed
with the derived-completion unit they give the local duality map
`Ext^{-i}_A(K, ω) ⟶ Hom_A(H^i_𝔪(K), E)`, natural in `K`.

## References

* [Stacks Project, Tag 0AAK](https://stacks.math.columbia.edu/tag/0AAK)
* [Stacks Project, Tag 0A84](https://stacks.math.columbia.edu/tag/0A84)
* [Stacks Project, Tag 0A7C](https://stacks.math.columbia.edu/tag/0A7C)
* [Stacks Project, Tag 0A06](https://stacks.math.columbia.edu/tag/0A06)
* [Stacks Project, Tag 0A64](https://stacks.math.columbia.edu/tag/0A64)
* [Stacks Project, Tag 0G3E](https://stacks.math.columbia.edu/tag/0G3E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace Dualizing.LocalDuality

/-! ### Maps into a single injective object are detected on homology -/

section SourceLinearity

open CochainComplex CategoryTheory.MonoidalCategory

variable (A : Type u) [CommRing A]

attribute [local instance] HasDerivedCategory.standard

/-- Evaluation at `1` identifies morphisms out of the free rank-one module with the module. -/
def unitEvalLinearEquiv (N : ModuleCat.{u} A) : (ModuleCat.of A A ⟶ N) ≃ₗ[A] (N : Type u) :=
  (ModuleCat.homLinearEquiv (S := A)).trans (LinearMap.ringLmapEquivSelf A A (N : Type u))

/-- `Dualizing.LocalDuality.unitEvalLinearEquiv` evaluates a morphism at `1`. -/
@[simp] theorem unitEvalLinearEquiv_apply (N : ModuleCat.{u} A) (φ : ModuleCat.of A A ⟶ N) :
    unitEvalLinearEquiv A N φ = φ.hom 1 := rfl

/-- The free rank-one module in degree zero corepresents degree-zero cohomology. -/
def homologyZeroFromSingleLinearEquiv (X : DerivedCategory (ModuleCat.{u} A)) :
    ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ X) ≃ₗ[A]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).obj X : Type u) :=
  (DerivedCategory.homologyFromSingleLinearEquiv (ModuleCat.of A A) X 0 A).trans
    (unitEvalLinearEquiv A _)

/-- The identification of `Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv` is natural
in the target. -/
theorem homologyZeroFromSingleLinearEquiv_naturality
    {X X' : DerivedCategory (ModuleCat.{u} A)} (h : X ⟶ X')
    (φ : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ X) :
    homologyZeroFromSingleLinearEquiv A X' (φ ≫ h) =
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).map h).hom
        (homologyZeroFromSingleLinearEquiv A X φ) := by
  dsimp only [homologyZeroFromSingleLinearEquiv, LinearEquiv.trans_apply]
  rw [DerivedCategory.homologyFromSingleLinearEquiv_comp]
  rfl

end SourceLinearity

end Dualizing.LocalDuality

end
