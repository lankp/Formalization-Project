/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedComplete/CompleteRestrictScalarsEquivalence/DerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Finiteness.Small
public import Mathlib.RingTheory.Ideal.Quotient.Index
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplexQuasiIso
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.Construction
public import Preliminaries.MoreOnAlgebra.DerivedComplete.AdicKoszulCompletion.LiftReflection
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.ShortComplex.Linear
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.CommutativeAlgebra.Cech.Substrate
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingFlatIsomorphism
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Support
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.SheafOfTypes
import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.Algebra.Category.ModuleCat.Presheaf.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
import Preliminaries.SitesAndSheaves.WeaklyContractible
import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
import SchemeTheory.PropertiesOfSchemes.IdealPowerMultiple
import Preliminaries.ModulesOnSites.RingedSite
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Preserves.Ulift
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Preliminaries.SitesAndSheaves.LocallyBijective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.Order.CompletePartialOrder
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.CategoryTheory.Abelian.Projective.Basic
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.ShrinkYoneda
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.CategoryTheory.Sites.Subsheaf
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Sites.Sheaf
import Mathlib.Tactic.Group
import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak

/-!
# Derived adjunctions and Hom-vanishing against bounded complexes

First part of `StacksFrontier.Homology.DerivedComplete.CompleteRestrictScalarsEquivalence`.
It contains the general category-theoretic input: restricting an adjunction to an equivalence of
full subcategories, inducing adjunctions on homotopy and derived categories, the derived
adjunction for restriction of scalars, and the projection of a bounded below complex onto its
lowest term together with the resulting Hom-vanishing and bijectivity statements against
objects on which multiplication by an element is invertible or which are derived complete.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance] HasDerivedCategory.standard

universe uA uB v u w

namespace CompleteRestrictScalarsEquivalence

set_option backward.isDefEq.respectTransparency false

open DCAG.TotalComplexQuasiIso
open scoped ZeroObject

/-- **An exact functor which reflects isomorphisms reflects them on derived categories**: if
`F` reflects isomorphisms of `C`, then `F.mapDerivedCategory` reflects isomorphisms of `D(C)`. -/
theorem reflectsIsomorphisms_mapDerivedCategory
    {C D : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    [Category D] [Abelian D] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
    [F.ReflectsIsomorphisms] : F.mapDerivedCategory.ReflectsIsomorphisms where
  reflects {X Y} f hf := by
    rw [DerivedCategory.isIso_iff]
    intro n
    let e₀ : F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ) n ≅
        HomologicalComplex.homologyFunctor C (ComplexShape.up ℤ) n ⋙ F :=
      NatIso.ofComponents (fun K ↦ (K.sc n).mapHomologyIso F) (fun ψ ↦
        ShortComplex.mapHomologyIso_hom_naturality
          ((HomologicalComplex.shortComplexFunctor C (ComplexShape.up ℤ) n).map ψ) F)
    let e : F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n ≅
        DerivedCategory.homologyFunctor C n ⋙ F :=
      Localization.liftNatIso DerivedCategory.Q
        (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
        (DerivedCategory.Q ⋙ (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n))
        (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor C n ⋙ F)) _ _
        (Functor.isoWhiskerRight F.mapDerivedCategoryFactors
            (DerivedCategory.homologyFunctor D n) ≪≫
          Functor.isoWhiskerLeft (F.mapHomologicalComplex (ComplexShape.up ℤ))
            (DerivedCategory.homologyFunctorFactors D n) ≪≫ e₀ ≪≫
          Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors C n).symm F)
    have : IsIso ((F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor D n).map f) :=
      inferInstanceAs (IsIso ((DerivedCategory.homologyFunctor D n).map
        (F.mapDerivedCategory.map f)))
    have : IsIso (F.map ((DerivedCategory.homologyFunctor C n).map f)) :=
      (NatIso.isIso_map_iff e f).mp this
    exact isIso_of_reflects_iso ((DerivedCategory.homologyFunctor C n).map f) F

end CompleteRestrictScalarsEquivalence

end
