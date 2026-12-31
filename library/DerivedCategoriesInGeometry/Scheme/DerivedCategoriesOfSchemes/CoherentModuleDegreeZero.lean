/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativelyPerfectNotFibrewise.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.CategoryTheory.Monoidal.Mon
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
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic

/-!
# A coherent module as a bounded complex

## Main results

* `AlgebraicGeometry.derivedCategoryBBounded_singleFunctor_obj`: a coherent module placed in degree
  zero lies in `Dᵇ_Coh(𝒪_X)`.

## References

* [Stacks Project, Tag 0DI1](https://stacks.math.columbia.edu/tag/0DI1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe u

namespace AlgebraicGeometry

section SingleObject

attribute [local instance] HasDerivedCategory.standard

/-- A coherent module on a scheme, placed in degree zero, is an object of `Dᵇ_Coh(𝒪_X)`. -/
theorem derivedCategoryBBounded_singleFunctor_obj (X : Scheme.{u})
    (F : OXMod.{u, u} X.toRingedSpace) (hF : F.IsCoherent) :
    DerivedCategoryB.derivedCategoryBBounded
      (fun M : OXMod.{u, u} X.toRingedSpace ↦ M.IsCoherent)
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F) := by
  have e : ∀ i : ℤ, (DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) i).obj
      ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F) ≅
      ((CochainComplex.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F).homology i :=
    fun i ↦ (DerivedCategory.homologyFunctorFactors (OXMod.{u, u} X.toRingedSpace) i).app _
  have hzero : ∀ i : ℤ, i ≠ 0 → IsZero
      ((DerivedCategory.homologyFunctor (OXMod.{u, u} X.toRingedSpace) i).obj
        ((DerivedCategory.singleFunctor (OXMod.{u, u} X.toRingedSpace) 0).obj F)) :=
    fun i hi ↦ (HomologicalComplex.isZero_single_obj_homology _ _ _ _ hi).of_iso (e i)
  refine ⟨⟨⟨0, fun n hn ↦ hzero n (by lia)⟩, ⟨0, fun n hn ↦ hzero n (by lia)⟩⟩, fun n ↦ ?_⟩
  by_cases hn : n = 0
  · subst hn
    exact ObjectProperty.prop_of_iso
      (P := fun M : OXMod.{u, u} X.toRingedSpace ↦ M.IsCoherent)
      (e 0 ≪≫ HomologicalComplex.singleObjHomologySelfIso _ _ _).symm hF
  · exact ObjectProperty.prop_of_isZero
      (P := fun M : OXMod.{u, u} X.toRingedSpace ↦ M.IsCoherent) (hzero n hn)

end SingleObject

end AlgebraicGeometry
