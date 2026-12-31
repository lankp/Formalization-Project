/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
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
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.MorphismProperty.Retract
public import Mathlib.CategoryTheory.ObjectProperty.Retract
public import Preliminaries.DerivedCategories.CoproductComparison

/-!
# The objects at which an exact functor respects a family of coproducts

Let `Φ j : A ⥤ C`, for `j : J`, and `G : C ⥤ D` be exact functors between pretriangulated categories
with coproducts indexed by `J`.  The objects `E` of `A` such that `G` respects the coproducts of the
families `j ↦ Φ j (E⟦n⟧)`, for all `n`, form a thick subcategory of `A`.

## Main definitions

* `CategoryTheory.Pretriangulated.coproductLocus`: this full subcategory.

## Main results

* it is triangulated and stable under retracts (instances);
* `CategoryTheory.Pretriangulated.coproductLocus.preservesColimit`: for `E` in the locus, `G`
  respects the coproduct of the family `j ↦ Φ j E`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Pretriangulated

universe w

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] {J : Type w}
  [HasCoproductsOfShape J C] [HasCoproductsOfShape J D]

/-- The comparison `∐ G(Φ j E) ⟶ G(∐ Φ j E)`, as a natural transformation in `E`. -/
@[simps]
def sigmaComparisonNatTrans (Φ : J → A ⥤ C) (G : C ⥤ D) :
    ({ obj E := ∐ fun j ↦ G.obj ((Φ j).obj E)
       map f := Limits.Sigma.map fun j ↦ G.map ((Φ j).map f) } : A ⥤ D) ⟶
      ({ obj E := ∐ fun j ↦ (Φ j).obj E
         map f := Limits.Sigma.map fun j ↦ (Φ j).map f } : A ⥤ C) ⋙ G where
  app E := sigmaComparison G fun j ↦ (Φ j).obj E
  naturality _ _ f := sigmaComparison_naturality G fun j ↦ (Φ j).map f

variable [HasShift A ℤ]

/-- The objects `E` such that `G` respects the coproduct of the family `j ↦ Φ j (E⟦n⟧)` for all
`n`. -/
def coproductLocus (Φ : J → A ⥤ C) (G : C ⥤ D) : ObjectProperty A :=
  fun E ↦ ∀ n : ℤ, IsIso (sigmaComparison G fun j ↦ (Φ j).obj (E⟦n⟧))

variable (Φ : J → A ⥤ C) (G : C ⥤ D)

/-- An object is in the locus as soon as `G` respects the coproducts of the families in question. -/
theorem coproductLocus_of_preservesColimit {E : A}
    (h : ∀ n : ℤ, PreservesColimit (Discrete.functor fun j ↦ (Φ j).obj (E⟦n⟧)) G) :
    coproductLocus Φ G E :=
  fun n ↦ isIso_sigmaComparison_of_preservesColimit G _ (h n)

/-- For `E` in the locus, `G` respects the coproduct of the family `j ↦ Φ j E`. -/
theorem coproductLocus.preservesColimit {E : A} (h : coproductLocus Φ G E) :
    PreservesColimit (Discrete.functor fun j ↦ (Φ j).obj E) G :=
  preservesColimit_discreteFunctor_of_isIso_sigmaComparison G _
    ((NatTrans.isIso_app_iff_of_iso (sigmaComparisonNatTrans Φ G) ((shiftFunctorZero A ℤ).app E)).1
      (h 0))

instance : (coproductLocus Φ G).IsStableUnderRetracts where
  of_retract r h n := MorphismProperty.of_retract (P := .isomorphisms D)
    ((sigmaComparisonNatTrans Φ G).retractArrowApp (r.map (shiftFunctor A n))) (h n)

instance : (coproductLocus Φ G).IsClosedUnderIsomorphisms where
  of_iso e h n := (NatTrans.isIso_app_iff_of_iso (sigmaComparisonNatTrans Φ G)
    ((shiftFunctor A n).mapIso e)).1 (h n)

instance : (coproductLocus Φ G).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun E h n ↦
    (NatTrans.isIso_app_iff_of_iso (sigmaComparisonNatTrans Φ G)
      ((shiftFunctorAdd A m n).app E)).1 (h (m + n))⟩

variable [Preadditive A] [HasZeroObject A] [∀ n : ℤ, (shiftFunctor A n).Additive]
  [Pretriangulated A] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  [∀ j, (Φ j).CommShift ℤ] [∀ j, (Φ j).IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]

instance : (coproductLocus Φ G).ContainsZero where
  exists_zero := by
    obtain ⟨Z, hZ⟩ := HasZeroObject.zero (C := A)
    refine ⟨Z, hZ, fun n ↦ ?_⟩
    have h (j : J) : IsZero ((Φ j).obj (Z⟦n⟧)) :=
      (Φ j).map_isZero ((shiftFunctor A n).map_isZero hZ)
    refine Limits.IsZero.isIso ?_ (G.map_isZero ?_) _
    · exact (IsZero.iff_id_eq_zero _).2
        (Sigma.hom_ext _ _ fun j ↦ (G.map_isZero (h j)).eq_of_src _ _)
    · exact (IsZero.iff_id_eq_zero _).2 (Sigma.hom_ext _ _ fun j ↦ (h j).eq_of_src _ _)

instance : (coproductLocus Φ G).IsTriangulatedClosed₂ :=
  .mk' fun T hT h₁ h₃ n ↦ isIso_sigmaComparison_hom₂ G
    (fun j ↦ (Φ j).mapTriangle.obj ((Triangle.shiftFunctor A n).obj T))
    (fun j ↦ (Φ j).map_distinguished _ (Triangle.shift_distinguished T hT n)) (h₁ n) (h₃ n)

instance : (coproductLocus Φ G).IsTriangulated where

end CategoryTheory.Pretriangulated
