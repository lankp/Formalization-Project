/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/TensorRightOfShiftedUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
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
public import Preliminaries.CohomologyOfSheaves.ProjectionFormulaMap.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapTensorRight
public import Mathlib.CategoryTheory.Shift.CommShiftTwo

/-!
# Tensor products with a shift of a unit

Let `T` be a bifunctor on a category with shifts that commutes with them in both variables. If
`T.flip.obj U` is isomorphic to the identity, then `T.flip.obj U⟦m⟧` is isomorphic to the shift by
`m`, so it is an equivalence.

## Main definitions

* `CategoryTheory.Functor.tensorRightOfUncurryIso`: the uncurried bifunctor at a second argument is
  `T.flip` at it.
* `CategoryTheory.Functor.flipObjShiftIsoOfUnitor`: the isomorphism of `T.flip.obj U⟦m⟧` with the
  shift.

## Main results

* `CategoryTheory.Functor.isEquivalence_tensorRightOf_shiftedUnit`: `T.flip.obj U⟦m⟧` is an
  equivalence.
-/

@[expose] public noncomputable section

open scoped CategoryTheory.Prod

namespace CategoryTheory.Functor

universe v u

variable {C : Type u} [Category.{v} C] (T : C ⥤ C ⥤ C)

/-- The uncurried bifunctor at the second argument `H` is `T.flip.obj H`. -/
def tensorRightOfUncurryIso (H : C) :
    DCAG.ProjectionFormula.tensorRightOf (Functor.uncurry.obj T) H ≅ T.flip.obj H :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro M M' g
    dsimp
    rw [CategoryTheory.Functor.map_id, Category.comp_id, Category.comp_id, Category.id_comp])

/-- Isomorphic second arguments give isomorphic functors. -/
def tensorRightOfCongr {H H' : C} (i : H ≅ H') :
    DCAG.ProjectionFormula.tensorRightOf (Functor.uncurry.obj T) H ≅
      DCAG.ProjectionFormula.tensorRightOf (Functor.uncurry.obj T) H' :=
  tensorRightOfUncurryIso T H ≪≫ T.flip.mapIso i ≪≫ (tensorRightOfUncurryIso T H').symm

/-- If `H ≅ H'` and the bifunctor at the second argument `H'` is an equivalence, then so is that at
`H`. -/
theorem isEquivalence_tensorRightOf_of_iso {H H' : C} (i : H ≅ H')
    (h : (DCAG.ProjectionFormula.tensorRightOf (Functor.uncurry.obj T) H').IsEquivalence) :
    (DCAG.ProjectionFormula.tensorRightOf (Functor.uncurry.obj T) H).IsEquivalence :=
  Functor.isEquivalence_of_iso (tensorRightOfCongr T i).symm

variable [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [T.CommShift₂Int]

/-- If `T.flip.obj U` is isomorphic to the identity, then `T.flip.obj U⟦m⟧` is isomorphic to the
shift by `m`. -/
def flipObjShiftIsoOfUnitor (U : C) (ρ : T.flip.obj U ≅ 𝟭 C) (m : ℤ) :
    T.flip.obj (U⟦m⟧) ≅ shiftFunctor C m :=
  NatIso.ofComponents
    (fun M ↦ ((T.obj M).commShiftIso m).app U ≪≫ (shiftFunctor C m).mapIso (ρ.app M))
    (fun {M M'} g ↦ by
      dsimp
      simp only [Category.assoc]
      rw [← NatTrans.shift_app_comm_assoc, ← Functor.map_comp, ← Functor.map_comp]
      congr 2
      simpa using ρ.hom.naturality g)

/-- If `T.flip.obj U` is isomorphic to the identity, then the bifunctor at the second argument
`U⟦m⟧` is an equivalence. -/
theorem isEquivalence_tensorRightOf_shiftedUnit (U : C) (ρ : T.flip.obj U ≅ 𝟭 C) (m : ℤ) :
    (DCAG.ProjectionFormula.tensorRightOf (Functor.uncurry.obj T) (U⟦m⟧)).IsEquivalence :=
  Functor.isEquivalence_of_iso
    ((tensorRightOfUncurryIso T (U⟦m⟧)).trans (flipObjShiftIsoOfUnitor T U ρ m)).symm

end CategoryTheory.Functor

end
