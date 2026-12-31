/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/StructureSheafStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Comma.LocallySmall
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
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# The stalks of the structure sheaf as a module

## Main definitions

* `AlgebraicGeometry.structureSheafModule`: the structure sheaf as a module over itself.
* `AlgebraicGeometry.structureSheafStalkLinearEquiv`: its stalk at `x` is `𝒪_{X, x}`.

## References

* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The structure sheaf of a scheme, read as a module over itself. -/
noncomputable abbrev structureSheafModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The stalk at `x` of the structure sheaf of `X`, read as an `𝒪_X`-module, is the local ring
`𝒪_{X, x}`. -/
noncomputable def structureSheafStalkLinearEquiv (X : Scheme.{u}) (x : X) :
    (TopCat.Presheaf.stalk (C := Ab.{u}) (structureSheafModule X).val.presheaf x)
      ≃ₗ[X.presheaf.stalk x] X.presheaf.stalk x := by
  let R := X.presheaf ⋙ forget₂ CommRingCat RingCat
  let : Module (TopCat.Presheaf.stalk (C := RingCat.{u}) R x)
      (TopCat.Presheaf.stalk (C := Ab.{u})
        (SheafOfModules.unit X.ringCatSheaf).val.presheaf x) :=
    PresheafOfModules.instModuleCarrierStalkRingCatCarrierAbPresheafOpensCarrier
      (SheafOfModules.unit X.ringCatSheaf).val x
  let eS : (TopCat.Presheaf.stalk (C := Ab.{u})
      (SheafOfModules.unit X.ringCatSheaf).val.presheaf x)
      ≃ₗ[TopCat.Presheaf.stalk (C := RingCat.{u}) R x]
      TopCat.Presheaf.stalk (C := RingCat.{u}) R x :=
    LocallyFreeRank.unitStalkLEquiv R x
  let eR := SemilinearStalk.commStalkRingEquiv X.presheaf x
  refine
    { toFun := fun m ↦ eR (eS m)
      invFun := fun r ↦ eS.symm (eR.symm r)
      left_inv := fun m ↦ eS.injective (by simp)
      right_inv := fun r ↦ by simp
      map_add' := fun m n ↦ by simp
      map_smul' := ?_ }
  intro r m
  have hsmul : r • m = eR.symm r • m := by
    have h := SemilinearStalk.comm_smul_eq X.presheaf x
      ((SheafOfModules.unit X.ringCatSheaf).val :
        PresheafOfModules (X.presheaf ⋙ forget₂ CommRingCat RingCat)) (eR.symm r) m
    rwa [RingEquiv.apply_symm_apply] at h
  rw [hsmul, eS.map_smul]
  simp [eR, smul_eq_mul]

end AlgebraicGeometry
