/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/NoetherianDimensionOne/StalkModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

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
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Stalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace

/-!
# Stalks of a sheaf of modules on a scheme

The stalk of a sheaf of `𝒪_X`-modules at a point `x` of a scheme `X` is a module over the local ring
`𝒪_{X, x}`.

## Main definitions

* `AlgebraicGeometry.NoetherianDimensionOne.schemeStalkModule`: the module structure over the stalk
  of `X.presheaf`.
* `AlgebraicGeometry.NoetherianDimensionOne.schemeStalkModuleRingedSpace`: the module structure over
  the stalk of the structure sheaf of the ringed space `X.toRingedSpace`.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry TopCat

universe u

namespace AlgebraicGeometry.NoetherianDimensionOne

/-- The stalk of a sheaf of modules on a scheme is a module over the stalk of the structure
sheaf. -/
noncomputable instance schemeStalkModule (X : Scheme.{u})
    (M : SheafOfModules.{u} X.ringCatSheaf) (x : X) :
    Module (X.presheaf.stalk x)
      (TopCat.Presheaf.stalk (C := Ab.{u}) M.val.presheaf x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) M.val x

/-- The stalk of a sheaf of modules on a scheme is a module over the stalk of the structure sheaf of
the underlying ringed space. -/
noncomputable instance schemeStalkModuleRingedSpace (X : Scheme.{u})
    (M : SheafOfModules.{u} X.ringCatSheaf) (x : X) :
    Module (DCAG.SheafOfModules.TensorStalkRingedSpace.ringStalk X.toRingedSpace x)
      (DCAG.SheafOfModules.TensorStalkRingedSpace.grpStalk X.toRingedSpace M.val x) :=
  PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
    (R := X.presheaf) M.val x

end AlgebraicGeometry.NoetherianDimensionOne

end
