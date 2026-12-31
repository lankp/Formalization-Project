/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionsExact/Discharge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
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
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# The long exact cohomology sequence over an open subset

The groups `Hⁿ(U, -)` of sheaves of modules form a cohomological δ-functor, and `H⁰(U, -)` is
`Γ(U, -)`.

## Main definitions

* `IsCohomologyDeltaFunctor R U D`: the δ-functor `D` is `Γ(U, -)` in degree zero and `Hⁿ(U, -)` in
  positive degrees `n`.
* `isCohomologyDeltaFunctorRightDerived`: this holds for the right derived δ-functor of `Γ(U, -)`.

## References

* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u w

namespace DCAG.CohomologyVanishing

variable {X : Type u} [TopologicalSpace X]
  (R : Sheaf (Opens.grothendieckTopology X) RingCat)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{w}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EnoughInjectives (SheafOfModules.{w} R)]

/-- A cohomological δ-functor on sheaves of modules is the cohomology over the open `U` if its
degree-zero part is `Γ(U, -)` and its positive-degree parts are the functors `Hⁿ(U, -)`. -/
structure IsCohomologyDeltaFunctor (U : Opens X)
    (D : DeltaFunctor (SheafOfModules.{w} R) AddCommGrpCat) where
  /-- The degree-zero part of `D` is sections over `U`. -/
  isoZero : D.functor 0 ≅ secF R U
  /-- The positive-degree parts of `D` are the cohomology functors over `U`. -/
  isoSucc : ∀ m : ℕ, D.functor (m + 1) ≅ Hfunctor R U (m + 1)

/-- **The long exact cohomology sequence over an open `U`**: the right derived
δ-functor of `Γ(U, -)` is the cohomology over `U`. -/
noncomputable def isCohomologyDeltaFunctorRightDerived [HasDerivedCategory (SheafOfModules.{w} R)]
    [HasDerivedCategory AddCommGrpCat.{w}] (U : Opens X) :
    IsCohomologyDeltaFunctor R U
      (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives (secF R U)) where
  isoZero := Functor.rightDerivedZeroIsoSelf (secF R U)
  isoSucc _ := Iso.refl _

end DCAG.CohomologyVanishing
