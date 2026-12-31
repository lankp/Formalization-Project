/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ReflexiveExtensionGate/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Abelian.ShortExact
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
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import SchemeTheory.Divisors.ReflexiveHull.Adjunction

/-!
# Coherence and isomorphisms

## Main results

* `isCoherent_of_iso`: a module isomorphic to a coherent module is coherent.

## References

* [Stacks Project, Tag 0EBJ](https://stacks.math.columbia.edu/tag/0EBJ)
* [Stacks Project, Tag 0EBF](https://stacks.math.columbia.edu/tag/0EBF)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.ReflexiveModules
universe u

namespace DCAG.AlgebraicGeometry.ReflexiveExtensionGate

variable {X : Scheme.{u}}

/-! ### Transport along an isomorphism -/

/-- Reflexivity, as a property of objects of the category of modules on a scheme, is closed
under isomorphisms. -/
instance isReflexive_isClosedUnderIsomorphisms (X : Scheme.{u}) :
    ObjectProperty.IsClosedUnderIsomorphisms (fun F : X.Modules => IsReflexive F) where
  of_iso e hF := isReflexive_of_iso e hF

/-- A module isomorphic to a coherent module is coherent. -/
theorem isCoherent_of_iso {F G : X.Modules} (e : F ≅ G) (hF : F.IsCoherent) :
    G.IsCoherent :=
  ObjectProperty.prop_of_iso (fun M : SheafOfModules.{u} X.ringCatSheaf ↦ M.IsCoherent) e hF

end DCAG.AlgebraicGeometry.ReflexiveExtensionGate
