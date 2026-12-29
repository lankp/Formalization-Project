/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Stalk/ValuedInCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Filtered
public import Mathlib.CategoryTheory.Limits.Preserves.Filtered
public import Mathlib.Topology.Category.TopCat.OpenNhds
public import Mathlib.Topology.Sheaves.Presheaf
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
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stalk of a presheaf with values in a category

Let `C` be a category and let `F : C ⥤ Type v` be a faithful functor that commutes with
filtered (= directed) colimits, and let `ℱ` be a `C`-valued presheaf on a topological
space `X`. For `x : X`, we prove three assertions corresponding to Tag 007H of the
Stacks Project.

* `stalk_exists`: the directed colimit `ℱ_x = colim_{x ∈ U} ℱ(U)` exists in `C`.
* `stalkUnderlyingSetIso`: the canonical comparison morphism
  `F(ℱ_x) → colim_{x ∈ U} F(ℱ(U)) = (F ∘ ℱ)_x` is an isomorphism in `Type v`.
* `stalkFunctor` and `stalkFunctorObjIso`: the construction `ℱ ↦ ℱ_x` extends to a
  functor `TopCat.Presheaf C X ⥤ C` whose object map agrees (up to canonical iso)
  with `colimit (stalkDiagram x ℱ)`.

The diagram whose colimit defines the stalk is `(OpenNhds.inclusion x).op ⋙ ℱ`,
indexed by the filtered category `(OpenNhds x)ᵒᵖ` — this is exactly the
"open neighbourhoods of `x` ordered by reverse inclusion" directed system of the
informal statement, since for `U V : OpenNhds x` the intersection `U ⊓ V` provides
the common refinement, and on the opposite category the resulting morphisms point
`U ⟶ U ⊓ V ⟵ V`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe v u

namespace DCAG.Topology.CategoryStalk

/-- The category `(OpenNhds x)ᵒᵖ` is filtered. -/
instance openNhds_op_isFiltered {X : TopCat} (x : X) :
    IsFiltered (OpenNhds x)ᵒᵖ := by
  infer_instance

end DCAG.Topology.CategoryStalk
