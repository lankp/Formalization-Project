/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/SubsetSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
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
public import Preliminaries.SheavesOnSpaces.Limits.GermPullbackComparison

/-!
# Open neighbourhoods of a subset

## Main definitions

* `DCAG.Topology.OpenNhdsSet`: the open neighbourhoods of a subset of a topological space, ordered
  by inclusion. They form a cofiltered category.
* `DCAG.Topology.openNhdsSetInclusion`: its inclusion into the category of open subsets.

## References

* [Stacks Project, Tag 09V3](https://stacks.math.columbia.edu/tag/09V3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.GermPullbackComparison (pullbackToGerm pullbackToGerm_unit pullbackToGerm_isIso)

namespace DCAG.Topology

universe u

variable {X : TopCat.{u}}

/-- The open neighbourhoods of a subset, ordered by inclusion. -/
abbrev OpenNhdsSet (Z : Set X) :=
  ObjectProperty.FullSubcategory ((fun U : Opens X ↦ Z ⊆ U) : ObjectProperty (Opens X))

/-- The inclusion of the category of open neighbourhoods of `Z` into that of open subsets. -/
def openNhdsSetInclusion (Z : Set X) : OpenNhdsSet Z ⥤ Opens X :=
  ObjectProperty.ι ((fun U : Opens X ↦ Z ⊆ U) : ObjectProperty (Opens X))

/-- The open neighbourhoods of a subset form a cofiltered category. -/
instance openNhdsSet_isCofiltered (Z : Set X) : IsCofiltered (OpenNhdsSet Z) where
  nonempty := ⟨⟨⊤, Set.subset_univ Z⟩⟩
  cone_objs U V := ⟨⟨U.obj ⊓ V.obj, fun _ hx ↦ ⟨U.property hx, V.property hx⟩⟩,
    ObjectProperty.homMk (homOfLE inf_le_left),
    ObjectProperty.homMk (homOfLE inf_le_right), trivial⟩
  cone_maps {U _} _ _ := ⟨U, 𝟙 U, ObjectProperty.hom_ext _ (Subsingleton.elim _ _)⟩

end DCAG.Topology

end
