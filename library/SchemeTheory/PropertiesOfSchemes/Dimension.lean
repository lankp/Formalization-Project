/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/Dimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Tags.StacksAttribute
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
public import Mathlib.AlgebraicGeometry.Artinian
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Preliminaries.Topology.Separation.IsolatedPoint

/-!
# The dimension of a scheme

The dimension of a scheme is the Krull dimension of its underlying space ([Stacks, Tag 04MT]).

## Main results

* `AlgebraicGeometry.topologicalKrullDim_eq_iSup_krullDimOfRing_stalk`: it is the supremum of the
  dimensions of the local rings ([Stacks, Tag 04MU]).
* `AlgebraicGeometry.topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint`: a locally Noetherian scheme
  has dimension zero at a point if and only if the point is isolated ([Stacks, Tag 0H7C]).
* `AlgebraicGeometry.mem_genericPoints_iff_isMax`: the generic points of the irreducible components
  are the maximal points for specialization.
* `AlgebraicGeometry.ringKrullDim_stalk_eq_zero_iff_mem_genericPoints`: they are the points whose
  local ring has dimension zero.

## References

* [Stacks Project, Tag 04MT](https://stacks.math.columbia.edu/tag/04MT)
* [Stacks Project, Tag 04MU](https://stacks.math.columbia.edu/tag/04MU)
* [Stacks Project, Tag 0AAX](https://stacks.math.columbia.edu/tag/0AAX)
* [Stacks Project, Tag 0H7C](https://stacks.math.columbia.edu/tag/0H7C)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The dimension of a scheme is the supremum of the dimensions of its local rings ([Stacks, Tag
04MU]). -/
@[stacks 04MU "dimension_sup_local_rings", ega "IV 5.1.4"]
theorem topologicalKrullDim_eq_iSup_krullDimOfRing_stalk (X : Scheme.{u}) :
    topologicalKrullDim X = ⨆ x : X, ringKrullDim (X.presheaf.stalk x) := by
  rw [topologicalKrullDim, Order.krullDim_eq_iSup_coheight]
  simp_rw [ringKrullDim_stalk_eq_coheight]
  rw [← Equiv.iSup_comp (e := (irreducibleSetEquivPoints (α := X)).toEquiv.symm)]
  exact iSup_congr fun x ↦ by
    simpa using congrArg (fun z : ℕ∞ ↦ (z : WithBot ℕ∞))
      (Order.coheight_orderIso (irreducibleSetEquivPoints (α := X))
        ((irreducibleSetEquivPoints (α := X)).symm x)).symm

/-- A space has dimension zero at an isolated point. -/
private lemma topologicalKrullDimAt_eq_zero_of_isOpen_singleton
    {Y : Type*} [TopologicalSpace Y] (y : Y) (hy : IsOpen ({y} : Set Y)) :
    topologicalKrullDimAt Y y = 0 := by
  obtain ⟨⟨U, hyU, hU, hdim⟩, hle⟩ := topologicalKrullDimAt_isLeast Y y
  refine le_antisymm ?_ ?_
  · have : Subsingleton ({y} : Set Y) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
    exact (hle ⟨{y}, rfl, hy, rfl⟩).trans
      (topologicalKrullDim_zero_of_discreteTopology ({y} : Set Y))
  · let : Nonempty (IrreducibleCloseds U) :=
      ⟨⟨closure {⟨y, hyU⟩}, isIrreducible_singleton.closure, isClosed_closure⟩⟩
    exact hdim ▸ Order.krullDim_nonneg

/-- A point of a locally Noetherian scheme has local dimension zero exactly when it is an
isolated point. -/
@[stacks 0H7C, ega "0 14.1.10" "loc. Noetherian scheme"]
lemma topologicalKrullDimAt_eq_zero_iff_isIsolatedPoint
    (X : Scheme) [IsLocallyNoetherian X] (x : X) :
    topologicalKrullDimAt X x = 0 ↔ IsIsolatedPoint x := by
  constructor
  · intro h
    obtain ⟨⟨U, hxU, hU, hdim⟩, _⟩ := topologicalKrullDimAt_isLeast X x
    let V : X.Opens := ⟨U, hU⟩
    let : IsLocallyArtinian V.toScheme :=
      IsLocallyArtinian.of_topologicalKrullDim_le_zero
        (show topologicalKrullDim U ≤ 0 from hdim ▸ h.le)
    let : DiscreteTopology U := by
      change DiscreteTopology (↥V.toScheme)
      infer_instance
    change IsOpen ({x} : Set X)
    simpa using hU.isOpenMap_subtype_val ({⟨x, hxU⟩} : Set U) (isOpen_discrete _)
  · intro h
    exact topologicalKrullDimAt_eq_zero_of_isOpen_singleton x h

/-- A point of a scheme is the generic point of an irreducible component if and only if it is
maximal for the specialization order. -/
theorem mem_genericPoints_iff_isMax (X : Scheme.{u}) (x : X) :
    x ∈ genericPoints X ↔ IsMax x := by
  constructor
  · intro hx b hb
    refine Scheme.le_iff_specializes.mpr (specializes_iff_mem_closure.mpr ?_)
    exact hx.2 isIrreducible_singleton.closure
      (specializes_iff_closure_subset.mp (Scheme.le_iff_specializes.mp hb))
      (subset_closure (Set.mem_singleton b))
  · intro hx
    obtain ⟨C, hC, hxC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible
      (closure ({x} : Set X)) isIrreducible_singleton.closure
    have hη : IsGenericPoint (genericPoints.ofComponent (α := X) ⟨C, hC⟩ : X) C :=
      genericPoints.isGenericPoint_ofComponent ⟨C, hC⟩
    have hηx : (genericPoints.ofComponent (α := X) ⟨C, hC⟩ : X) ⤳ x :=
      hη.specializes_iff_mem.mpr (hxC (subset_closure (Set.mem_singleton x)))
    change closure ({x} : Set X) ∈ irreducibleComponents X
    rw [Set.Subset.antisymm (specializes_iff_closure_subset.mp hηx)
      (specializes_iff_closure_subset.mp
        (Scheme.le_iff_specializes.mp (hx (Scheme.le_iff_specializes.mpr hηx))))]
    exact (genericPoints.ofComponent (α := X) ⟨C, hC⟩).2

/-- The local ring of a scheme at a point has Krull dimension zero if and only if the point is the
generic point of an irreducible component ([EGA, I 2.4.3]). -/
@[ega "I 2.4.3"]
theorem ringKrullDim_stalk_eq_zero_iff_mem_genericPoints (X : Scheme.{u}) (x : X) :
    ringKrullDim (X.presheaf.stalk x) = (0 : WithBot ℕ∞) ↔ x ∈ genericPoints X := by
  rw [ringKrullDim_stalk_eq_coheight, ← WithBot.coe_zero, WithBot.coe_eq_coe,
    Order.coheight_eq_zero, ← mem_genericPoints_iff_isMax]

end AlgebraicGeometry

add_to_stacks 04MT "dimension of a scheme" topologicalKrullDim
add_to_ega "0 14.1.2" topologicalKrullDim
add_to_stacks 04MT "dimension of a scheme at a point" topologicalKrullDimAt
add_to_stacks 04MU "dimension_sup_at_points"
  TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt
