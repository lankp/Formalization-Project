/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/IntegralSource.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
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
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Properties
public import Preliminaries.Topology.Irreducible.DenseFibres
import Preliminaries.Tags.EgaSgaAttribute

/-!
# An open morphism with irreducible generic fibre has irreducible source

Let `f : X ⟶ Y` be an open morphism onto an irreducible scheme. The fibre over the generic point is
dense in `X`; if it is irreducible, so is `X`.

## Main results

* `AlgebraicGeometry.irreducibleSpace_of_isOpenMap_of_irreducibleSpace_fiber`
* `AlgebraicGeometry.isGenericPoint_apply_of_denseRange`: a morphism with dense range maps a generic
  point to a generic point.
* `AlgebraicGeometry.apply_genericPoint_of_isOpenMap`: an open morphism of irreducible schemes maps
  the generic point to the generic point.

## References

* [Stacks Project, Lemma 5.8.14 (Tag 004Z)](https://stacks.math.columbia.edu/tag/004Z)
* [Stacks Project, Lemma 37.27.5 (Tag 0559)](https://stacks.math.columbia.edu/tag/0559)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes with dense range sends a generic point of its source to a generic point of
its target. -/
theorem isGenericPoint_apply_of_denseRange {X Y : Scheme.{u}} (h : X ⟶ Y)
    (hd : Dense (Set.range h)) {x : X} (hx : IsGenericPoint x Set.univ) :
    IsGenericPoint (h x) Set.univ := by
  have him := hx.image h.continuous
  rwa [Set.image_univ, hd.closure_eq] at him

/-- The set theoretic fibre of a morphism of schemes over a point whose closure is the whole target
is irreducible as soon as the scheme theoretic fibre there is. -/
theorem isIrreducible_preimage_singleton {X Y : Scheme.{u}} (f : X ⟶ Y) (η : Y)
    [IrreducibleSpace (f.fiber η)] : IsIrreducible (f ⁻¹' {η}) := by
  rw [← f.range_fiberι η, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _ (f.fiberι η).continuous.continuousOn

/-- An open map between irreducible schemes sends the generic point to the generic point: its range
is a nonempty open subset of the target, hence dense. -/
theorem apply_genericPoint_of_isOpenMap {X Y : Scheme.{u}} (f : X ⟶ Y) [IrreducibleSpace X]
    [IrreducibleSpace Y] (hf : IsOpenMap f) : f (genericPoint X) = genericPoint Y := by
  have hrange : Dense (Set.range f) := by
    rw [← Set.image_univ]
    refine (preirreducibleSpace_iff_open_dense Y).mp inferInstance (hf _ isOpen_univ) ?_
    exact ⟨f (genericPoint X), genericPoint X, trivial, rfl⟩
  refine (isGenericPoint_apply_of_denseRange f hrange ?_).eq ?_ <;>
    simpa using genericPoint_spec _

/-- A morphism of schemes which is an open map onto an irreducible target and whose fibre over the
generic point of the target is irreducible has irreducible source. -/
@[ega "IV 2.3.5" "(iii), special case"]
theorem irreducibleSpace_of_isOpenMap_of_irreducibleSpace_fiber {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IrreducibleSpace Y] (hf : IsOpenMap f) (η : Y) (hη : IsGenericPoint η Set.univ)
    [IrreducibleSpace (f.fiber η)] : IrreducibleSpace X := by
  refine irreducibleSpace_of_isOpenMap_of_dense_isIrreducible_fiber hf ?_
  refine Dense.mono (Set.singleton_subset_iff.mpr ?_) (dense_iff_closure_eq.mpr hη)
  exact isIrreducible_preimage_singleton f η

end AlgebraicGeometry
