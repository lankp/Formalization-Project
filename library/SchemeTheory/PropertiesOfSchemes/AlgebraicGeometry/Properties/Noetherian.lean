/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Properties/Noetherian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Topology.Noetherian.Defs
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
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary

/-!
# The topological space of a locally Noetherian scheme

## Main results

* `AlgebraicGeometry.isLocallyNoetherianSpace_of_isLocallyNoetherian`: the space of a locally
  Noetherian scheme is locally Noetherian.
* `AlgebraicGeometry.finite_irreducibleComponents_of_isCompact`: a quasi-compact open of a locally
  Noetherian scheme has finitely many irreducible components.

## References

* [Stacks Project, Tag 01OZ](https://stacks.math.columbia.edu/tag/01OZ)
-/

public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The underlying topological space of a locally Noetherian scheme is locally Noetherian. -/
@[stacks 01OZ "the (locally) half: a locally Noetherian scheme has a locally Noetherian space"]
theorem isLocallyNoetherianSpace_of_isLocallyNoetherian
    (X : Scheme) [IsLocallyNoetherian X] :
    IsLocallyNoetherianSpace X := by
  intro x
  obtain ⟨i, y, rfl⟩ := X.affineCover.exists_eq x
  let f := X.affineCover.f i
  let _ := IsLocallyNoetherian.component_noetherian ⟨_, isAffineOpen_opensRange f⟩
  refine ⟨_, f.opensRange.2, ⟨y, rfl⟩, ?_⟩
  convert! noetherianSpace_of_isAffineOpen f.opensRange (isAffineOpen_opensRange f)

/-- A quasi-compact open of a locally Noetherian scheme has finitely many irreducible components
([EGA, 0 2.2.5], [EGA, I 7.3.3], [EGA, IV 2.3.6]). -/
theorem finite_irreducibleComponents_of_isCompact (X : Scheme.{u}) [IsLocallyNoetherian X]
    (U : X.Opens) (hU : IsCompact (U : Set X)) : (irreducibleComponents U).Finite := by
  have : CompactSpace (U : Type u) := isCompact_iff_compactSpace.mp hU
  have : IsNoetherian (U : Scheme.{u}) := ⟨⟩
  exact finite_irreducibleComponents_of_isNoetherian (X := (U : Scheme.{u}))

end AlgebraicGeometry

end
