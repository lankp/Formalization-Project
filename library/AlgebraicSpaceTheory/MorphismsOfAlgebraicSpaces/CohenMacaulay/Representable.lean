/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/CohenMacaulay/Representable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.Descent.EtaleLocal.Fiber
public import SchemeTheory.Descent.Germ.Local
public import SchemeTheory.Descent.Germ.OfSchemeHom
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology

/-!
# Cohen–Macaulay morphisms of algebraic spaces, read on étale charts

Cohen–Macaulayness of a morphism of algebraic spaces at a point of its source is a
pointed-chart condition, so it can be computed on any one pointed étale chart. Two
consequences are recorded: the condition at a point is unchanged when the morphism is
replaced by the morphism of charts in a commuting square of étale charts, and for a morphism
between represented presheaves it is exactly Cohen–Macaulayness of the underlying morphism of
schemes at the corresponding scheme point.

## Main results

* `AlgebraicGeometry.MorphismOfGerms.isFlat_ofSchemeHom` is flatness of the germ morphism
  induced by a flat morphism of schemes.

## References

* [Stacks Project, Tag 045R](https://stacks.math.columbia.edu/tag/045R)
* [Stacks Project, Tag 04NC](https://stacks.math.columbia.edu/tag/04NC)
* [Stacks Project, Tag 0E0V](https://stacks.math.columbia.edu/tag/0E0V)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The morphism of germs induced by a flat morphism of schemes at a point of its source is
flat on local rings. -/
theorem MorphismOfGerms.isFlat_ofSchemeHom {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] (x : X) :
    MorphismOfGerms.IsFlat (MorphismOfGerms.ofSchemeHom f x) := by
  exact ⟨⟨⊤, by simp, X.topIso.hom ≫ f, rfl⟩, rfl, Flat.stalkMap (X.topIso.hom ≫ f) _⟩

end AlgebraicGeometry

end
