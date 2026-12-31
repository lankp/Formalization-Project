/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/Morphisms/EtaleLocalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Limits.Filtered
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
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.QuasiFinite
public import Mathlib.RingTheory.RingHom.Unramified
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
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Étale homomorphisms of local rings

A local homomorphism between Noetherian local rings is étale when it is flat and unramified as a
homomorphism of local rings. For a finite type algebra over a Noetherian ring, étaleness at a prime
is exactly this condition on the induced homomorphism of local rings.

## Main definitions

* `RingHom.IsEtaleLocalHom`: a local homomorphism between Noetherian local rings is étale if it is
  flat, formally unramified, and essentially of finite type.

## References

* [Stacks Project, Tag 0258](https://stacks.math.columbia.edu/tag/0258)
* [Stacks Project, Tag 039L](https://stacks.math.columbia.edu/tag/039L)
-/

@[expose] public section

universe u v

namespace RingHom

/-- A local homomorphism between Noetherian local rings is étale if it is flat, formally unramified,
and essentially of finite type. -/
@[stacks 0258, sga "1 I 4.1" "special case", sga "1 III 1.2" "partial"]
abbrev IsEtaleLocalHom {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) [IsLocalHom f] : Prop :=
  f.Flat ∧ f.FormallyUnramified ∧ f.EssFiniteType

end RingHom
