/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Etale/Morphisms/EtaleLocalHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Etale.Locus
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
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.RingTheory.Unramified.LocalRing

/-!
# Étale homomorphisms of local rings

A local homomorphism between Noetherian local rings is étale when it is flat and unramified as
a homomorphism of local rings. For a finite type algebra over a Noetherian ring, étaleness at a
prime is exactly this condition on the induced homomorphism of local rings.

## Main definitions

* `RingHom.IsEtaleLocalHom` is the predicate that a local homomorphism of Noetherian local
  rings is étale.

## Implementation notes

For an essentially finite type local algebra, `Algebra.FormallyUnramified.iff_map_maximalIdeal_eq`
identifies formal unramifiedness with equality of the extended maximal ideal and the target
maximal ideal together with separability of the residue field extension, and the residue field
extension is automatically finite in this setting. Thus formal unramifiedness together with
essential finite type is precisely the unramifiedness of a homomorphism of local rings used
here. This differs from `RingHom.Etale`, which requires finite presentation rather than merely
essential finite type.

The predicate is an abbreviation, so that the APIs for flatness, formal unramifiedness and
essential finite type apply to it directly. It is stated for ring homomorphisms rather than for
morphisms of schemes, which is where the source places it.

## References

* [Stacks Project, Tag 0258](https://stacks.math.columbia.edu/tag/0258)
* [Stacks Project, Tag 039L](https://stacks.math.columbia.edu/tag/039L)
-/

@[expose] public section

universe u v

namespace RingHom

/-- A local homomorphism between Noetherian local rings is étale if it is flat, formally
unramified, and essentially of finite type. -/
@[stacks 0258, sga "1 I 4.1" "special case", sga "1 III 1.2" "partial"]
abbrev IsEtaleLocalHom {A : Type u} {B : Type v} [CommRing A] [CommRing B]
    [IsNoetherianRing A] [IsNoetherianRing B] [IsLocalRing A] [IsLocalRing B]
    (f : A →+* B) [IsLocalHom f] : Prop :=
  f.Flat ∧ f.FormallyUnramified ∧ f.EssFiniteType

end RingHom
