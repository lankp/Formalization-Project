/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteIntersection/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RegularLocalRing.Defs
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
public import Mathlib.Topology.Sheaves.Init
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Complete intersections

## Main definitions

* `IsGlobalCompleteIntersection`: a `k`-algebra `k[x_1, …, x_n] ⧸ (f_1, …, f_c)` of dimension
  `n - c`, or zero.
* `IsLocalCompleteIntersection`: an algebra that is a global complete intersection on an open cover.
* `IsCompleteIntersection`: the quotient of a regular local ring, essentially of finite type over
  `k`, by a regular sequence.
* `Algebra.Presentation.IsRelativeGlobalCompleteIntersection`: a presentation
  `R[x_1, …, x_n] ⧸ (f_1, …, f_c)` whose nonempty fibres have dimension `n - c`.
* `Algebra.IsRelativeGlobalCompleteIntersection`: an algebra with such a presentation.

## References

* [Stacks Project, Tag 00S9](https://stacks.math.columbia.edu/tag/00S9)
* [Stacks Project, Tag 00SD](https://stacks.math.columbia.edu/tag/00SD)
* [Stacks Project, Tag 00SP](https://stacks.math.columbia.edu/tag/00SP)
-/

@[expose] public section

universe u v

/-- A `k`-algebra `S` is a *global complete intersection over the field `k`* if `S = 0` or
`S ≃ₐ[k] k[x_1, …, x_n]/(f_1, …, f_c)` with `dim S = n - c`. -/
@[stacks 00S9 "(1)"]
def IsGlobalCompleteIntersection (k : Type*) [Field k] (S : Type*) [CommRing S]
    [Algebra k S] : Prop :=
  Subsingleton S ∨
    ∃ (n c : ℕ) (f : Fin c → MvPolynomial (Fin n) k)
      (_ : S ≃ₐ[k] (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f))),
      c ≤ n ∧ ringKrullDim S = ((n - c : ℕ) : WithBot ℕ∞)

/-- A `k`-algebra `S` is a *local complete intersection over the field `k`* if `Spec S` is covered
by standard opens `D(g)` such that `S_g` is a global complete intersection over `k`. -/
@[stacks 00S9 "(2)", ega "IV 19.3.6", sga "6 0 3.2" "special case"]
def IsLocalCompleteIntersection (k : Type*) [Field k] (S : Type*) [CommRing S]
    [Algebra k S] : Prop :=
  ∃ s : Set S, Ideal.span s = ⊤ ∧
    ∀ g ∈ s, IsGlobalCompleteIntersection k (Localization.Away g)

/-- Let `k` be a field. A `k`-algebra `S` is a *complete intersection over `k`* if there are a
regular local `k`-algebra `R`, essentially of finite type over `k`, and a regular sequence
`f_1, …, f_c` in `R` such that `S ≃ₐ[k] R/(f_1, …, f_c)`. The condition `f_1, …, f_c ∈ 𝔪_R` is
contained in `RingTheory.Sequence.IsRegular`, which asks the quotient `R/(f_1, …, f_c)` to be
nonzero. -/
@[stacks 00SD]
def IsCompleteIntersection (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : IsRegularLocalRing R)
    (_ : Algebra.EssFiniteType k R) (fs : List R),
    RingTheory.Sequence.IsRegular R fs ∧ Nonempty (S ≃ₐ[k] R ⧸ Ideal.ofList fs)

/-- A presentation `S = R[x_1, …, x_n]/(f_1, …, f_c)` of `S` over `R` **is a relative global
complete intersection** if every nonempty fibre of `Spec(S) → Spec(R)` has dimension `n - c`. -/
@[stacks 00SP]
class Algebra.Presentation.IsRelativeGlobalCompleteIntersection {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation R S ι σ) : Prop where
  /-- For every prime `p` of `R` with nonzero fibre ring `κ(p) ⊗_R S`, the dimension of the fibre
  over `p` equals the number of variables minus the number of relations, written additively. -/
  ringKrullDim_fiber_add_card_eq_card : ∀ (p : Ideal R) [p.IsPrime], Nontrivial (p.Fiber S) →
    ringKrullDim (p.Fiber S) + Nat.card σ = Nat.card ι

/-- An `R`-algebra `S` is a **relative global complete intersection** if it has a presentation
`S = R[x_1, …, x_n]/(f_1, …, f_c)` such that every nonempty fibre of `Spec(S) → Spec(R)` has
dimension `n - c`. -/
@[stacks 00SP]
class Algebra.IsRelativeGlobalCompleteIntersection (R : Type*) [CommRing R] (S : Type*)
    [CommRing S] [Algebra R S] : Prop where
  /-- There is a presentation `S = R[x_1, …, x_n]/(f_1, …, f_c)` of `S` over `R` all of whose
  nonempty fibres have dimension `n - c`. -/
  out : ∃ (n c : ℕ) (P : Algebra.Presentation R S (Fin n) (Fin c)),
    P.IsRelativeGlobalCompleteIntersection
