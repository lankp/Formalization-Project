/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CompleteIntersection/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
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

/-- Let `k` be a field. A `k`-algebra `S` is a *global complete intersection over `k`* if either
`S` is the zero ring (`Subsingleton S`), or there are `n, c ≥ 0` and an isomorphism of
`k`-algebras `S ≃ₐ[k] k[x_1, …, x_n]/(f_1, …, f_c)` with `dim S = n - c`.

Here `k[x_1, …, x_n]` is `MvPolynomial (Fin n) k`, the relations `(f_1, …, f_c)` are the ideal
`Ideal.span (Set.range f)` for `f : Fin c → MvPolynomial (Fin n) k`, and the dimension condition
is `c ≤ n` together with `ringKrullDim S = ((n - c : ℕ) : WithBot ℕ∞)`. -/
@[stacks 00S9 "(1)"]
public def IsGlobalCompleteIntersection (k : Type*) [Field k] (S : Type*) [CommRing S]
    [Algebra k S] : Prop :=
  Subsingleton S ∨
    ∃ (n c : ℕ) (f : Fin c → MvPolynomial (Fin n) k)
      (_ : S ≃ₐ[k] (MvPolynomial (Fin n) k ⧸ Ideal.span (Set.range f))),
      c ≤ n ∧ ringKrullDim S = ((n - c : ℕ) : WithBot ℕ∞)

/-- Let `k` be a field. A `k`-algebra `S` is a *local complete intersection over `k`* if there is
a set `s ⊆ S` whose standard opens `D(g)` cover `Spec S`, and such that `S_g = Localization.Away g`
is a global complete intersection over `k` for every `g ∈ s`.

The covering condition is recorded algebraically as `Ideal.span s = ⊤`;
`localCompleteIntersection_cover_iff` is its equivalence with `⨆ g ∈ s, D(g) = ⊤`. -/
@[stacks 00S9 "(2)", ega "IV 19.3.6", sga "6 0 3.2" "special case"]
public def IsLocalCompleteIntersection (k : Type*) [Field k] (S : Type*) [CommRing S]
    [Algebra k S] : Prop :=
  ∃ s : Set S, Ideal.span s = ⊤ ∧
    ∀ g ∈ s, IsGlobalCompleteIntersection k (Localization.Away g)

@[expose] public section



/-- Let `k` be a field. A `k`-algebra `S` is a *complete intersection over `k`* if there are a
regular local `k`-algebra `R`, essentially of finite type over `k`, and a regular sequence
`f_1, …, f_c` in `R` such that `S ≃ₐ[k] R/(f_1, …, f_c)`. The condition `f_1, …, f_c ∈ 𝔪_R` is
contained in `RingTheory.Sequence.IsRegular`, which asks the quotient `R/(f_1, …, f_c)` to be
nonzero. -/
@[stacks 00SD "Items (1)-(4) are the four clauses of the body, in order. The source's condition
`f_1, …, f_c ∈ 𝔪_R` is not stated separately: over the local ring `R` it is equivalent, given
item (3), to the nonvanishing of `R/(f_1, …, f_c)` that Mathlib's `RingTheory.Sequence.IsRegular`
already carries. The source's hypotheses that `S` be local and essentially of finite type over
`k` are omitted, both being consequences of the existence of `R`, as with the finite type
hypothesis in Definition 00S9. The witness `R` is quantified in the universe of `k`."]
public def IsCompleteIntersection (k : Type u) [Field k] (S : Type v) [CommRing S]
    [Algebra k S] : Prop :=
  ∃ (R : Type u) (_ : CommRing R) (_ : Algebra k R) (_ : IsRegularLocalRing R)
    (_ : Algebra.EssFiniteType k R) (fs : List R),
    RingTheory.Sequence.IsRegular R fs ∧ Nonempty (S ≃ₐ[k] R ⧸ Ideal.ofList fs)

end



@[expose] public section

/-- A presentation `S = R[x_1, …, x_n]/(f_1, …, f_c)` of `S` over `R` **is a relative global
complete intersection** if every nonempty fibre of `Spec(S) → Spec(R)` has dimension `n - c`.

The number of variables is `n = Nat.card ι` and the number of relations is `c = Nat.card σ`, the
fibre over a prime `p` of `R` is the spectrum of `p.Fiber S = κ(p) ⊗_R S`, it is nonempty exactly
when that ring is nonzero, and `dim = n - c` is written as the equation
`ringKrullDim (p.Fiber S) + c = n` in `WithBot ℕ∞`. -/
@[stacks 00SP "The source's displayed `S = R[x_1, …, x_n]/(f_1, …, f_c)`, a presentation together
with the dimension property of its fibres; `Algebra.IsRelativeGlobalCompleteIntersection` is the
property of the ring map, defined through this one. Stated for arbitrary finite index types, with
`n = Nat.card ι` and `c = Nat.card σ`. The fibre ring is `Ideal.Fiber p S = κ(p) ⊗[R] S`, and
`dim = n - c` is written additively as `ringKrullDim (p.Fiber S) + Nat.card σ = Nat.card ι` in
`WithBot ℕ∞` rather than with the truncated subtraction `Algebra.Presentation.dimension`."]
public class Algebra.Presentation.IsRelativeGlobalCompleteIntersection {R S : Type*} [CommRing R]
    [CommRing S] [Algebra R S] {ι σ : Type*} [Finite ι] [Finite σ]
    (P : Algebra.Presentation R S ι σ) : Prop where
  /-- For every prime `p` of `R` with nonzero fibre ring `κ(p) ⊗_R S`, the dimension of the fibre
  over `p` equals the number of variables minus the number of relations, written additively. -/
  ringKrullDim_fiber_add_card_eq_card : ∀ (p : Ideal R) [p.IsPrime], Nontrivial (p.Fiber S) →
    ringKrullDim (p.Fiber S) + Nat.card σ = Nat.card ι

/-- A ring map `R → S` is a **relative global complete intersection** if there is a presentation
`S = R[x_1, …, x_n]/(f_1, …, f_c)` such that every nonempty fibre of `Spec(S) → Spec(R)` has
dimension `n - c`, that is, a presentation satisfying
`Algebra.Presentation.IsRelativeGlobalCompleteIntersection`. -/
@[stacks 00SP "Stated for an `R`-algebra `S`, as Mathlib states `Algebra.Smooth` and as the
sibling `Algebra.Syntomic` (00SL) is stated; for a ring map `f : R →+* S` it is
`Algebra.IsRelativeGlobalCompleteIntersection R S` at `f.toAlgebra`. The presentation
`S = R[x_1, …, x_n]/(f_1, …, f_c)` is `Algebra.Presentation R S (Fin n) (Fin c)` and the dimension
condition on it is `Algebra.Presentation.IsRelativeGlobalCompleteIntersection`, through which this
one is defined, as Mathlib defines `Algebra.IsStandardSmoothOfRelativeDimension` through
`Algebra.SubmersivePresentation`."]
public class Algebra.IsRelativeGlobalCompleteIntersection (R : Type*) [CommRing R] (S : Type*)
    [CommRing S] [Algebra R S] : Prop where
  /-- There is a presentation `S = R[x_1, …, x_n]/(f_1, …, f_c)` of `S` over `R` all of whose
  nonempty fibres have dimension `n - c`. -/
  out : ∃ (n c : ℕ) (P : Algebra.Presentation R S (Fin n) (Fin c)),
    P.IsRelativeGlobalCompleteIntersection

end
