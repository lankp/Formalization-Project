/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/CohenMacaulay/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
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
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.RingTheory.PicardGroup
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
public import Mathlib.RingTheory.KrullDimension.Field
public import Preliminaries.CommutativeAlgebra.Depth.RingEquiv

/-!
# Cohen–Macaulay modules and rings

## Main definitions

* `Module.IsMaximalCohenMacaulay`: `depth_𝔪(M) = dim(R)`, for a module `M` over a local ring `R`.
* `Module.IsCohenMacaulayAtMaximalIdeal`: `depth_𝔪(M) = dim(Supp(M))`, for a module `M` over a local
  ring `R`.
* `Module.IsCohenMacaulay`: `M_𝔭` is a Cohen–Macaulay `R_𝔭`-module for every prime `𝔭` in the
  support of `M`.
* `IsCohenMacaulayModule`: `depth_𝔪(M) = dim(Supp(M))`, for a finite module over a Noetherian local
  ring.
* `IsCohenMacaulayLocalRing`: a Noetherian local ring that is Cohen–Macaulay over itself.
* `localRingDepth`: the depth of a local ring along its maximal ideal.
* `IsCohenMacaulayLocalRingPropForm`: a Noetherian local ring whose depth is its dimension.
* `IsCohenMacaulayRing`: a Noetherian ring all of whose localizations at primes are Cohen–Macaulay.

## Implementation notes

Depths lie in `ℕ∞` and dimensions in `WithBot ℕ∞`; the equations are read in `WithBot ℕ∞`. The first
three definitions assume neither that `R` is Noetherian nor that `M` is finite. The zero module is
Cohen–Macaulay but not maximal Cohen–Macaulay.

## References

* [Stacks Project, Tag 00N3](https://stacks.math.columbia.edu/tag/00N3)
* [Stacks Project, Tag 00N8](https://stacks.math.columbia.edu/tag/00N8)
* [Stacks Project, Tag 00NC](https://stacks.math.columbia.edu/tag/00NC)
* [Stacks Project, Tag 00NF](https://stacks.math.columbia.edu/tag/00NF)
* [Stacks Project, Tag 0AAH](https://stacks.math.columbia.edu/tag/0AAH)

## Tags

Cohen-Macaulay module, maximal Cohen-Macaulay module, Cohen-Macaulay ring, depth, Krull dimension,
dimension of support, local ring, localization
-/

@[expose] public section

section

/-- A module `M` over a local ring `(R, 𝔪)` is *maximal Cohen–Macaulay* if `depth_𝔪(M) = dim(R)`. -/
@[stacks 00NF,
  ega "IV 7.5.3"]
def Module.IsMaximalCohenMacaulay (R : Type*) [CommRing R] [IsLocalRing R] (M : Type*)
    [AddCommGroup M] [Module R M] : Prop :=
  (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) = ringKrullDim R

/-- Whether a local ring is Cohen–Macaulay depends only on its isomorphism class. -/
theorem Module.isMaximalCohenMacaulay_self_iff_of_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B) :
    Module.IsMaximalCohenMacaulay A A ↔ Module.IsMaximalCohenMacaulay B B := by
  simp only [Module.IsMaximalCohenMacaulay, Module.depth_self_eq_of_ringEquiv e,
    ringKrullDim_eq_of_ringEquiv e]

/-- A field is a maximal Cohen–Macaulay module over itself. -/
theorem isMaximalCohenMacaulay_self_of_isField (A : Type*) [CommRing A] [IsLocalRing A]
    (h : IsField A) : Module.IsMaximalCohenMacaulay A A := by
  rw [Module.IsMaximalCohenMacaulay, IsLocalRing.isField_iff_maximalIdeal_eq.mp h,
    Module.depth_bot_eq_zero A, ringKrullDim_eq_zero_of_isField h]
  rfl

/-! ## Cohen–Macaulay modules over a not necessarily local ring -/

namespace Module

/-- An `R`-module `M` is *Cohen–Macaulay* if `depth_{𝔭R_𝔭}(M_𝔭) = dim Supp(M_𝔭)` for every prime `𝔭`
in the support of `M`. -/
@[stacks 0AAH,
  ega "0 16.5.13",
  ega "IV 5.7.1" "special case",
  ega "IV 7.5.3"]
def IsCohenMacaulay (R : Type*) [CommRing R] (M : Type*) [AddCommGroup M]
    [Module R M] : Prop :=
  ∀ p ∈ support R M,
    (depth (Localization.AtPrime p.asIdeal)
        (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal))
        (LocalizedModule p.asIdeal.primeCompl M) : WithBot ℕ∞) =
      supportDim (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl M)

end Module

/-! ## Cohen–Macaulay modules over a local ring -/

/-- A module `M` over a local ring `(R, 𝔪)` is *Cohen–Macaulay* if `depth_𝔪(M) = dim(Supp(M))`. -/
@[stacks 00N3,
  ega "0 16.5.1" "CM module def",
  ega "IV 7.5.3"]
def Module.IsCohenMacaulayAtMaximalIdeal (R : Type*) [CommRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] : Prop :=
  (Module.depth R (IsLocalRing.maximalIdeal R) M : WithBot ℕ∞) = Module.supportDim R M

/-! ## Cohen–Macaulay local rings -/

section

open Order

/-- A finite module `M` over a Noetherian local ring `R` is *Cohen–Macaulay* if
its depth with respect to the maximal ideal of `R` equals the Krull dimension
of its support inside `Spec R`. -/
@[ega "0 16.5.1" "CM module def", ega "IV 5.7.1" "F is Cohen–Macaulay at x", ega "IV 7.5.3"]
def IsCohenMacaulayModule (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M] : Prop :=
  Module.depthSup R (IsLocalRing.maximalIdeal R) M =
    (Order.krullDim (Module.support R M) : WithBot ℕ∞)

/-- A Noetherian local ring `R` is called *Cohen–Macaulay* if it is
Cohen–Macaulay as a module over itself. -/
@[stacks 00N8, ega "0 16.5.13" "local ring", ega "0 16.5.1", ega "IV 5.7.1", ega "IV 7.5.3"]
def IsCohenMacaulayLocalRing (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    Prop :=
  IsCohenMacaulayModule R R

/-- A Noetherian local ring is Cohen–Macaulay precisely when it is Cohen–Macaulay as a module over
itself. -/
theorem isCohenMacaulayLocalRing_iff_isCohenMacaulayModule_self
    (R : Type*) [CommRing R] [IsNoetherianRing R] [IsLocalRing R] :
    IsCohenMacaulayLocalRing R ↔ IsCohenMacaulayModule R R :=
  Iff.rfl

end

end

/-! ## Cohen–Macaulay rings -/

/-- The depth of a (Noetherian local) commutative ring `R` is the supremum,
taken in `ℕ∞`, of the lengths of `R`-regular sequences whose entries all lie
in the maximal ideal of `R`. -/
@[ega "0 16.4.5" "special case", sga "2 III 2.8" "special case"]
noncomputable def localRingDepth (R : Type*) [CommRing R] [IsLocalRing R] : ℕ∞ :=
  ⨆ (s : { s : List R // (∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal R) ∧
                          RingTheory.Sequence.IsRegular R s }),
    (s.val.length : ℕ∞)

/-- A Noetherian local ring is *Cohen–Macaulay* if its depth equals its Krull
dimension. -/
@[ega "0 16.5.1", ega "IV 5.7.1", ega "IV 7.5.3"]
def IsCohenMacaulayLocalRingPropForm (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : Prop :=
  (localRingDepth R : WithBot ℕ∞) = ringKrullDim R

/-- A Noetherian ring `R` is *Cohen–Macaulay* if every localisation `R_𝔭` at a
prime ideal `𝔭` is a Cohen–Macaulay local ring. -/
@[stacks 00NC, ega "0 16.5.13", ega "IV 7.5.3"]
def IsCohenMacaulayRing (R : Type*) [CommRing R] [IsNoetherianRing R] : Prop :=
  ∀ (P : Ideal R) [P.IsPrime],
    IsCohenMacaulayLocalRingPropForm (Localization.AtPrime P)

/-- A Noetherian ring `R` is Cohen–Macaulay if and only if every localisation `R_𝔭` at a prime
ideal `𝔭` is a Cohen–Macaulay local ring. -/
theorem isCohenMacaulayRing_iff (R : Type*) [CommRing R] [IsNoetherianRing R] :
    IsCohenMacaulayRing R ↔
      ∀ (P : Ideal R) [P.IsPrime],
        IsCohenMacaulayLocalRingPropForm (Localization.AtPrime P) := Iff.rfl
