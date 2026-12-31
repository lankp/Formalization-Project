/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RingHom/FinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RingHom.FinitePresentation
public import Preliminaries.Tags.StacksAttribute

/-!
# Global complete intersections over a field

## Main definitions

* `IsGlobalCompleteIntersectionOver`: the algebra `k[x₁, …, xₙ]/(f₁, …, f_c)` has dimension `n - c`.
-/

@[expose] public section

/-- An algebra `S` over a field `k` is a *global complete intersection over `k`* if it is zero, or
if `S ≅ k[x₁, …, xₙ]/(f₁, …, f_c)` with `dim S = n - c`. The dimension lies in `WithBot ℕ∞`, so the
equation is written `dim S + c = n`. -/
noncomputable def IsGlobalCompleteIntersectionOver
    (k : Type*) [Field k] (S : Type*) [CommRing S] [Algebra k S] : Prop :=
  Subsingleton S ∨
    ∃ (n c : ℕ) (π : MvPolynomial (Fin n) k →ₐ[k] S) (f : Fin c → MvPolynomial (Fin n) k),
      Function.Surjective π ∧
      RingHom.ker π.toRingHom = Ideal.span (Set.range f) ∧
      ringKrullDim S + (c : WithBot ℕ∞) = (n : WithBot ℕ∞)
