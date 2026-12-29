/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleQuotient/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.Exact
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Invertible quotients of a sheaf of modules, and their base change

Let `X` be a scheme and `E` a sheaf of `𝒪_X`-modules. An *invertible quotient* of `E` is a
surjection `q : E ⟶ L` onto an invertible `𝒪_X`-module. Tag 0B3V identifies these, up to
isomorphism of the target, with the sections of the projective bundle `𝐏(E) → X`, and
identifies the conormal sheaf of such a section with `ker(q) ⊗ L^{⊗ -1}`.

This file carries the module-theoretic half of that tag: the vocabulary of invertible
quotients, the characterization of a negative first tensor power by a trivializing pairing,
and the two base-change comparisons `ker(q)` and `L^{⊗ -1}` are required to satisfy.

## Main definitions

* `DCAG.Divisors.InvertibleQuotient`: a surjection from `E` onto an invertible module sheaf,
  with `DCAG.Divisors.InvertibleQuotient.IsEquivalent`,
  `DCAG.Divisors.invertibleQuotientSetoid` and `DCAG.Divisors.InvertibleQuotientClass`
  recording when two of them are to be identified.

## Implementation notes

The negative first tensor power is, by `DCAG.SheafOfModules.Invertible.tensorPower`, the
image of the structure sheaf under the quasi-inverse of the autoequivalence `· ⊗ L`. So a
module `M` with `M ⊗ L ≅ 𝒪` is identified with it by transporting that isomorphism through the
quasi-inverse and cancelling with the unit of the equivalence; no local structure of `L` and no
coherence of the tensor product is used.

**Both base-change comparisons are stated with an extra hypothesis, and are therefore left
untagged.** Each of the two hypotheses is a result owned by another part of the development,
and neither is on `main`:

* `quotientKernelBaseChangeIso` assumes `PreservesLimit (parallelPair q 0)` for the pullback
  functor, that is, that pullback of sheaves of modules is left exact on the short exact
  sequence `0 → ker q → E → L → 0`. This is true because `L` is invertible, hence flat. The
  comparison itself needs none of that: it exists as `quotientKernelBaseChangeMap`, it is the
  only morphism with the required normalization, and it is an epimorphism. By
  `mono_quotientKernelBaseChangeMap_iff` the hypothesis may be replaced by the single
  statement that pullback carries `ker q ⟶ E` to a monomorphism, which is what
  `quotientKernelBaseChangeIsoOfMono` assumes. Where the quotient happens to be a split
  epimorphism even that is discharged, by
  `preservesLimit_parallelPair_zero_pullback_of_isSplitEpi`.

  The general case is not reachable from what is on `main`. The argument is the split case
  applied on a cover trivializing `L` — which Tag 0B8M now supplies, `L` being invertible
  hence finite locally free of rank one — and then glued. The gluing has no foothold:
  `SheafOfModules.pullback` is defined in Mathlib as `(pushforward φ).leftAdjoint`, and
  `PresheafOfModules.pullback` likewise as a left adjoint obtained from adjoints at each object, so
  neither has a description of its sections, of its restriction to an open, or of its stalks.
  Tag 0B8M is therefore no longer the obstruction; the objectwise description of the pullback
  of sheaves of modules is.
* `inverseQuotientBaseChangeIso` assumes a trivializing pairing
  `g^*(L^{⊗ -1}) ⊗ g^*L ≅ 𝒪_{X'}`. This is the monoidality of the pullback of sheaves of
  modules, Tag 01CD, at the one pair `(L^{⊗ -1}, L)`.

  **That hypothesis is now discharged**, in
  `StacksFrontier/AlgebraicGeometry/InvertibleQuotient/BaseChange.lean`: Tag 01CD is proved
  unconditionally as `DCAG.RingedSpace.isIso_comparison`, so
  `DCAG.Divisors.inverseQuotientBaseChangePairing` builds the pairing and
  `DCAG.Divisors.inverseQuotientBaseChange` is the inverse-line comparison with no
  hypothesis beyond `Q'.L ≅ g^* Q.L`. This clause of Tag 0B3V's base change is therefore
  complete; the hypothesis-taking form is kept here because it also records the
  normalization — the identification is the one determined by the pairing, by
  `isoTensorPowerNegOne_hom_tensor`, and tensoring the conclusion with `g^*L` and composing
  with the canonical trivialization of `Q'.L^{⊗ -1} ⊗ Q'.L` returns the pairing.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry
-- NOTE: inside `namespace DCAG.SheafOfModules.Invertible` the bare name `IsInvertible`
-- resolves to the ENCLOSING namespace's `DCAG.SheafOfModules.IsInvertible` as soon as that
-- constant is in scope, silently overriding this `open` with no ambiguity error — so adding an
-- import could change what those declarations are about. The four uses in that namespace are
-- therefore written out in full. Do not shorten them.
open AlgebraicGeometry.SheafOfModules (IsInvertible)

universe v u w

namespace DCAG.Divisors

open DCAG.SheafOfModules.Invertible

/-- A surjection from `E` onto an invertible module sheaf. -/
structure InvertibleQuotient (X : Scheme.{u}) (E : X.Modules) where
  /-- The invertible quotient module. -/
  L : X.Modules
  /-- It is invertible. -/
  invertible : IsInvertible X.presheaf X.ringCatSheaf.2 L
  /-- The quotient map. -/
  q : E ⟶ L
  /-- The quotient map is surjective. -/
  epi : Epi q

/-- Isomorphism of quotient targets commuting with the quotient maps. -/
def InvertibleQuotient.IsEquivalent {X : Scheme.{u}} {E : X.Modules}
    (Q R : InvertibleQuotient X E) : Prop :=
  ∃ α : Q.L ≅ R.L, Q.q ≫ α.hom = R.q

/-- Quotients are identified when their targets are isomorphic over `E`. -/
def invertibleQuotientSetoid (X : Scheme.{u}) (E : X.Modules) :
    Setoid (InvertibleQuotient X E) where
  r := InvertibleQuotient.IsEquivalent
  iseqv := ⟨
    (by intro Q; exact ⟨Iso.refl _, by simp⟩),
    (by intro Q R h; obtain ⟨α, hα⟩ := h
        exact ⟨α.symm, by simp [← hα]⟩),
    (by intro Q R S h₁ h₂
        obtain ⟨α, hα⟩ := h₁
        obtain ⟨β, hβ⟩ := h₂
        exact ⟨α ≪≫ β, by rw [Iso.trans_hom, ← Category.assoc, hα, hβ]⟩)⟩

/-- Isomorphism classes of invertible quotients of `E`. -/
abbrev InvertibleQuotientClass (X : Scheme.{u}) (E : X.Modules) :=
  Quotient (invertibleQuotientSetoid X E)

end DCAG.Divisors
