/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/InvertibleQuotient/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Invertible quotients of a sheaf of modules

Let `X` be a scheme and `E` a sheaf of `𝒪_X`-modules. An *invertible quotient* of `E` is a
surjection `q : E ⟶ L` onto an invertible `𝒪_X`-module. Two of them are equivalent when their
targets are isomorphic under `E`.

## Main definitions

* `DCAG.Divisors.InvertibleQuotient`: a surjection from `E` onto an invertible module sheaf

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits AlgebraicGeometry
open DCAG.SheafOfModules (IsInvertible)

universe v u w

namespace DCAG.Divisors

/-- A surjection from `E` onto an invertible module sheaf. -/
structure InvertibleQuotient (X : Scheme.{u}) (E : X.Modules) where
  /-- The invertible quotient module. -/
  L : X.Modules
  /-- It is invertible. -/
  invertible : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 L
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
