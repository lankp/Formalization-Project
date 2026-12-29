/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.HomologicalAlgebra.ProjectiveResolution.LeftDerived

/-!
# Tensoring a short exact sequence of modules with a complex of flat modules

For a commutative ring `A`, a short exact sequence `0 → M₁ → M₂ → M₃ → 0` of `A`-modules and a
chain complex `K` of flat `A`-modules, the sequence of chain complexes
`0 → M₁ ⊗ K → M₂ ⊗ K → M₃ ⊗ K → 0` is short exact.

## Main definitions

* `ModuleCat.tensorShortComplex`: the short complex of chain complexes.

## Main results

* `ModuleCat.tensorShortComplex_shortExact`
* `ModuleCat.mono_δ_tensorShortComplex`: for a projective resolution `P` of `N`, the connecting
  homomorphism `H₁(M₃ ⊗ P) ⟶ H₀(M₁ ⊗ P)` is a monomorphism when `M₂` is flat.
* `ModuleCat.isIso_δ_tensorShortComplex`: it is an isomorphism when moreover `M₁ ⊗ N ⟶ M₂ ⊗ N` is
  zero.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits

universe u

noncomputable section

namespace ModuleCat

variable {A : Type u} [CommRing A]

/-- The short complex of chain complexes `S.X₁ ⊗ K ⟶ S.X₂ ⊗ K ⟶ S.X₃ ⊗ K` obtained by tensoring
a short complex `S` of `A`-modules with a chain complex `K` of `A`-modules. -/
def tensorShortComplex (S : ShortComplex (ModuleCat.{u} A))
    (K : ChainComplex (ModuleCat.{u} A) ℕ) : ShortComplex (ChainComplex (ModuleCat.{u} A) ℕ) where
  X₁ := ((tensorLeft S.X₁).mapHomologicalComplex _).obj K
  X₂ := ((tensorLeft S.X₂).mapHomologicalComplex _).obj K
  X₃ := ((tensorLeft S.X₃).mapHomologicalComplex _).obj K
  f := (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} A)).map S.f) _).app K
  g := (NatTrans.mapHomologicalComplex ((tensoringLeft (ModuleCat.{u} A)).map S.g) _).app K
  zero := by
    apply HomologicalComplex.hom_ext
    intro n
    exact (MonoidalCategory.comp_whiskerRight S.f S.g (K.X n)).symm.trans
      ((congrArg (· ▷ K.X n) S.zero).trans MonoidalPreadditive.zero_whiskerRight)

/-- Tensoring with a module on the right preserves finite colimits. -/
instance instPreservesFiniteColimitsTensorRight (X : ModuleCat.{u} A) :
    PreservesFiniteColimits (tensorRight X) :=
  preservesFiniteColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight X)

/-- Tensoring a short exact sequence of `A`-modules with a chain complex of flat `A`-modules
gives a short exact sequence of chain complexes. -/
lemma tensorShortComplex_shortExact {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact)
    (K : ChainComplex (ModuleCat.{u} A) ℕ) [∀ n, Module.Flat A (K.X n)] :
    (tensorShortComplex S K).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦ ?_
  exact hS.map_of_exact (tensorRight (K.X n))

/-- A projective object of the category of `A`-modules is a flat `A`-module.  AxiomMath has this
as `DCAG.CategoryHomology.flat_of_projective`, which the modules on Mathlib alone cannot
import. -/
instance instFlatOfProjective (X : ModuleCat.{u} A) [Projective X] : Module.Flat A X :=
  Module.Flat.of_projective

variable {S : ShortComplex (ModuleCat.{u} A)} (hS : S.ShortExact) {N : ModuleCat.{u} A}
  (P : ProjectiveResolution N)

/-- Tensoring a projective resolution with a flat module gives a complex with no homology in
positive degrees. -/
lemma isZero_homology_tensorLeft_succ (X : ModuleCat.{u} A) [Module.Flat A X] (n : ℕ) :
    IsZero ((((tensorLeft X).mapHomologicalComplex _).obj P.complex).homology (n + 1)) := by
  rw [← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ((P.complex_exactAt_succ n).map (tensorLeft X))

/-- If `S.X₁ ⊗ N ⟶ S.X₂ ⊗ N` is zero, so is the map `H₀(S.X₁ ⊗ P) ⟶ H₀(S.X₂ ⊗ P)` for a
projective resolution `P` of `N`. -/
lemma homologyMap_tensorShortComplex_f_zero_eq_zero (hN : S.f ▷ N = 0) :
    HomologicalComplex.homologyMap (tensorShortComplex S P.complex).f 0 = 0 := by
  have h := P.homologyMap_comp_homologyZeroToObj (tensorLeft S.X₁)
    ((tensoringLeft (ModuleCat.{u} A)).map S.f)
  exact (cancel_mono (P.homologyZeroToObj (tensorLeft S.X₂))).1
    (h.trans ((congrArg (_ ≫ ·) hN).trans (comp_zero.trans zero_comp.symm)))

/-- For a short exact sequence `S` of `A`-modules with `S.X₂` flat and a projective resolution `P`,
the connecting homomorphism `H₁(S.X₃ ⊗ P) ⟶ H₀(S.X₁ ⊗ P)` is a monomorphism. -/
theorem mono_δ_tensorShortComplex [Module.Flat A S.X₂] :
    Mono ((tensorShortComplex_shortExact hS P.complex).δ 1 0 rfl) :=
  ((tensorShortComplex_shortExact hS P.complex).homology_exact₃ 1 0 rfl).mono_g
    ((isZero_homology_tensorLeft_succ P S.X₂ 0).eq_of_src _ _)

/-- For a short exact sequence `S` of `A`-modules with `S.X₂` flat, and a projective resolution
`P` of `N` such that `S.X₁ ⊗ N ⟶ S.X₂ ⊗ N` is zero, the connecting homomorphism
`H₁(S.X₃ ⊗ P) ⟶ H₀(S.X₁ ⊗ P)` is an isomorphism. -/
theorem isIso_δ_tensorShortComplex [Module.Flat A S.X₂] (hN : S.f ▷ N = 0) :
    IsIso ((tensorShortComplex_shortExact hS P.complex).δ 1 0 rfl) := by
  have := mono_δ_tensorShortComplex hS P
  have : Epi ((tensorShortComplex_shortExact hS P.complex).δ 1 0 rfl) :=
    ((tensorShortComplex_shortExact hS P.complex).homology_exact₁ 1 0 rfl).epi_f
      (homologyMap_tensorShortComplex_f_zero_eq_zero P hN)
  exact isIso_of_mono_of_epi _

end ModuleCat
