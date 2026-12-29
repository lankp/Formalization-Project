/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Free
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Additivity of the rank at a prime

The rank of a module at a prime is additive on short exact sequences whose ends are free at that
prime.

## Main results

* `Module.finrank_eq_add_of_exact`: the rank of the middle term of a short exact sequence of
  modules with finite free ends is the sum of the ranks of the ends.
* `Module.rankAtStalk_eq_add_of_exact`: the same after localization at a prime.

## Tags

rank, localization, short exact sequence
-/

public section

open CategoryTheory

universe u

namespace Module

/-- The rank of the middle term of a short exact sequence of modules with free finite ends. -/
theorem finrank_eq_add_of_exact {S : Type u} [CommRing S] [Nontrivial S] {A B C : Type u}
    [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B] [AddCommGroup C] [Module S C]
    [Module.Free S A] [Module.Finite S A] [Module.Free S C] [Module.Finite S C]
    (f : A →ₗ[S] B) (g : B →ₗ[S] C) (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    Module.finrank S B = Module.finrank S A + Module.finrank S C := by
  let T : ShortComplex (ModuleCat.{u} S) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g) (by
      ext x
      exact hfg.apply_apply_eq_zero x)
  have hT : T.ShortExact := by
    have : Mono T.f := (ModuleCat.mono_iff_injective _).mpr hf
    have : Epi T.g := (ModuleCat.epi_iff_surjective _).mpr hg
    exact ShortComplex.ShortExact.mk' ((ShortComplex.moduleCat_exact_iff_range_eq_ker T).mpr
        (LinearMap.exact_iff.mp hfg).symm)
      inferInstance inferInstance
  exact ModuleCat.free_shortExact_finrank_add (S := T) hT rfl rfl

variable {R : Type u} [CommRing R]

/-- Localization at a prime is additive on the ranks of a short exact sequence whose ends are
free at that prime. -/
theorem rankAtStalk_eq_add_of_exact {A B C : Type u} [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] [Module.Finite R A]
    [Module.Finite R C] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (hf : Function.Injective f)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (p : PrimeSpectrum R)
    [Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl A)]
    [Module.Free (Localization.AtPrime p.asIdeal) (LocalizedModule p.asIdeal.primeCompl C)] :
    rankAtStalk B p = rankAtStalk A p + rankAtStalk C p := by
  let S := p.asIdeal.primeCompl
  exact finrank_eq_add_of_exact
    (LinearMap.extendScalarsOfIsLocalization S (Localization.AtPrime p.asIdeal)
      (LocalizedModule.map S f))
    (LinearMap.extendScalarsOfIsLocalization S (Localization.AtPrime p.asIdeal)
      (LocalizedModule.map S g))
    (LocalizedModule.map_injective S f hf) (LocalizedModule.map_exact S f g hfg)
    (LocalizedModule.map_surjective S g hg)

end Module
