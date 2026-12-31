/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Finite modules over a Noetherian ring form a Serre class

## Main results

* `ModuleCat.instIsSerreClassIsFG`: over a Noetherian ring the finite modules contain zero and are
  closed under submodules, quotients and extensions.

## References

* [Stacks Project, Tag 02MO](https://stacks.math.columbia.edu/tag/02MO)
-/

@[expose] public section

open CategoryTheory

namespace ModuleCat

universe v u

/-- Over a Noetherian ring the finite modules form a Serre class of the category of modules. -/
instance instIsSerreClassIsFG (R : Type u) [Ring R] [IsNoetherianRing R] :
    (isFG.{v} R).IsSerreClass where
  exists_zero := ⟨of R PUnit, isZero_of_subsingleton _, Module.Finite.of_finite⟩
  prop_of_mono f _ hY := by
    have : Module.Finite R _ := hY
    exact Module.Finite.of_injective f.hom ((mono_iff_injective f).1 inferInstance)
  prop_of_epi f _ hX := by
    have : Module.Finite R _ := hX
    exact Module.Finite.of_surjective f.hom ((epi_iff_surjective f).1 inferInstance)
  prop_X₂_of_shortExact {S} hS h₁ h₃ := by
    have : Module.Finite R S.X₁ := h₁
    have : Module.Finite R S.X₃ := h₃
    exact Module.Finite.of_exact
      ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).1 hS.exact)
      hS.moduleCat_surjective_g

end ModuleCat
