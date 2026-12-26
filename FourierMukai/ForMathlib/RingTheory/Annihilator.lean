/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.RingTheory.Ideal.Maps

/-!
# Annihilators of localized modules and of modules of linear maps

## Main results

* `Ideal.map_algebraMap_le_annihilator_localizedModule`: an ideal annihilating a module $N$
  generates an ideal of $S^{-1}R$ annihilating $S^{-1}N$.
* `Module.annihilator_le_annihilator_linearMap`: the annihilator of $N$ annihilates
  $\operatorname{Hom}_R(M, N)$.

## Tags

annihilator, localization, linear map
-/

public section

variable {R : Type*} [CommRing R]

/-- If an ideal $I$ of $R$ annihilates an $R$-module $N$, then $I \cdot S^{-1}R$ annihilates
$S^{-1}N$. -/
theorem Ideal.map_algebraMap_le_annihilator_localizedModule (S : Submonoid R) (N : Type*)
    [AddCommGroup N] [Module R N] (I : Ideal R) (hI : I ≤ Module.annihilator R N) :
    I.map (algebraMap R (Localization S)) ≤
      Module.annihilator (Localization S) (LocalizedModule S N) := by
  refine Ideal.map_le_iff_le_comap.mpr fun a ha ↦ Module.mem_annihilator.mpr fun z ↦ ?_
  induction z using LocalizedModule.induction_on with
  | h n s =>
    rw [algebraMap_smul, LocalizedModule.smul'_mk, Module.mem_annihilator.mp (hI ha) n,
      LocalizedModule.zero_mk]

/-- The annihilator of an $R$-module $N$ annihilates the module of linear maps from any
$R$-module $M$ to $N$. -/
theorem Module.annihilator_le_annihilator_linearMap (M N : Type*) [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N] :
    Module.annihilator R N ≤ Module.annihilator R (M →ₗ[R] N) := fun _ hr ↦
  Module.mem_annihilator.mpr fun f ↦ LinearMap.ext fun m ↦ Module.mem_annihilator.mp hr (f m)
