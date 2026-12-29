/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# The derived category of modules over an algebra

Let `S` be a commutative algebra over a commutative ring `S₀`.  The category of `S`-modules is
`S₀`-linear (Mathlib's scoped instance `ModuleCat.Algebra.instLinear`), hence so is its derived
category.  This file shows that this `S₀`-linear structure is the restriction along
`algebraMap S₀ S` of the `S`-linear one.

## Main results

* `ModuleCat.Algebra.smul_hom_eq_algebraMap_smul`: for a morphism `f` of `S`-modules,
  `r • f = algebraMap S₀ S r • f`.
* `DerivedCategory.smul_eq_algebraMap_smul`: the same for a morphism of `D(S)`.
-/

public section

open CategoryTheory

universe u

open ModuleCat.Algebra in
/-- On morphisms of `S`-modules the action of `S₀` is that of `S` through `algebraMap S₀ S`. -/
lemma ModuleCat.Algebra.smul_hom_eq_algebraMap_smul {S₀ S : Type u} [CommRing S₀] [CommRing S]
    [Algebra S₀ S] {M N : ModuleCat.{u} S} (r : S₀) (f : M ⟶ N) :
    r • f = algebraMap S₀ S r • f := by
  ext m
  exact (algebraMap_smul S r (f.hom m)).symm

namespace DerivedCategory

open ModuleCat.Algebra

variable {S₀ S : Type u} [CommRing S₀] [CommRing S] [Algebra S₀ S]
  [HasDerivedCategory (ModuleCat.{u} S)]

private lemma smul_id_eq_algebraMap_smul_id (r : S₀) (X : DerivedCategory (ModuleCat.{u} S)) :
    r • 𝟙 X = algebraMap S₀ S r • 𝟙 X := by
  have h (K : CochainComplex (ModuleCat.{u} S) ℤ) :
      r • 𝟙 (Q.obj K) = algebraMap S₀ S r • 𝟙 (Q.obj K) := by
    rw [← Q.map_id, ← Functor.map_smul, ← Functor.map_smul]
    exact congrArg Q.map (HomologicalComplex.hom_ext _ _ fun i ↦
      ModuleCat.Algebra.smul_hom_eq_algebraMap_smul r _)
  have h₁ : r • 𝟙 X = (Q.objObjPreimageIso X).inv ≫ (r • 𝟙 _) ≫ (Q.objObjPreimageIso X).hom := by
    simp
  have h₂ : algebraMap S₀ S r • 𝟙 X =
      (Q.objObjPreimageIso X).inv ≫ (algebraMap S₀ S r • 𝟙 _) ≫ (Q.objObjPreimageIso X).hom := by
    simp
  rw [h₁, h₂, h]

/-- On the derived category of modules over an `S₀`-algebra `S`, the action of `S₀` on morphisms
is the action of `S` through `algebraMap S₀ S`. -/
lemma smul_eq_algebraMap_smul (r : S₀) {X Y : DerivedCategory (ModuleCat.{u} S)} (g : X ⟶ Y) :
    r • g = algebraMap S₀ S r • g := by
  have h₁ : r • g = (r • 𝟙 X) ≫ g := by simp
  have h₂ : algebraMap S₀ S r • g = (algebraMap S₀ S r • 𝟙 X) ≫ g := by simp
  rw [h₁, h₂, smul_id_eq_algebraMap_smul_id]

end DerivedCategory
