/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Injective
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.CategoryTheory.Preadditive.Schur
public import Mathlib.RingTheory.SimpleModule.InjectiveProjective
public import Preliminaries.DerivedCategories.DerivedCategory.InjectiveRepresents
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents

/-!
# Non-zero morphisms from a field in its derived category

In the derived category of a field `k`, a non-zero morphism `k ⟶ E` is a split monomorphism, because
`Hom(k, E) = H⁰(E)` and `Hom(E, k) = Hom(H⁰(E), k)`.

## Main results

* `DerivedCategory.exists_comp_eq_id_of_ne_zero`: a non-zero morphism `k ⟶ E` has a retraction.

## References

* [Nee92] A. Neeman, *The chromatic tower for D(R)*, Lemma 1.2.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe w u

namespace DerivedCategory

variable {k : Type u} [Field k] [HasDerivedCategory.{w} (ModuleCat.{u} k)]

/-- **Non-zero morphisms from a field split**: in the derived category of a field `k`, a non-zero
morphism `k ⟶ E` has a retraction. -/
theorem exists_comp_eq_id_of_ne_zero {E : DerivedCategory (ModuleCat.{u} k)}
    (v : (singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k) ⟶ E) (hv : v ≠ 0) :
    ∃ r : E ⟶ (singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k), v ≫ r = 𝟙 _ := by
  let K := (singleFunctor (ModuleCat.{u} k) 0).obj (ModuleCat.of k k)
  have hproj : Projective (ModuleCat.of k k) := ModuleCat.projective_of_free
    (Module.Basis.ofVectorSpace k k)
  have := Module.injective_of_isSemisimpleRing k k
  have hinj : Injective (ModuleCat.of k k) := Module.injective_object_of_injective_module k k
  have hsimple : Simple (ModuleCat.of k k) := inferInstance
  have h₀ : (homologyFunctor (ModuleCat.{u} k) 0).map v ≠ 0 := fun h ↦ hv <|
    (bijective_homologyFromSingle_of_projective (ModuleCat.of k k) E 0).1 (by
      rw [homologyFromSingle_apply, h, comp_zero, map_zero])
  have hs : Simple ((homologyFunctor (ModuleCat.{u} k) 0).obj K) :=
    Simple.of_iso (Y := ModuleCat.of k k)
      ((singleFunctorCompHomologyFunctorIso (ModuleCat.{u} k) 0).app (ModuleCat.of k k))
  have hm : Mono ((homologyFunctor (ModuleCat.{u} k) (-0)).map v) := by
    rw [neg_zero]
    exact mono_of_nonzero_from_simple h₀
  let β := (shiftFunctorZero (DerivedCategory (ModuleCat.{u} k)) ℤ).inv.app K
  let r₀ := Injective.factorThru
    (homologyToSingleShiftAddEquiv K (ModuleCat.of k k) 0 β)
    ((homologyFunctor (ModuleCat.{u} k) (-0)).map v)
  obtain ⟨α, hα⟩ := (homologyToSingleShiftAddEquiv E (ModuleCat.of k k) 0).surjective r₀
  have h₁ : v ≫ α = β := by
    apply (homologyToSingleShiftAddEquiv K (ModuleCat.of k k) 0).injective
    rw [homologyToSingleShiftAddEquiv_comp, hα]
    exact Injective.comp_factorThru _ _
  refine ⟨α ≫ (shiftFunctorZero (DerivedCategory (ModuleCat.{u} k)) ℤ).hom.app K, ?_⟩
  rw [← Category.assoc, h₁]
  exact (shiftFunctorZero (DerivedCategory (ModuleCat.{u} k)) ℤ).inv_hom_id_app K

end DerivedCategory
