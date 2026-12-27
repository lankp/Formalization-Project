/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import StacksFrontier.CategoryTheory.Adjunction.BaseChangeSquare

/-!
# Base change of groups of morphisms along a square of adjunctions

Let `T` be an algebra over a commutative ring `R`, let `P : 𝒞 ⥤ 𝒞'` be a functor from an `R`-linear
to a `T`-linear category, and let `Lf ⊣ Rf` and `Lf' ⊣ Rf'` be adjunctions with values in `𝒞` and
`𝒞'` whose left adjoints commute with `P` and with a functor `Lg : A ⥤ A'`.  Suppose that
`T ⊗_R Hom(V, Rf D) ≅ Hom(Lg V, Lg (Rf D))` through `Lg`, and that the base change map
`Lg (Rf D) ⟶ Rf' (P D)` is an isomorphism.  Then `T ⊗_R Hom(Lf V, D) ≅ Hom(P (Lf V), P D)` through
`P`.

## Main results

* `Stacks.CategoryTheory.BaseChange.exists_linearEquiv_tensor_hom`: that isomorphism.

## References

* [Lan26m] P. Lank, Lemma 2.15.

## Tags

adjunction, base change, linear category
-/

public section

open CategoryTheory TensorProduct

namespace Stacks.CategoryTheory.BaseChange

variable {A A' 𝒞 𝒞' : Type*} [Category* A] [Category* A'] [Category* 𝒞] [Category* 𝒞']
  [Preadditive A] [Preadditive A'] [Preadditive 𝒞] [Preadditive 𝒞']

/-- For an adjunction `Lf ⊣ Rf` and an isomorphism `u : Lf V ≅ X` that is compatible with the scalar
multiplications, `Hom(V, Rf D) ≅ Hom(X, D)` is linear. -/
private theorem exists_linearEquiv_hom {R : Type*} [Semiring R] [Linear R A] [Linear R 𝒞]
    {Lf : A ⥤ 𝒞} {Rf : 𝒞 ⥤ A} [Lf.Additive] (adj : Lf ⊣ Rf) {V : A} {X : 𝒞} (u : Lf.obj V ≅ X)
    (hu : ∀ r : R, Lf.map (r • 𝟙 V) ≫ u.hom = u.hom ≫ (r • 𝟙 X)) (D : 𝒞) :
    ∃ e : (V ⟶ Rf.obj D) ≃ₗ[R] (X ⟶ D), ∀ x, e x = u.inv ≫ (adj.homEquiv _ _).symm x := by
  let e : (V ⟶ Rf.obj D) ≃ (X ⟶ D) := (adj.homEquiv V D).symm.trans u.homFromEquiv
  have h (x) : e x = u.inv ≫ Lf.map x ≫ adj.counit.app D :=
    congrArg (u.inv ≫ ·) (adj.homEquiv_counit _ _ _)
  refine ⟨{ e with map_add' := fun x y ↦ ?_, map_smul' := fun r x ↦ ?_ }, fun x ↦ rfl⟩
  · change e (x + y) = e x + e y
    rw [h, h, h, Functor.map_add, Preadditive.add_comp, Preadditive.comp_add]
  · change e (r • x) = r • e x
    have h₁ : u.inv ≫ Lf.map (r • 𝟙 V) = (r • 𝟙 X) ≫ u.inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, ← hu, Category.assoc, u.hom_inv_id, Category.comp_id]
    have h₂ : r • x = (r • 𝟙 V) ≫ x := by rw [Linear.smul_comp, Category.id_comp]
    rw [h, h, h₂, Functor.map_comp, Category.assoc, reassoc_of% h₁, Linear.smul_comp,
      Category.id_comp]

variable {R T : Type*} [CommRing R] [CommRing T] [Algebra R T] [Linear R A] [Linear T A']
  [Linear R 𝒞] [Linear T 𝒞'] {Lf : A ⥤ 𝒞} {Rf : 𝒞 ⥤ A} {Lf' : A' ⥤ 𝒞'} {Rf' : 𝒞' ⥤ A'}
  [Lf.Additive] [Lf'.Additive] {Lg : A ⥤ A'} {P : 𝒞 ⥤ 𝒞'}

/-- Let `Lf ⊣ Rf` and `Lf' ⊣ Rf'` be adjunctions with `Lg ⋙ Lf' ≅ Lf ⋙ P`.  Suppose that
`t ⊗ x ↦ t • Lg x` is an isomorphism `T ⊗_R Hom(V, Rf D) ≅ Hom(Lg V, Lg (Rf D))`, and that the base
change map `Lg (Rf D) ⟶ Rf' (P D)` is an isomorphism.  Then for `X ≅ Lf V` the map `t ⊗ φ ↦ t • P φ`
is an isomorphism `T ⊗_R Hom(X, D) ≅ Hom(P X, P D)`.  The isomorphisms of `X` and `P X` with the
values of the left adjoints have to be compatible with the scalar multiplications. -/
theorem exists_linearEquiv_tensor_hom (adj : Lf ⊣ Rf) (adj' : Lf' ⊣ Rf') (σ : Lg ⋙ Lf' ≅ Lf ⋙ P)
    {V : A} {D : 𝒞}
    (he : ∃ e : T ⊗[R] (V ⟶ Rf.obj D) ≃ₗ[T] (Lg.obj V ⟶ Lg.obj (Rf.obj D)),
      ∀ t x, e (t ⊗ₜ x) = t • Lg.map x)
    (hβ : IsIso (map adj adj' σ (Iso.refl _) D)) {X : 𝒞} (u : Lf.obj V ≅ X)
    (hu : ∀ r : R, Lf.map (r • 𝟙 V) ≫ u.hom = u.hom ≫ (r • 𝟙 X))
    (hu' : ∀ t : T, Lf'.map (t • 𝟙 (Lg.obj V)) ≫ (σ.app V ≪≫ P.mapIso u).hom =
      (σ.app V ≪≫ P.mapIso u).hom ≫ (t • 𝟙 (P.obj X))) :
    ∃ e : T ⊗[R] (X ⟶ D) ≃ₗ[T] (P.obj X ⟶ P.obj D), ∀ t φ, e (t ⊗ₜ φ) = t • P.map φ := by
  obtain ⟨e, he⟩ := he
  obtain ⟨a, ha⟩ := exists_linearEquiv_hom adj u hu D
  obtain ⟨b, hb⟩ := exists_linearEquiv_hom adj' (σ.app V ≪≫ P.mapIso u) hu' (P.obj D)
  let β := asIso (map adj adj' σ (Iso.refl _) D)
  let c : (Lg.obj V ⟶ Lg.obj (Rf.obj D)) ≃ₗ[T] (Lg.obj V ⟶ Rf'.obj (P.obj D)) :=
    { β.homToEquiv with
      map_add' := fun x y ↦ Preadditive.add_comp _ _ _ x y β.hom
      map_smul' := fun t x ↦ Linear.smul_comp _ _ _ t x β.hom }
  refine ⟨(a.symm.baseChange R T _ _).trans (e.trans (c.trans b)), fun t φ ↦ ?_⟩
  obtain ⟨x, rfl⟩ := a.surjective φ
  have h : (adj'.homEquiv _ _).symm (Lg.map x ≫ map adj adj' σ (Iso.refl _) D) =
      (σ.app V).hom ≫ P.map ((adj.homEquiv _ _).symm x) := by
    rw [Adjunction.homEquiv_naturality_left_symm, homEquiv_symm_map, adj.homEquiv_counit,
      P.map_comp, Iso.refl_inv, NatTrans.id_app]
    exact (congrArg (_ ≫ _ ≫ ·) (Category.id_comp _)).trans (σ.hom.naturality_assoc x _)
  change b (c (e (t ⊗ₜ a.symm (a x)))) = _
  rw [a.symm_apply_apply, he, map_smul, map_smul, hb, ha]
  refine congrArg (t • ·) ((congrArg (_ ≫ ·) h).trans ?_)
  simp

end Stacks.CategoryTheory.BaseChange
