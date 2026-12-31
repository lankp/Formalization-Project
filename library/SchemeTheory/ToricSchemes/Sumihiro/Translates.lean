/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.Cartesian.Translation
public import SchemeTheory.Divisors.WeilDivisor.TorusProduct
public import SchemeTheory.ToricSchemes.Variety.Basic

/-!
# The translates of a Weil divisor under a split torus

A Weil divisor on a normal variety with an action of a split torus is linearly equivalent to its
translates by the rational points of the torus.

## Main definitions

* `DCAG.Toric.shear`: the automorphism `(x, g) ↦ (g x, g)`.

## Main results

* `DCAG.Toric.exists_apply_translate_eq_add_orderAt`.

## References

* [KKMS73] G. Kempf, F. Knudsen, D. Mumford and B. Saint-Donat, *Toroidal embeddings I*, Lecture
  Notes in Mathematics 339 (1973), Chapter I, section 2, Lemma 1.

## Tags

torus action, Weil divisor, linear equivalence, Sumihiro
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

attribute [local instance] CategoryTheory.ModObj.regular

section Shear

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] (G X : C) [GrpObj G] [ModObj G X]

/-- The automorphism `(x, g) ↦ (g x, g)` of the product of an object with the group object which
acts on it. -/
def shear : X ⊗ G ≅ X ⊗ G where
  hom := lift (snd X G • fst X G) (snd X G)
  inv := lift ((snd X G)⁻¹ • fst X G) (snd X G)
  hom_inv_id := by
    have h (e : (X ⊗ G) ⟶ G) (x : X ⊗ G ⟶ X) (f : X ⊗ G ⟶ X ⊗ G) (h1 : f ≫ snd X G = e)
        (h2 : f ≫ fst X G = x) : f ≫ ((snd X G)⁻¹ • fst X G) = e⁻¹ • x := by
      rw [ModObj.comp_smul, GrpObj.comp_inv, h1, h2]
    ext
    · rw [Category.assoc, lift_fst, h (snd X G) (snd X G • fst X G) _ (lift_snd _ _) (lift_fst _ _),
        inv_smul_smul, Category.id_comp]
    · simp
  inv_hom_id := by
    have h (e : (X ⊗ G) ⟶ G) (x : X ⊗ G ⟶ X) (f : X ⊗ G ⟶ X ⊗ G) (h1 : f ≫ snd X G = e)
        (h2 : f ≫ fst X G = x) : f ≫ (snd X G • fst X G) = e • x := by
      rw [ModObj.comp_smul, h1, h2]
    ext
    · rw [Category.assoc, lift_fst,
        h (snd X G) ((snd X G)⁻¹ • fst X G) _ (lift_snd _ _) (lift_fst _ _),
        smul_inv_smul, Category.id_comp]
    · simp

theorem shear_hom_fst : (shear G X).hom ≫ fst X G = snd X G • fst X G :=
  lift_fst _ _

/-- Translating in the group before shearing is translating in the object after shearing. -/
theorem whiskerLeft_translate_shear_fst (t : 𝟙_ C ⟶ G) :
    X ◁ ModObj.translate G t ≫ (shear G X).hom ≫ fst X G =
      (shear G X).hom ≫ fst X G ≫ ModObj.translate X t := by
  have h1 : (shear G X).hom ≫ fst X G = snd X G • fst X G := lift_fst _ _
  have h2 : snd X G ≫ ModObj.translate G t = (toUnit _ ≫ t) * snd X G :=
    ModObj.comp_translate _ _
  rw [← Category.assoc (shear G X).hom, h1, ModObj.comp_translate, ModObj.comp_smul,
    whiskerLeft_fst, whiskerLeft_snd, h2, SemigroupAction.mul_smul]

end Shear

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Z : Over (Spec (.of k))} [ModObj (splitTorus k M) Z]

/-- **Lemma 1, the translates of a divisor**: on a normal variety with an action of a split torus,
every Weil divisor is linearly equivalent to its translates by the rational points. -/
theorem exists_apply_translate_eq_add_orderAt [LocallyOfFiniteType Z.hom] [IsIntegral Z.left]
    [IsNormal Z.left] [IsLocallyNoetherian Z.left] (t : 𝟙_ (Over (Spec (.of k))) ⟶ splitTorus k M)
    {D : AlgebraicCycle Z.left ℤ} (hD : D.IsWeilDivisor) :
    ∃ g : Z.left.GenericFunctionsˣ, ∀ z,
      D ((ModObj.translate Z t).left z) = D z + Z.left.orderAt g z := by
  have := AddMonoidAlgebra.smooth k M
  have : IsNoetherianRing (AddMonoidAlgebra k M) := Algebra.FiniteType.isNoetherianRing k _
  have : Smooth (Limits.pullback.fst Z.hom (torusMap k M)) := inferInstance
  have : IsLocallyNoetherian (Limits.pullback Z.hom (torusMap k M)) :=
    LocallyOfFiniteType.isLocallyNoetherian (Limits.pullback.fst Z.hom (torusMap k M))
  have : IsNormal (Limits.pullback Z.hom (torusMap k M)) :=
    isNormal_of_smooth (Limits.pullback.fst Z.hom (torusMap k M))
  exact exists_apply_eq_add_orderAt Z.hom ((Over.forget _).mapIso (shear (splitTorus k M) Z))
    ((Over.forget _).mapIso (whiskerLeftIso Z (ModObj.translateIso (splitTorus k M) t)))
    ((Over.forget _).mapIso (ModObj.translateIso Z t))
    (congrArg (fun f : Z ⊗ splitTorus k M ⟶ Z ↦ f.left) (whiskerLeft_fst _ _))
    (congrArg (fun f : Z ⊗ splitTorus k M ⟶ Z ↦ f.left)
      (whiskerLeft_translate_shear_fst (splitTorus k M) Z t)) hD

end DCAG.Toric
