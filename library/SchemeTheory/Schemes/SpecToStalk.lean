/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Stalk

/-!
# The homomorphism from a ring to the local rings of a scheme over it

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.specToStalk`: for $h \colon Y \to \operatorname{Spec} A$ and a point
  `y`, the homomorphism $A \to \mathcal{O}_{Y,y}$.

## Main results

* `AlgebraicGeometry.Scheme.Hom.specToStalk_comp`,
  `AlgebraicGeometry.Scheme.Hom.specToStalk_comp_specMap`: compatibility with composition.
* `AlgebraicGeometry.Scheme.Hom.specMap_specToStalk`: it induces
  $\operatorname{Spec} \mathcal{O}_{Y,y} \to Y \to \operatorname{Spec} A$.
* `AlgebraicGeometry.Scheme.Hom.isUnit_specToStalk_iff`: the prime ideal of the image of `y`.
* `AlgebraicGeometry.Scheme.Hom.exists_specToStalk_mul_eq`: fractions of elements of `A`.

## Tags

stalk, spectrum, local ring
-/

@[expose] public section

open CategoryTheory TopologicalSpace IsLocalRing

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {A B : CommRingCat.{u}} {Y Y' : Scheme.{u}}

/-- For $h \colon Y \to \operatorname{Spec} A$, the homomorphism from `A` to the local ring at
`y`. -/
noncomputable def specToStalk (h : Y ⟶ Spec A) (y : Y) : A ⟶ Y.presheaf.stalk y :=
  (Scheme.ΓSpecIso A).inv ≫ h.appTop ≫ Y.presheaf.germ ⊤ y trivial

theorem specToStalk_comp (g : Y' ⟶ Y) (h : Y ⟶ Spec A) (y : Y') :
    (g ≫ h).specToStalk y = h.specToStalk (g y) ≫ g.stalkMap y := by
  simp only [specToStalk, comp_appTop, Category.assoc]
  exact congrArg (fun φ ↦ (Scheme.ΓSpecIso A).inv ≫ h.appTop ≫ φ)
    (g.germ_stalkMap ⊤ y trivial).symm

theorem specToStalk_comp_specMap (h : Y ⟶ Spec B) (φ : A ⟶ B) (y : Y) :
    (h ≫ Spec.map φ).specToStalk y = φ ≫ h.specToStalk y := by
  simp only [specToStalk, comp_appTop, Category.assoc, Scheme.ΓSpecIso_inv_naturality_assoc]

theorem specMap_specToStalk (h : Y ⟶ Spec A) (y : Y) :
    Spec.map (h.specToStalk y) = Y.fromSpecStalk y ≫ h := by
  rw [specToStalk, Spec.map_comp, Spec.map_comp, ← Y.fromSpecStalk_toSpecΓ]
  simp only [Category.assoc]
  rw [← Scheme.toSpecΓ_naturality_assoc, toSpecΓ_SpecMap_ΓSpecIso_inv, Category.comp_id]

/-- The image of `a` in the local ring at `y` is a unit if and only if `a` is not in the prime ideal
of the image of `y`. -/
theorem isUnit_specToStalk_iff (h : Y ⟶ Spec A) (y : Y) (a : A) :
    IsUnit (h.specToStalk y a) ↔ a ∉ (h y).asIdeal := by
  have h1 : h y = Spec.map (h.specToStalk y) (closedPoint (Y.presheaf.stalk y)) := by
    rw [specMap_specToStalk]
    exact congrArg h Y.fromSpecStalk_closedPoint.symm
  rw [h1]
  exact (notMem_maximalIdeal (x := h.specToStalk y a)).symm

theorem specToStalk_id {R : Type u} [CommRing R] (w : Spec (CommRingCat.of R)) :
    specToStalk (𝟙 (Spec (CommRingCat.of R))) w = StructureSheaf.toStalk R w :=
  Spec.map_injective ((specMap_specToStalk _ w).trans
    ((Category.comp_id _).trans (Spec.fromSpecStalk_eq' _ w)))

/-- The homomorphism on the sections over an open neighbourhood of `y`. -/
theorem appLE_germ (h : Y ⟶ Spec A) {U : Y.Opens} {y : Y} (hy : y ∈ U) :
    h.appLE ⊤ U le_top ≫ Y.presheaf.germ U y hy = (Scheme.ΓSpecIso A).hom ≫ h.specToStalk y := by
  rw [specToStalk, Iso.hom_inv_id_assoc, ← h.appLE_map (V := ⊤) le_top (homOfLE le_top).op,
    Category.assoc, TopCat.Presheaf.germ_res]
  exact congrArg (· ≫ Y.presheaf.germ ⊤ y trivial) h.app_eq_appLE.symm

theorem specToStalk_stalkSpecializes (h : Y ⟶ Spec A) {x y : Y} (hs : x ⤳ y) :
    h.specToStalk y ≫ Y.presheaf.stalkSpecializes hs = h.specToStalk x := by
  rw [specToStalk, Category.assoc, Category.assoc]
  exact congrArg (fun q ↦ (Scheme.ΓSpecIso A).inv ≫ h.appTop ≫ q)
    (Y.presheaf.germ_stalkSpecializes (U := ⊤) (show y ∈ (⊤ : Y.Opens) from trivial) hs)

/-- The elements of the local ring of $\operatorname{Spec} R$ at `w` are fractions. -/
private theorem exists_toStalk_mul_eq {R : Type u} [CommRing R] (w : PrimeSpectrum R)
    (z : (structurePresheafInCommRingCat R).stalk w) : ∃ a s : R, s ∉ w.asIdeal ∧
      z * StructureSheaf.toStalk R w s = StructureSheaf.toStalk R w a := by
  obtain ⟨⟨a, s⟩, hs⟩ := IsLocalization.surj w.asIdeal.primeCompl z
  exact ⟨a, s, s.2, hs⟩

/-- Where $Y \to \operatorname{Spec} R$ is an isomorphism on local rings, the elements of the local
ring are fractions of elements of `R`. -/
theorem exists_specToStalk_mul_eq {R : Type u} [CommRing R] (h : Y ⟶ Spec (CommRingCat.of R))
    (y : Y) [IsIso (h.stalkMap y)] (z : Y.presheaf.stalk y) :
    ∃ a s : R, IsUnit (h.specToStalk y s) ∧ h.specToStalk y s * z = h.specToStalk y a := by
  have h₁ : h.specToStalk y = StructureSheaf.toStalk R (h y) ≫ h.stalkMap y :=
    ((congrArg (fun q ↦ specToStalk q y) (Category.comp_id h).symm).trans
      (specToStalk_comp h (𝟙 _) y)).trans (congrArg (· ≫ h.stalkMap y) (specToStalk_id (h y)))
  obtain ⟨z, rfl⟩ := (ConcreteCategory.bijective_of_isIso (h.stalkMap y)).surjective z
  obtain ⟨a, s, hs, h₂⟩ := exists_toStalk_mul_eq (h y) z
  refine ⟨a, s, (h.isUnit_specToStalk_iff y s).2 hs, ?_⟩
  rw [h₁, mul_comm]
  exact ((h.stalkMap y).hom.map_mul _ _).symm.trans (congrArg (h.stalkMap y) h₂)

/-- At a point over the closed point the homomorphism is local. -/
theorem isLocalHom_specToStalk [IsLocalRing A] (h : Y ⟶ Spec A) {y : Y}
    (hy : h y = closedPoint A) : IsLocalHom (h.specToStalk y).hom where
  map_nonunit a ha := by
    by_contra h'
    exact (h.isUnit_specToStalk_iff y a).1 ha (hy ▸ (mem_maximalIdeal a).2 h')

end AlgebraicGeometry.Scheme.Hom
