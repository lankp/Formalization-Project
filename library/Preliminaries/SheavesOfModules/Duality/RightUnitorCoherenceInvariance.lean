/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightUnitorCoherenceInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Products.Basic

/-!
# Compatibility with the right unitors under isomorphism

## Main results

* `DCAG.AlgebraicGeometry.ProjectionFormula.rightUnitorCoherenceHom_of_iso`: compatibility of `α`
  with the right unitors at `Y` gives that at an isomorphic object `Z`.
* `DCAG.AlgebraicGeometry.ProjectionFormula.rightUnitorCoherenceHom_of_essSurj`: compatibility of
  `α` with the right unitors holds everywhere if it holds at the values of an essentially surjective
  functor.
* `DCAG.AlgebraicGeometry.ProjectionFormula.rightUnitorCoherence_of_iso`: the statement of
  `rightUnitorCoherenceHom_of_iso` for an isomorphism of unit objects.
* `DCAG.AlgebraicGeometry.ProjectionFormula.rightUnitorCoherence_of_essSurj`: the statement of
  `rightUnitorCoherenceHom_of_essSurj` for an isomorphism of unit objects.
-/

@[expose] public section

open CategoryTheory

open scoped CategoryTheory.Prod

namespace DCAG.AlgebraicGeometry.ProjectionFormula

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)
  {eC : C} {eD : D} (ρA : ∀ Z : C, A.obj (Z, eC) ≅ Z) (ρB : ∀ W : D, B.obj (W, eD) ≅ W)
  (ν : L.obj eC ≅ eD)

section OfHom

/-- Compatibility of `α` with the right unitors at `Y` gives that at an isomorphic object `Z`. -/
theorem rightUnitorCoherenceHom_of_iso (ν : L.obj eC ⟶ eD)
    (hρA : ∀ {Z Z' : C} (u : Z ⟶ Z'),
      A.map ((u ×ₘ 𝟙 eC) : ((Z, eC) : C × C) ⟶ (Z', eC)) ≫ (ρA Z').hom = (ρA Z).hom ≫ u)
    (hρB : ∀ {W W' : D} (u : W ⟶ W'),
      B.map ((u ×ₘ 𝟙 eD) : ((W, eD) : D × D) ⟶ (W', eD)) ≫ (ρB W').hom = (ρB W).hom ≫ u)
    {Z Z' : C} (i : Z ≅ Z')
    (h : α.app (Z', eC) ≫ B.map ((𝟙 (L.obj Z') ×ₘ ν) :
          ((L.obj Z', L.obj eC) : D × D) ⟶ (L.obj Z', eD)) ≫ (ρB (L.obj Z')).hom =
        L.map (ρA Z').hom) :
    α.app (Z, eC) ≫ B.map ((𝟙 (L.obj Z) ×ₘ ν) :
        ((L.obj Z, L.obj eC) : D × D) ⟶ (L.obj Z, eD)) ≫ (ρB (L.obj Z)).hom =
      L.map (ρA Z).hom := by
  have hL : IsIso (L.map i.hom) := (L.mapIso i).isIso_hom
  have hα := α.naturality ((i.hom ×ₘ 𝟙 eC) : ((Z, eC) : C × C) ⟶ (Z', eC))
  dsimp only [Functor.comp_map, Functor.prod_map] at hα
  rw [CategoryTheory.Functor.map_id] at hα
  have hmid : B.map ((L.map i.hom ×ₘ 𝟙 (L.obj eC)) :
        ((L.obj Z, L.obj eC) : D × D) ⟶ (L.obj Z', L.obj eC)) ≫
      B.map ((𝟙 (L.obj Z') ×ₘ ν) :
        ((L.obj Z', L.obj eC) : D × D) ⟶ (L.obj Z', eD)) =
      B.map ((𝟙 (L.obj Z) ×ₘ ν) :
          ((L.obj Z, L.obj eC) : D × D) ⟶ (L.obj Z, eD)) ≫
        B.map ((L.map i.hom ×ₘ 𝟙 eD) : ((L.obj Z, eD) : D × D) ⟶ (L.obj Z', eD)) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply Prod.ext <;> simp
  apply (cancel_mono (L.map i.hom)).1
  calc (α.app (Z, eC) ≫ B.map ((𝟙 (L.obj Z) ×ₘ ν) :
          ((L.obj Z, L.obj eC) : D × D) ⟶ (L.obj Z, eD)) ≫ (ρB (L.obj Z)).hom) ≫ L.map i.hom
      = α.app (Z, eC) ≫ B.map ((L.map i.hom ×ₘ 𝟙 (L.obj eC)) :
            ((L.obj Z, L.obj eC) : D × D) ⟶ (L.obj Z', L.obj eC)) ≫
          B.map ((𝟙 (L.obj Z') ×ₘ ν) :
            ((L.obj Z', L.obj eC) : D × D) ⟶ (L.obj Z', eD)) ≫ (ρB (L.obj Z')).hom := by
        rw [← Category.assoc (B.map _), hmid, Category.assoc, Category.assoc, Category.assoc,
          hρB (L.map i.hom)]
    _ = L.map (A.map ((i.hom ×ₘ 𝟙 eC) : ((Z, eC) : C × C) ⟶ (Z', eC))) ≫ L.map (ρA Z').hom := by
        rw [← Category.assoc, ← hα, Category.assoc, h]
    _ = L.map (ρA Z).hom ≫ L.map i.hom := by
        rw [← Functor.map_comp, hρA i.hom, Functor.map_comp]

/-- Compatibility of `α` with the right unitors holds everywhere if it holds at the values of an
essentially surjective functor. -/
theorem rightUnitorCoherenceHom_of_essSurj (ν : L.obj eC ⟶ eD) {E : Type u₃} [Category.{v₃} E]
    (G : E ⥤ C) [G.EssSurj]
    (hρA : ∀ {Z Z' : C} (u : Z ⟶ Z'),
      A.map ((u ×ₘ 𝟙 eC) : ((Z, eC) : C × C) ⟶ (Z', eC)) ≫ (ρA Z').hom = (ρA Z).hom ≫ u)
    (hρB : ∀ {W W' : D} (u : W ⟶ W'),
      B.map ((u ×ₘ 𝟙 eD) : ((W, eD) : D × D) ⟶ (W', eD)) ≫ (ρB W').hom = (ρB W).hom ≫ u)
    (h : ∀ e : E, α.app (G.obj e, eC) ≫ B.map ((𝟙 (L.obj (G.obj e)) ×ₘ ν) :
          ((L.obj (G.obj e), L.obj eC) : D × D) ⟶ (L.obj (G.obj e), eD)) ≫
            (ρB (L.obj (G.obj e))).hom = L.map (ρA (G.obj e)).hom) (Z : C) :
    α.app (Z, eC) ≫ B.map ((𝟙 (L.obj Z) ×ₘ ν) :
        ((L.obj Z, L.obj eC) : D × D) ⟶ (L.obj Z, eD)) ≫ (ρB (L.obj Z)).hom =
      L.map (ρA Z).hom :=
  rightUnitorCoherenceHom_of_iso A B α ρA ρB ν hρA hρB (G.objObjPreimageIso Z).symm
    (h (G.objPreimage Z))

end OfHom

/-- The statement of `rightUnitorCoherenceHom_of_iso` for an isomorphism of unit objects. -/
theorem rightUnitorCoherence_of_iso
    (hρA : ∀ {Z Z' : C} (u : Z ⟶ Z'),
      A.map ((u ×ₘ 𝟙 eC) : ((Z, eC) : C × C) ⟶ (Z', eC)) ≫ (ρA Z').hom = (ρA Z).hom ≫ u)
    (hρB : ∀ {W W' : D} (u : W ⟶ W'),
      B.map ((u ×ₘ 𝟙 eD) : ((W, eD) : D × D) ⟶ (W', eD)) ≫ (ρB W').hom = (ρB W).hom ≫ u)
    {Z Z' : C} (i : Z ≅ Z')
    (h : α.app (Z', eC) ≫ B.map ((𝟙 (L.obj Z') ×ₘ ν.hom) :
          ((L.obj Z', L.obj eC) : D × D) ⟶ (L.obj Z', eD)) ≫ (ρB (L.obj Z')).hom =
        L.map (ρA Z').hom) :
    α.app (Z, eC) ≫ B.map ((𝟙 (L.obj Z) ×ₘ ν.hom) :
        ((L.obj Z, L.obj eC) : D × D) ⟶ (L.obj Z, eD)) ≫ (ρB (L.obj Z)).hom =
      L.map (ρA Z).hom :=
  rightUnitorCoherenceHom_of_iso A B α ρA ρB ν.hom hρA hρB i h

/-- The statement of `rightUnitorCoherenceHom_of_essSurj` for an isomorphism of unit objects. -/
theorem rightUnitorCoherence_of_essSurj {E : Type u₃} [Category.{v₃} E] (G : E ⥤ C) [G.EssSurj]
    (hρA : ∀ {Z Z' : C} (u : Z ⟶ Z'),
      A.map ((u ×ₘ 𝟙 eC) : ((Z, eC) : C × C) ⟶ (Z', eC)) ≫ (ρA Z').hom = (ρA Z).hom ≫ u)
    (hρB : ∀ {W W' : D} (u : W ⟶ W'),
      B.map ((u ×ₘ 𝟙 eD) : ((W, eD) : D × D) ⟶ (W', eD)) ≫ (ρB W').hom = (ρB W).hom ≫ u)
    (h : ∀ e : E, α.app (G.obj e, eC) ≫ B.map ((𝟙 (L.obj (G.obj e)) ×ₘ ν.hom) :
          ((L.obj (G.obj e), L.obj eC) : D × D) ⟶ (L.obj (G.obj e), eD)) ≫
            (ρB (L.obj (G.obj e))).hom = L.map (ρA (G.obj e)).hom) (Z : C) :
    α.app (Z, eC) ≫ B.map ((𝟙 (L.obj Z) ×ₘ ν.hom) :
        ((L.obj Z, L.obj eC) : D × D) ⟶ (L.obj Z, eD)) ≫ (ρB (L.obj Z)).hom =
      L.map (ρA Z).hom :=
  rightUnitorCoherenceHom_of_essSurj A B α ρA ρB ν.hom G hρA hρB h Z

end DCAG.AlgebraicGeometry.ProjectionFormula

end
