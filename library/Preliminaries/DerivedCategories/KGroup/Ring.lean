/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/KGroup/Ring.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Preliminaries.DerivedCategories.KGroup.Basic

/-!
# Restricting an exact bifunctor to a triangulated subcategory

## Main definitions

* `CategoryTheory.Pretriangulated.K0.liftBifunctor`: the restriction of a bifunctor `C ⥤ C ⥤ C` to a
  full subcategory closed under it.

## Main results

* `CategoryTheory.Pretriangulated.K0.liftBifunctor_isTriangulatedLeft`: the restriction to a
  triangulated subcategory is exact in the first variable if the bifunctor is.
* `CategoryTheory.Pretriangulated.K0.cls_eq_add_of_distinguished_of_prop`: `[Y₂] = [Y₁] + [Y₃]` in
  `K₀` of a triangulated subcategory for a distinguished triangle of the ambient category.

## References

* [Stacks Project, Tag 0FCT](https://stacks.math.columbia.edu/tag/0FCT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory.Pretriangulated.K0

universe v u

variable {C : Type u} [Category.{v} C]

/-- The restriction of a bifunctor `C ⥤ C ⥤ C` to a full subcategory closed under it. -/
noncomputable def liftBifunctor (P : ObjectProperty C) (F : C ⥤ C ⥤ C)
    (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z)) :
    P.FullSubcategory ⥤ P.FullSubcategory ⥤ P.FullSubcategory where
  obj Y := P.lift (P.ι ⋙ F.obj Y.obj) fun Z ↦ hF Y.obj Z.obj Y.property Z.property
  map f :=
    { app := fun Z ↦ P.homMk ((F.map f.hom).app Z.obj)
      naturality := fun Z W g ↦ P.ι.map_injective (by simp) }
  map_id Y := by ext Z; simp
  map_comp f g := by ext Z; simp

/-- Restricting a bifunctor commutes with the inclusion of the subcategory, for a fixed second
argument. -/
noncomputable def liftBifunctorFlipObjCompιIso (P : ObjectProperty C) (F : C ⥤ C ⥤ C)
    (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z)) (Z : P.FullSubcategory) :
    (liftBifunctor P F hF).flip.obj Z ⋙ P.ι ≅ P.ι ⋙ F.flip.obj Z.obj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) fun f ↦ by simp [liftBifunctor]

variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `G` be an endofunctor of a triangulated subcategory with `G ⋙ ι ≅ ι ⋙ F'` for an exact
functor `F'`. Then `G` is exact for the induced commutation with the shift. -/
private theorem isTriangulated_ofComp_ι (P : ObjectProperty C) [P.IsTriangulated]
    (G : P.FullSubcategory ⥤ P.FullSubcategory) (F' : C ⥤ C) [F'.CommShift ℤ]
    [F'.IsTriangulated] (e : G ⋙ P.ι ≅ P.ι ⋙ F') :
    letI := Functor.CommShift.ofComp e ℤ
    G.IsTriangulated := by
  let := Functor.CommShift.ofComp e ℤ
  have : NatTrans.CommShift e.hom ℤ := Functor.CommShift.ofComp_compatibility e ℤ
  exact (Functor.isTriangulated_iff_comp_right e).2 inferInstance

variable (P : ObjectProperty C) [P.IsTriangulated] (F : C ⥤ C ⥤ C)
  (hF : ∀ Y Z : C, P Y → P Z → P ((F.obj Y).obj Z))

/-- For a fixed second argument, the restricted bifunctor commutes with the shift. -/
@[instance_reducible]
noncomputable def liftBifunctorCommShiftLeft (csL : ∀ Z : C, (F.flip.obj Z).CommShift ℤ)
    (Z : P.FullSubcategory) : ((liftBifunctor P F hF).flip.obj Z).CommShift ℤ :=
  letI := csL Z.obj
  Functor.CommShift.ofComp (liftBifunctorFlipObjCompιIso P F hF Z) ℤ

/-- For a fixed second argument, the restricted bifunctor is exact. -/
theorem liftBifunctor_isTriangulatedLeft (csL : ∀ Z : C, (F.flip.obj Z).CommShift ℤ)
    (hL : ∀ Z : C, letI := csL Z; (F.flip.obj Z).IsTriangulated) (Z : P.FullSubcategory) :
    letI := liftBifunctorCommShiftLeft P F hF csL Z
    ((liftBifunctor P F hF).flip.obj Z).IsTriangulated := by
  let := csL Z.obj
  let := hL Z.obj
  exact isTriangulated_ofComp_ι P _ _ (liftBifunctorFlipObjCompιIso P F hF Z)

/-- Let `P` be a triangulated subcategory of `C`. Then `[Y₂] = [Y₁] + [Y₃]` in `K₀(P)` for a
distinguished triangle `Y₁ ⟶ Y₂ ⟶ Y₃ ⟶ Y₁⟦1⟧` of `C` with objects in `P`. -/
theorem cls_eq_add_of_distinguished_of_prop (P : ObjectProperty C) [P.IsTriangulated]
    {Y₁ Y₂ Y₃ : C} (h₁ : P Y₁) (h₂ : P Y₂) (h₃ : P Y₃) (f : Y₁ ⟶ Y₂) (g : Y₂ ⟶ Y₃)
    (δ : Y₃ ⟶ Y₁⟦(1 : ℤ)⟧) (hT : Triangle.mk f g δ ∈ distTriang C) :
    cls (⟨Y₂, h₂⟩ : P.FullSubcategory) =
      cls (⟨Y₁, h₁⟩ : P.FullSubcategory) + cls (⟨Y₃, h₃⟩ : P.FullSubcategory) := by
  let Z₁ : P.FullSubcategory := ⟨Y₁, h₁⟩
  let Z₂ : P.FullSubcategory := ⟨Y₂, h₂⟩
  let Z₃ : P.FullSubcategory := ⟨Y₃, h₃⟩
  let e := (P.ι.commShiftIso (1 : ℤ)).app Z₁
  let T : Triangle P.FullSubcategory := Triangle.mk
    (P.fullyFaithfulι.preimage (X := Z₁) (Y := Z₂) f)
    (P.fullyFaithfulι.preimage (X := Z₂) (Y := Z₃) g)
    (P.fullyFaithfulι.preimage (X := Z₃) (Y := Z₁⟦(1 : ℤ)⟧) (δ ≫ e.inv))
  have hT' : T ∈ distTriang P.FullSubcategory := by
    change P.ι.mapTriangle.obj T ∈ distTriang C
    simpa [T, e, Z₁, Z₂, Z₃] using hT
  exact cls_eq_add_of_distinguished hT'

end CategoryTheory.Pretriangulated.K0

end
