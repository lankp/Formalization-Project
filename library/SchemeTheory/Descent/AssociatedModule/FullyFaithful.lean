/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/FullyFaithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Balanced
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Full faithfulness of a left adjoint on a subcategory

A left adjoint is fully faithful on the objects at which the unit is an isomorphism. A morphism of
sheaves of modules on a scheme is an isomorphism if it is one on the sections over affine opens.

## Main results

* `CategoryTheory.Adjunction.bijective_map_of_isIso_unit_app`: a left adjoint is bijective on the
  morphisms to an object at which the unit is an isomorphism.
* `CategoryTheory.Adjunction.faithful_comp_L_of_mono_unit_app` and
  `CategoryTheory.Adjunction.full_comp_L_of_isIso_unit_app`: the composite of a functor `G` with a
  left adjoint is faithful, or full, if `G` is and the unit is a monomorphism, or an isomorphism, on
  the image of `G`.
* `AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_app_affineOpens`: isomorphisms of sheaves of
  modules are detected on affine opens.

## References

* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe v₁ v₂ v₃ u₁ u₂ u₃ u

namespace CategoryTheory.Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {A : Type u₃} [Category.{v₃} A] {L : C ⥤ D} {R : D ⥤ C} (h : L ⊣ R)

/-- The transpose of `L.map f` is `f` followed by the unit. -/
theorem homEquiv_map_eq_comp_unit {X Y : C} (f : X ⟶ Y) :
    h.homEquiv X (L.obj Y) (L.map f) = f ≫ h.unit.app Y := by
  rw [Adjunction.homEquiv_unit, h.unit_naturality]

/-- A left adjoint is bijective on the morphisms to an object at which the unit is an
isomorphism. -/
theorem bijective_map_of_isIso_unit_app (X : C) {Y : C} (hY : IsIso (h.unit.app Y)) :
    Function.Bijective (fun f : X ⟶ Y ↦ L.map f) := by
  have := hY
  refine ⟨fun f g hfg ↦ ?_, fun k ↦ ?_⟩
  · refine (cancel_mono (h.unit.app Y)).mp ?_
    rw [← h.homEquiv_map_eq_comp_unit f, ← h.homEquiv_map_eq_comp_unit g]
    exact congrArg _ hfg
  · refine ⟨h.homEquiv X (L.obj Y) k ≫ inv (h.unit.app Y), ?_⟩
    refine (h.homEquiv X (L.obj Y)).injective ?_
    rw [h.homEquiv_map_eq_comp_unit, Category.assoc, IsIso.inv_hom_id, Category.comp_id]

variable (G : A ⥤ C)

/-- If `G` is faithful and the unit of `L ⊣ R` is a monomorphism at the objects in the image of
`G`, then `G ⋙ L` is faithful. -/
theorem faithful_comp_L_of_mono_unit_app (hG : G.Faithful)
    (hu : ∀ a : A, Mono (h.unit.app (G.obj a))) : (G ⋙ L).Faithful where
  map_injective {X Y f g} hfg := by
    have := hu Y
    have := hG
    refine G.map_injective ((cancel_mono (h.unit.app (G.obj Y))).mp ?_)
    rw [← h.unit_naturality (G.map f), ← h.unit_naturality (G.map g)]
    exact congrArg _ (congrArg R.map hfg)

/-- If `G` is full and the unit of `L ⊣ R` is an isomorphism at the objects in the image of `G`,
then `G ⋙ L` is full. -/
theorem full_comp_L_of_isIso_unit_app (hG : G.Full)
    (hu : ∀ a : A, IsIso (h.unit.app (G.obj a))) : (G ⋙ L).Full where
  map_surjective {X Y} f := by
    have := hG
    obtain ⟨β, hβ⟩ := (h.bijective_map_of_isIso_unit_app (G.obj X) (hu Y)).2 f
    obtain ⟨γ, hγ⟩ := G.map_surjective β
    exact ⟨γ, by rw [Functor.comp_map, hγ]; exact hβ⟩

end CategoryTheory.Adjunction

namespace AlgebraicGeometry

/-- A morphism of sheaves of modules on a scheme is an isomorphism if it is one on the sections
over every affine open. -/
theorem Scheme.Modules.isIso_of_isIso_app_affineOpens {S : Scheme.{u}}
    {M N : SheafOfModules.{u} S.ringCatSheaf} (f : M ⟶ N)
    (h : ∀ U : S.affineOpens,
      IsIso (((SheafOfModules.toSheaf.{u} S.ringCatSheaf).map f).hom.app (op U.1))) :
    IsIso f := by
  have : IsIso ((SheafOfModules.toSheaf.{u} S.ringCatSheaf).map f) :=
    TopCat.Sheaf.isIso_iff_isIso_basis (B := fun U : S.affineOpens ↦ U.1)
      (by simpa using S.isBasis_affineOpens) h
  have : (SheafOfModules.toSheaf.{u} S.ringCatSheaf ⋙
      sheafToPresheaf (Opens.grothendieckTopology ↥S) AddCommGrpCat.{u}).ReflectsIsomorphisms :=
    inferInstanceAs (SheafOfModules.forget.{u} S.ringCatSheaf ⋙
      PresheafOfModules.toPresheaf _).ReflectsIsomorphisms
  have : (SheafOfModules.toSheaf.{u} S.ringCatSheaf).ReflectsIsomorphisms :=
    reflectsIsomorphisms_of_comp _ (sheafToPresheaf _ _)
  exact isIso_of_reflects_iso f (SheafOfModules.toSheaf.{u} S.ringCatSheaf)

end AlgebraicGeometry

end
