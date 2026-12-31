/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RingedSpace/RestrictTransitive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.ModulesOnSites.OverFunctorExact

/-!
# Transitivity of the restriction of sheaves of modules to a slice

Let `R` be a sheaf of rings on a site and `f : U' ⟶ U` a morphism of the site. A morphism between
the restrictions of two sheaves of modules to `U` restricts to a morphism between their restrictions
to `U'`. For morphisms out of the structure sheaf this is the restriction of sections.

## Main definitions

* `SheafOfModules.overRestrict`: the restriction along `f` of a morphism `M.over U ⟶ N.over U`.
* `SheafOfModules.overSectionsAlong`: the global section of `M.over U'` given by a section of `M`
  over `U`.
* `SheafOfModules.overUnitHom`: the morphism `𝒪|_{U'} ⟶ M|_{U'}` given by a section of `M` over `U`.

## Main results

* `SheafOfModules.overRestrict_comp`, `SheafOfModules.overRestrict_map`: `overRestrict` respects
  composition and extends the restriction of global morphisms.
* `SheafOfModules.overRestrict_eq_overUnitHom`: the restriction of a morphism out of the structure
  sheaf is given by the restricted section.
* `SheafOfModules.overUnitHom_comp`: a local lift of a section along `M ⟶ N` gives a lift of the
  morphism out of the structure sheaf.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace SheafOfModules

universe v u v₁ u₁

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

section Additive

/-- Sheaves of modules on a slice have finite biproducts. -/
public instance hasFiniteBiproducts_over (R : Sheaf J RingCat.{u}) (U : C) :
    HasFiniteBiproducts (SheafOfModules.{v} (R.over U)) :=
  HasFiniteBiproducts.of_hasFiniteProducts

end Additive

section OverRestrict

variable {U' U : C} (f : U' ⟶ U) {M N P : SheafOfModules.{v} R}

/-- The restriction along `f : U' ⟶ U` of a morphism between the restrictions of `M` and `N` to `U`.
-/
public def overRestrict (γ : M.over U ⟶ N.over U) : M.over U' ⟶ N.over U' :=
  (overFunctorMap R f).inv.app M ≫ (overMap R f).map γ ≫ (overFunctorMap R f).hom.app N

/-- The restriction to `U'` of the restriction of `u : M ⟶ N` to `U` is the restriction of `u` to
`U'`. -/
@[simp]
public theorem overRestrict_map (u : M ⟶ N) :
    overRestrict f ((overFunctor R U).map u) = (overFunctor R U').map u := by
  rw [overRestrict, ← Functor.comp_map, (overFunctorMap R f).hom.naturality u,
    ← Category.assoc, Iso.inv_hom_id_app, Category.id_comp]

/-- The restriction of morphisms along `f` is compatible with composition. -/
public theorem overRestrict_comp (γ : M.over U ⟶ N.over U) (δ : N.over U ⟶ P.over U) :
    overRestrict f (γ ≫ δ) = overRestrict f γ ≫ overRestrict f δ := by
  simp only [overRestrict, Functor.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

end OverRestrict

section Sections

variable {U' U : C} {M N : SheafOfModules.{u} R}

/-- The global section of the restriction of `M` to `U'` given by a section `a` of `M` over `U` and
`f : U' ⟶ U`. Its value at `V ⟶ U'` is the restriction of `a` to `V`. -/
public def overSectionsAlong (f : U' ⟶ U) (a : M.val.obj (op U)) : (M.over U').sections :=
  PresheafOfModules.sectionsMk
    (fun V : (Over U')ᵒᵖ => M.val.map (V.unop.hom ≫ f).op a)
    (fun V V' g => by
      change M.val.map g.unop.left.op (M.val.map (V.unop.hom ≫ f).op a) = _
      rw [← M.val.map_comp_apply]
      exact M.val.congr_map_apply
        (by rw [← op_comp, ← Category.assoc, Over.w g.unop]) a)

/-- The restriction of the structure sheaf to a slice is the structure sheaf of the slice. -/
public def overUnitIso (R : Sheaf J RingCat.{u}) (U : C) :
    (unit R).over U ≅ unit (R.over U) :=
  Iso.refl _

/-- The section over `U` given by a morphism from the structure sheaf of the slice over `U`. -/
public def unitSection (γ : (unit R).over U ⟶ N.over U) : N.val.obj (op U) :=
  ((N.over U).unitHomEquiv ((overUnitIso R U).inv ≫ γ)).val (op (Over.mk (𝟙 U)))

/-- The morphism from the structure sheaf of the slice over `U'` given by the restriction along `f :
U' ⟶ U` of a section of `M` over `U`. -/
public def overUnitHom (f : U' ⟶ U) (a : M.val.obj (op U)) : (unit R).over U' ⟶ M.over U' :=
  (overUnitIso R U').hom ≫ (M.over U').unitHomEquiv.symm (overSectionsAlong f a)

/-- The value at `V ⟶ U'` of the section given by the restriction of `γ` along `f : U' ⟶ U` is the
value at `V ⟶ U' ⟶ U` of the section given by `γ`. -/
public theorem unitHomEquiv_overRestrict_val (f : U' ⟶ U)
    (γ : (unit R).over U ⟶ N.over U) (V : (Over U')ᵒᵖ) :
    ((N.over U').unitHomEquiv ((overUnitIso R U').inv ≫ overRestrict f γ)).val V =
      ((N.over U).unitHomEquiv ((overUnitIso R U).inv ≫ γ)).val
        (op (Over.mk (V.unop.hom ≫ f))) :=
  rfl

/-- The value at `h : V ⟶ U` of the section given by `γ` is the restriction along `h` of the section
`unitSection γ` over `U`. -/
public theorem unitHomEquiv_val_over_mk {V : C} (γ : (unit R).over U ⟶ N.over U) (h : V ⟶ U) :
    ((N.over U).unitHomEquiv ((overUnitIso R U).inv ≫ γ)).val (op (Over.mk h)) =
      N.val.map h.op (unitSection γ) :=
  (((N.over U).unitHomEquiv ((overUnitIso R U).inv ≫ γ)).property
    (Over.homMk h (by simp) : Over.mk h ⟶ Over.mk (𝟙 U)).op).symm

/-- The restriction along `f` of a morphism from the structure sheaf is given by the restriction of
its section. -/
public theorem overRestrict_eq_overUnitHom (f : U' ⟶ U) (γ : (unit R).over U ⟶ N.over U) :
    overRestrict f γ = overUnitHom f (unitSection γ) := by
  rw [overUnitHom, ← Iso.inv_comp_eq]
  refine (N.over U').unitHomEquiv.injective
    (PresheafOfModules.sections_ext _ _ fun V₀ => ?_)
  rw [Equiv.apply_symm_apply, unitHomEquiv_overRestrict_val]
  exact (unitHomEquiv_val_over_mk ..)

/-- Let `p : M ⟶ N` be a morphism, `s` a section of `N` over `U` and `a` a section of `M` over `V`
whose image is the restriction of `s` along `f₂ : V ⟶ U`. For `f₁ : U' ⟶ V`, the morphism given by
`a` is a lift along `p` of the morphism given by `s`. -/
public theorem overUnitHom_comp (p : M ⟶ N) {V : C} (f₁ : U' ⟶ V) (f₂ : V ⟶ U)
    (a : M.val.obj (op V)) (s : N.val.obj (op U))
    (hag : p.val.app (op V) a = N.val.map f₂.op s) :
    overUnitHom f₁ a ≫ (overFunctor R U').map p = overUnitHom (f₁ ≫ f₂) s := by
  rw [overUnitHom, overUnitHom, Category.assoc, ← Iso.eq_inv_comp, Iso.inv_hom_id_assoc]
  refine (N.over U').unitHomEquiv.injective
    (PresheafOfModules.sections_ext _ _ fun V₀ => ?_)
  rw [unitHomEquiv_comp_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  change p.val.app (op V₀.unop.left) (M.val.map (V₀.unop.hom ≫ f₁).op a) = _
  rw [PresheafOfModules.naturality_apply, hag, ← N.val.map_comp_apply, ← op_comp]
  exact N.val.congr_map_apply (by rw [Category.assoc]) _

end Sections

end SheafOfModules

end
