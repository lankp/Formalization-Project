/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/PresheafPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback

/-!
# Pullback of presheaves of modules along a functor into a large category

Let `F : C ⥤ D` be a functor from a small category to a category whose morphisms lie in the universe
of the objects of `C`, and let `φ : S ⟶ F.op ⋙ R` be a morphism of presheaves of rings. The
pushforward of presheaves of modules along `φ` has a left adjoint. The category `D` need not be
small.

## Main results

* `DCAG.ModulePullback.isRightAdjoint_pushforward`: the pushforward along `φ` has a left adjoint.
-/

@[expose] public section

universe v u

open CategoryTheory Limits Opposite Functor PresheafOfModules

namespace DCAG.ModulePullback

variable {C : Type u} [SmallCategory C] {D : Type v} [Category.{u} D]
  {F : C ⥤ D} {R : Dᵒᵖ ⥤ RingCat.{u}} {S : Cᵒᵖ ⥤ RingCat.{u}} (φ : S ⟶ F.op ⋙ R)

/-- Morphisms from the free presheaf of modules on the presheaf represented by `X` to the
pushforward of `M` are the sections of `M` over `F.obj X`. -/
noncomputable def pushforwardFreeYonedaEquiv (M : PresheafOfModules.{u} R) (X : C) :
    ((free S).obj (yoneda.obj X) ⟶ (pushforward φ).obj M) ≃ (M.obj (op (F.obj X)) : Type u) :=
  freeYonedaEquiv

/-- The bijection `pushforwardFreeYonedaEquiv` is natural in the presheaf of modules. -/
theorem pushforwardFreeYonedaEquiv_comp {M N : PresheafOfModules.{u} R} (X : C)
    (g : M ⟶ N) (m : (free S).obj (yoneda.obj X) ⟶ (pushforward φ).obj M) :
    pushforwardFreeYonedaEquiv φ N X (m ≫ (pushforward φ).map g)
      = ConcreteCategory.hom (g.app (op (F.obj X))) (pushforwardFreeYonedaEquiv φ M X m) :=
  freeYonedaEquiv_comp m ((pushforward φ).map g)

/-- The free presheaf of modules on the presheaf represented by `F.obj X` corepresents the
morphisms from the free presheaf of modules on the presheaf represented by `X` to a pushforward. -/
noncomputable def pushforwardCorepresentableBy (X : C) :
    (pushforward φ ⋙ coyoneda.obj (op ((free S).obj (yoneda.obj X)))).CorepresentableBy
      ((free R).obj (yoneda.obj (F.obj X))) where
  homEquiv {M} := freeYonedaEquiv.trans (pushforwardFreeYonedaEquiv φ M X).symm
  homEquiv_comp {M N} g f := (pushforwardFreeYonedaEquiv φ N X).injective (by
    change (pushforwardFreeYonedaEquiv φ N X)
        ((pushforwardFreeYonedaEquiv φ N X).symm (freeYonedaEquiv (f ≫ g))) =
      (pushforwardFreeYonedaEquiv φ N X)
        ((pushforwardFreeYonedaEquiv φ M X).symm (freeYonedaEquiv f) ≫ (pushforward φ).map g)
    rw [Equiv.apply_symm_apply, pushforwardFreeYonedaEquiv_comp, Equiv.apply_symm_apply,
      freeYonedaEquiv_comp])

/-- The pullback of the free presheaf of modules on a represented presheaf exists. -/
theorem pullbackObjIsDefined_free_yoneda (X : C) :
    pullbackObjIsDefined φ ((free S).obj (yoneda.obj X)) :=
  (pushforwardCorepresentableBy φ X).isCorepresentable

/-- The pullback of every presheaf of modules exists. -/
theorem pullbackObjIsDefined_eq_top : pullbackObjIsDefined.{u} φ = ⊤ := by
  ext M
  simp only [Pi.top_apply, Prop.top_eq_true, iff_true]
  apply leftAdjointObjIsDefined_of_isColimit
    M.isColimitFreeYonedaCoproductsCokernelCofork
  rintro (_ | _) <;>
    exact leftAdjointObjIsDefined_colimit _ fun _ ↦ pullbackObjIsDefined_free_yoneda _ _

/-- The pushforward of presheaves of modules along a functor from a small category has a left
adjoint. -/
instance isRightAdjoint_pushforward : (pushforward.{u} φ).IsRightAdjoint :=
  isRightAdjoint_of_leftAdjointObjIsDefined_eq_top (pullbackObjIsDefined_eq_top φ)

end DCAG.ModulePullback

end
