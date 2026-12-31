/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/LiftDifferencePairHomComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp

/-!
# The adjunction of inverse and direct image for a composite

## Main results

* `Adjunction.homEquiv_leftAdjointUniq_inv_comp`: the transpose of a morphism for a composite of
  adjunctions.
* `homEquiv_modulePullbackCompIso_inv_comp`: the case of the adjunction `(f ≫ g)^* ⊣ (f ≫ g)_*` for
  morphisms of algebraic spaces.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 03LU
-/

public section

open CategoryTheory

universe u

/-- Let `F₁ ⊣ G₁`, `F₂ ⊣ G₂` and `F' ⊣ G'` be adjunctions with `G₂ ⋙ G₁ ≅ G'`, so that
`F' ≅ F₁ ⋙ F₂`.  Let `θ : F₁X ⟶ Y` and `κ : Y ⟶ G₂Z`.  The transpose of the composite of `F₂θ` with
the transpose of `κ` is the composite of the transpose of `θ` with `G₁κ`. -/
theorem CategoryTheory.Adjunction.homEquiv_leftAdjointUniq_inv_comp {C D E : Type*}
    [Category C] [Category D] [Category E] {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D}
    {F' : C ⥤ E} {G' : E ⥤ C} (a₁ : F₁ ⊣ G₁) (a₂ : F₂ ⊣ G₂) (i : G₂ ⋙ G₁ ≅ G') (a' : F' ⊣ G')
    (a : F₁ ⋙ F₂ ⊣ G') (ha : a = (a₁.comp a₂).ofNatIsoRight i) {X : C} {Y : D} {Z : E}
    (θ : F₁.obj X ⟶ Y) (κ : Y ⟶ G₂.obj Z) :
    a'.homEquiv _ _ ((Adjunction.leftAdjointUniq a a').inv.app X ≫
        F₂.map θ ≫ (a₂.homEquiv _ _).symm κ) =
      a₁.homEquiv _ _ θ ≫ G₁.map κ ≫ i.hom.app Z := by
  subst ha
  rw [Adjunction.leftAdjointUniq_inv_app, Adjunction.homEquiv_unit, Functor.map_comp,
    ← Category.assoc, Adjunction.unit_leftAdjointUniq_hom_app, ← Adjunction.homEquiv_unit,
    Adjunction.homEquiv_ofNatIsoRight_apply, Adjunction.comp_homEquiv, Equiv.trans_apply,
    Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply,
    Adjunction.homEquiv_naturality_right, Category.assoc]

namespace AlgebraicGeometry.Space

/-- Let `f : V₁ ⟶ V₂` and `g : V₂ ⟶ V₃` be morphisms of algebraic spaces, `θ : g^*M ⟶ N` and
`κ : N ⟶ f_*N'`.  The transpose of `(f ≫ g)^*M ≅ f^*g^*M ⟶ f^*N ⟶ N'` is the composite of the
transpose of `θ` with `g_*κ`. -/
theorem homEquiv_modulePullbackCompIso_inv_comp (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {V₁ V₂ V₃ : AlgebraicSpaces B S hS} (f : V₁ ⟶ V₂) (g : V₂ ⟶ V₃)
    {N : Modules.{u, u} B S hS V₂.1 V₂.2} {N' : Modules.{u, u} B S hS V₁.1 V₁.2}
    (κ : N ⟶ (modulePushforward B S hS f).obj N') {M : Modules.{u, u} B S hS V₃.1 V₃.2}
    (θ : (modulePullback B S hS g).obj M ⟶ N) :
    (modulePullbackAdjunction B S hS (f ≫ g)).homEquiv _ _
        ((modulePullbackCompIso B S hS f g).inv.app M ≫ (modulePullback B S hS f).map θ ≫
          ((modulePullbackAdjunction B S hS f).homEquiv _ _).symm κ) =
      (modulePullbackAdjunction B S hS g).homEquiv _ _ θ ≫ (modulePushforward B S hS g).map κ ≫
        (modulePushforwardCompIso B S hS f g).hom.app N' := by
  rw [modulePullbackCompIso_eq]
  exact Adjunction.homEquiv_leftAdjointUniq_inv_comp (modulePullbackAdjunction B S hS g)
    (modulePullbackAdjunction B S hS f) (modulePushforwardCompIso B S hS f g)
    (modulePullbackAdjunction B S hS (f ≫ g)) (moduleCompAdjunction B S hS f g) rfl θ κ

end AlgebraicGeometry.Space
