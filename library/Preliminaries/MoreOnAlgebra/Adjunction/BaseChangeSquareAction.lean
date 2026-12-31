/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/BaseChangeSquareAction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Mates

/-!
# Mates of a square of adjunctions and actions

Let `Lf ⊣ Rf` and `Lf' ⊣ Rf'` be the horizontal adjunctions of a square with the vertical functors
`Lg` and `Lg'`, and let `Lf ⋙ Rf ≅ Tens` and `Lf' ⋙ Rf' ≅ Tens'`. Each object `Rf K` has an action
`Tens (Rf K) ⟶ Rf K`, by the counit, and likewise for `Rf'`. The mate `Lg (Rf K) ⟶ Rf' (Lg' K)` of
the square commutes with the actions.

For the extension and restriction of scalars along `R → A` the functor `Tens` is the tensor product
with `A`, and the action is the module structure over `A`.

## Main definitions

* `DCAG.CategoryTheory.BaseChange.action`: the action on `Rf K`.
* `DCAG.CategoryTheory.BaseChange.tensorComparisonOfIso`: the map `Lg (Tens X) ⟶ Tens' (Lg X)`.

## Main results

* `DCAG.CategoryTheory.BaseChange.tensorComparison_comp_action_of_mate`: the mate commutes with the
  actions.
* `DCAG.CategoryTheory.BaseChange.tensorComparisonOfIso_comp_action`: the same for a square that
  commutes up to isomorphism.
* `DCAG.CategoryTheory.BaseChange.action_comp_eq_of_tensorComparisonOfIso`: a criterion for the
  equality of two actions.

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.CategoryTheory.BaseChange

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {A : Type u₁} {B : Type u₂} {A' : Type u₃} {B' : Type u₄}
  [Category.{v₁} A] [Category.{v₂} B] [Category.{v₃} A'] [Category.{v₄} B']

/-- The action `Tens (Rf K) ⟶ Rf K` given by `Lf ⋙ Rf ≅ Tens` and the counit. For the extension and
restriction of scalars it is the module structure. -/
def action {Lf : A ⥤ B} {Rf : B ⥤ A} {Tens : A ⥤ A} (adjf : Lf ⊣ Rf) (pf : Lf ⋙ Rf ≅ Tens)
    (K : B) : Tens.obj (Rf.obj K) ⟶ Rf.obj K :=
  pf.inv.app (Rf.obj K) ≫ Rf.map (adjf.counit.app K)

variable {Lf : A ⥤ B} {Rf : B ⥤ A} {Lf' : A' ⥤ B'} {Rf' : B' ⥤ A'}
  {Lg : A ⥤ A'} {Lg' : B ⥤ B'} {Lc : A ⥤ B'}
  (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf') (eg : Lg ⋙ Lf' ≅ Lc) (ef : Lf ⋙ Lg' ≅ Lc)
  {Tens : A ⥤ A} {Tens' : A' ⥤ A'} (pf : Lf ⋙ Rf ≅ Tens) (pf' : Lf' ⋙ Rf' ≅ Tens')

/-- Let `β` be the mate of `α : Lg ⋙ Lf' ⟶ Lf ⋙ Lg'`, and let `k` be a right inverse of
`Rf' (α (Rf W))` in the order of composition. The map from `Lg (Tens (Rf W))` to `Tens' (Lg (Rf W))`
made from `β` and `k`, followed by `Tens' (β W)` and the action on `Rf' (Lg' W)`, is the image under
`Lg` of the action on `Rf W`, followed by `β W`. -/
theorem tensorComparison_comp_action_of_mate (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
    {Tens : A ⥤ A} {Tens' : A' ⥤ A'} (pf : Lf ⋙ Rf ≅ Tens) (pf' : Lf' ⋙ Rf' ≅ Tens')
    (α : TwoSquare Lg Lf Lf' Lg') (β : TwoSquare Rf Lg' Lg Rf')
    (hα : mateEquiv adjf adjf' α = β) (W : B)
    (k : Rf'.obj (Lg'.obj (Lf.obj (Rf.obj W))) ⟶ Rf'.obj (Lf'.obj (Lg.obj (Rf.obj W))))
    (hk : k ≫ Rf'.map (α.app (Rf.obj W)) = 𝟙 _) :
    (Lg.map (pf.inv.app (Rf.obj W)) ≫ β.app (Lf.obj (Rf.obj W)) ≫ k ≫
          pf'.hom.app (Lg.obj (Rf.obj W))) ≫
        Tens'.map (β.app W) ≫ action adjf' pf' (Lg'.obj W) =
      Lg.map (action adjf pf W) ≫ β.app W := by
  have hcounit : Lf'.map (β.app W) ≫ adjf'.counit.app (Lg'.obj W) =
      α.app (Rf.obj W) ≫ Lg'.map (adjf.counit.app W) := by
    rw [← hα]
    exact mateEquiv_counit adjf adjf' α W
  have hnat : β.app (Lf.obj (Rf.obj W)) ≫ Rf'.map (Lg'.map (adjf.counit.app W)) =
      Lg.map (Rf.map (adjf.counit.app W)) ≫ β.app W :=
    (β.naturality (adjf.counit.app W)).symm
  simp only [action, Category.assoc, Functor.map_comp]
  rw [← pf'.hom.naturality_assoc, ← hnat]
  refine congrArg (_ ≫ _ ≫ ·) ?_
  rw [show pf'.hom.app ((Lg' ⋙ Rf').obj W) ≫ pf'.inv.app (Rf'.obj (Lg'.obj W)) ≫ _ = _ from
    pf'.hom_inv_id_app_assoc _ _, Functor.comp_map, ← Rf'.map_comp, hcounit, Rf'.map_comp,
    reassoc_of% hk]

/-- The map `Lg (Tens X) ⟶ Tens' (Lg X)` given by isomorphisms `Lf ⋙ Lg' ≅ Lg ⋙ Lf'` and
`Lg' ⋙ Rf' ≅ Rf ⋙ Lg`. -/
def tensorComparisonOfIso {Tens : A ⥤ A} {Tens' : A' ⥤ A'}
    (pf : Lf ⋙ Rf ≅ Tens) (pf' : Lf' ⋙ Rf' ≅ Tens')
    (γ : Lf ⋙ Lg' ≅ Lg ⋙ Lf') (Θ : Lg' ⋙ Rf' ≅ Rf ⋙ Lg) (X : A) :
    Lg.obj (Tens.obj X) ⟶ Tens'.obj (Lg.obj X) :=
  Lg.map (pf.inv.app X) ≫ Θ.inv.app (Lf.obj X) ≫ Rf'.map (γ.hom.app X) ≫
    pf'.hom.app (Lg.obj X)

/-- Let the inverses of `γ : Lf ⋙ Lg' ≅ Lg ⋙ Lf'` and `Θ : Lg' ⋙ Rf' ≅ Rf ⋙ Lg` be mates. Then `Θ⁻¹`
commutes with the actions, along `tensorComparisonOfIso`. -/
theorem tensorComparisonOfIso_comp_action {Tens : A ⥤ A} {Tens' : A' ⥤ A'}
    (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
    (pf : Lf ⋙ Rf ≅ Tens) (pf' : Lf' ⋙ Rf' ≅ Tens')
    (γ : Lf ⋙ Lg' ≅ Lg ⋙ Lf') (Θ : Lg' ⋙ Rf' ≅ Rf ⋙ Lg)
    (hα : mateEquiv adjf adjf' (TwoSquare.mk Lg Lf Lf' Lg' γ.inv) =
      TwoSquare.mk Rf Lg' Lg Rf' Θ.inv)
    (W : B) :
    tensorComparisonOfIso pf pf' γ Θ (Rf.obj W) ≫ Tens'.map (Θ.inv.app W) ≫
        action adjf' pf' (Lg'.obj W) =
      Lg.map (action adjf pf W) ≫ Θ.inv.app W :=
  tensorComparison_comp_action_of_mate adjf adjf' pf pf' _ _ hα W
    (Rf'.map (γ.hom.app (Rf.obj W)))
    ((Rf'.map_comp _ _).symm.trans ((congrArg Rf'.map (γ.hom_inv_id_app _)).trans (Rf'.map_id _)))

/-- Let `t`, `n₁`, `n₂` and `m` satisfy `t ≫ n₁ = n₂ ≫ Tens' (Θ W)`, and let `n₁` be `m` followed by
`tensorComparisonOfIso`. Then `n₂` followed by the action on `Rf' (Lg' W)` and `Θ W` is `t ≫ m`
followed by the image under `Lg` of the action on `Rf W`. -/
theorem action_comp_eq_of_tensorComparisonOfIso {Tens : A ⥤ A} {Tens' : A' ⥤ A'}
    (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
    (pf : Lf ⋙ Rf ≅ Tens) (pf' : Lf' ⋙ Rf' ≅ Tens')
    (γ : Lf ⋙ Lg' ≅ Lg ⋙ Lf') (Θ : Lg' ⋙ Rf' ≅ Rf ⋙ Lg)
    (hα : mateEquiv adjf adjf' (TwoSquare.mk Lg Lf Lf' Lg' γ.inv) =
      TwoSquare.mk Rf Lg' Lg Rf' Θ.inv)
    (W : B) {M₁ M₂ : A'} (t : M₁ ⟶ M₂)
    (n₁ : M₂ ⟶ Tens'.obj (Lg.obj (Rf.obj W)))
    (n₂ : M₁ ⟶ Tens'.obj (Rf'.obj (Lg'.obj W)))
    (m : M₂ ⟶ Lg.obj (Tens.obj (Rf.obj W)))
    (hn : t ≫ n₁ = n₂ ≫ Tens'.map (Θ.hom.app W))
    (ha : m ≫ tensorComparisonOfIso pf pf' γ Θ (Rf.obj W) = n₁) :
    n₂ ≫ action adjf' pf' (Lg'.obj W) ≫ Θ.hom.app W =
      t ≫ m ≫ Lg.map (action adjf pf W) := by
  have hL : tensorComparisonOfIso pf pf' γ Θ (Rf.obj W) ≫ Tens'.map (Θ.inv.app W) ≫
      action adjf' pf' (Lg'.obj W) ≫ Θ.hom.app W = Lg.map (action adjf pf W) := by
    rw [← Category.assoc (Tens'.map (Θ.inv.app W)), ← Category.assoc,
      tensorComparisonOfIso_comp_action adjf adjf' pf pf' γ Θ hα W, Category.assoc,
      Θ.inv_hom_id_app]
    simp
  rw [← hL, ← Category.assoc m, ha, ← Category.assoc t, hn]
  simp only [Category.assoc]
  rw [← Category.assoc (Tens'.map (Θ.hom.app W)), ← Tens'.map_comp, Θ.hom_inv_id_app,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The statement of `DCAG.CategoryTheory.BaseChange.action_comp_eq_of_tensorComparisonOfIso` with
the definition of the actions inserted. -/
theorem comp_counit_eq_of_tensorComparisonOfIso {Tens : A ⥤ A} {Tens' : A' ⥤ A'}
    (adjf : Lf ⊣ Rf) (adjf' : Lf' ⊣ Rf')
    (pf : Lf ⋙ Rf ≅ Tens) (pf' : Lf' ⋙ Rf' ≅ Tens')
    (γ : Lf ⋙ Lg' ≅ Lg ⋙ Lf') (Θ : Lg' ⋙ Rf' ≅ Rf ⋙ Lg)
    (hα : mateEquiv adjf adjf' (TwoSquare.mk Lg Lf Lf' Lg' γ.inv) =
      TwoSquare.mk Rf Lg' Lg Rf' Θ.inv)
    (W : B) {M₁ M₂ : A'} (t : M₁ ⟶ M₂)
    (n₁ : M₂ ⟶ Tens'.obj (Lg.obj (Rf.obj W)))
    (n₂ : M₁ ⟶ Tens'.obj (Rf'.obj (Lg'.obj W)))
    (m : M₂ ⟶ Lg.obj (Tens.obj (Rf.obj W)))
    (hn : t ≫ n₁ = n₂ ≫ Tens'.map (Θ.hom.app W))
    (ha : m ≫ tensorComparisonOfIso pf pf' γ Θ (Rf.obj W) = n₁) :
    n₂ ≫ pf'.inv.app (Rf'.obj (Lg'.obj W)) ≫ Rf'.map (adjf'.counit.app (Lg'.obj W)) ≫
        Θ.hom.app W =
      t ≫ m ≫ Lg.map (pf.inv.app (Rf.obj W) ≫ Rf.map (adjf.counit.app W)) := by
  rw [← Category.assoc (pf'.inv.app (Rf'.obj (Lg'.obj W)))]
  exact action_comp_eq_of_tensorComparisonOfIso adjf adjf' pf pf' γ Θ hα W t n₁ n₂ m hn ha

end DCAG.CategoryTheory.BaseChange
