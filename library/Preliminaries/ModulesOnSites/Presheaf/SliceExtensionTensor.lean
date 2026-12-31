/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/SliceExtensionTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Flat
public import Preliminaries.ModulesOnSites.Presheaf.SliceExtensionFormula
public import Preliminaries.ModulesOnSites.Sheaf.TensorExactness

/-!
# The direct sum model of the extension by zero, and tensor products

Let `O` be a presheaf of commutative rings on a category and `U` an object.

## Main definitions

* `DCAG.Sites.OverModules.FormulaExtension.extensionFunctor`: extension by zero from the slice over
  `U`, by direct sums.
* `DCAG.Sites.OverModules.FormulaExtension.extensionAdjunction`: it is left adjoint to restriction.
* `DCAG.Sites.OverModules.FormulaExtension.extensionTensorIso`: the isomorphism `j_{U!}G ⊗ F ≅
  j_{U!}(G ⊗ F|_U)`, natural in `G`.

## References

* [Stacks Project, Tag 03EJ](https://stacks.math.columbia.edu/tag/03EJ)
* [Stacks Project, Tag 03ER](https://stacks.math.columbia.edu/tag/03ER)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped TensorProduct

universe v u w m

namespace DCAG.Sites.OverModules.FormulaExtension

open DCAG.Sites.OverModules

variable {C : Type u} [Category.{v} C]

attribute [local instance] Classical.decEq

/-- The restriction map on the summand of a morphism to `U`. -/
lemma extensionFormulaMap_lof (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
    (G : PresheafOfModules.{max v m} (overRingPresheaf O U))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (φ : X.unop ⟶ U) (ψ : Y.unop ⟶ U) (h : f.unop ≫ φ = ψ)
    (y : extensionFormulaSummands.{v, u, w, m} O U G X.unop φ) :
    extensionFormulaMap.{v, u, w, m} O U G f.unop
        (DirectSum.lof (O.obj X) (X.unop ⟶ U)
          (extensionFormulaSummands.{v, u, w, m} O U G X.unop) φ y) =
      DirectSum.lof (O.obj Y) (Y.unop ⟶ U)
        (extensionFormulaSummands.{v, u, w, m} O U G Y.unop) ψ
        (G.restrictₛₗ (Over.homMk f.unop h : Over.mk ψ ⟶ Over.mk φ).op y) :=
  extensionFormulaMap_of_hom O U G f.unop ψ φ h y

/-- The maps from the summands of the extension by zero of `G` to `N(X)` of a morphism from `G` to
the restriction of `N`. -/
noncomputable def descFamily {O : Cᵒᵖ ⥤ RingCat.{w}} {U : C}
    {G : PresheafOfModules.{max v m} (overRingPresheaf O U)} {H : PresheafOfModules.{max v m} O}
    (f : G ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) O).obj H) (X : Cᵒᵖ)
    (φ : X.unop ⟶ U) :
    extensionFormulaSummands.{v, u, w, m} O U G X.unop φ →ₗ[O.obj X] H.obj X :=
  (f.app (op (Over.mk φ))).hom

/-- `descFamily` is the family of components of the morphism it is built from. -/
lemma descFamily_apply {O : Cᵒᵖ ⥤ RingCat.{w}} {U : C}
    {G : PresheafOfModules.{max v m} (overRingPresheaf O U)} {H : PresheafOfModules.{max v m} O}
    (f : G ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) O).obj H) (X : Cᵒᵖ)
    (φ : X.unop ⟶ U) (y : extensionFormulaSummands.{v, u, w, m} O U G X.unop φ) :
    descFamily f X φ y = f.app (op (Over.mk φ)) y := rfl

/-- A morphism out of the extension of `G`, determined by a morphism from `G` into the
restriction of the target. -/
noncomputable def extensionDesc (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
    (G : PresheafOfModules.{max v m} (overRingPresheaf O U))
    (H : PresheafOfModules.{max v m} O)
    (f : G ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) O).obj H) :
    extensionFormulaObject.{v, u, w, m} O U G ⟶ H where
  app X := ModuleCat.ofHom (DirectSum.toModule (O.obj X) _ (H.obj X) (descFamily f X))
  naturality {X Y} g := by
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro φ
    apply LinearMap.ext
    intro y
    change (DirectSum.toModule (O.obj Y) _ (H.obj Y) (descFamily f Y))
        (extensionFormulaMap.{v, u, w, m} O U G g.unop
          (DirectSum.lof (O.obj X) _
            (extensionFormulaSummands.{v, u, w, m} O U G X.unop) φ y)) =
      H.map g ((DirectSum.toModule (O.obj X) _ (H.obj X) (descFamily f X))
        (DirectSum.lof (O.obj X) _
          (extensionFormulaSummands.{v, u, w, m} O U G X.unop) φ y))
    rw [extensionFormulaMap_lof O U G g φ (g.unop ≫ φ) rfl,
      DirectSum.toModule_lof, DirectSum.toModule_lof, descFamily_apply, descFamily_apply]
    exact PresheafOfModules.naturality_apply f
      (Over.homMk g.unop rfl : Over.mk (g.unop ≫ φ) ⟶ Over.mk φ).op y

/-- The adjunction bijection: morphisms out of the formula object correspond to morphisms
into the restriction. -/
noncomputable def extensionHomEquiv (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
    (G : PresheafOfModules.{max v m} (overRingPresheaf O U))
    (H : PresheafOfModules.{max v m} O) :
    (extensionFormulaObject.{v, u, w, m} O U G ⟶ H) ≃
      (G ⟶ (PresheafOfModules.pushforward₀ (Over.forget U) O).obj H) where
  toFun f := extensionFormulaInclusion.{v, u, w, m} O U G ≫
    (PresheafOfModules.pushforward₀ (Over.forget U) O).map f
  invFun := extensionDesc O U G H
  left_inv f := by
    ext X : 1
    apply ModuleCat.hom_ext
    apply DirectSum.linearMap_ext
    intro φ
    apply LinearMap.ext
    intro y
    change (DirectSum.toModule (O.obj X) _ (H.obj X)
      (descFamily (extensionFormulaInclusion.{v, u, w, m} O U G ≫
        (PresheafOfModules.pushforward₀ (Over.forget U) O).map f) X))
      (DirectSum.lof (O.obj X) _
        (extensionFormulaSummands.{v, u, w, m} O U G X.unop) φ y) = _
    exact (DirectSum.toModule_lof ..)
  right_inv f := by
    ext X : 1
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    change (DirectSum.toModule (O.obj (op X.unop.left)) _ (H.obj (op X.unop.left))
      (descFamily f (op X.unop.left)))
      (DirectSum.lof (O.obj (op X.unop.left)) _
        (extensionFormulaSummands.{v, u, w, m} O U G X.unop.left) X.unop.hom x) = _
    exact (DirectSum.toModule_lof ..)

/-- The adjunction bijection is natural in the target. -/
lemma extensionHomEquiv_naturality (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
    (G : PresheafOfModules.{max v m} (overRingPresheaf O U))
    (H H' : PresheafOfModules.{max v m} O) (g : H ⟶ H')
    (f : extensionFormulaObject.{v, u, w, m} O U G ⟶ H) :
    extensionHomEquiv O U G H' (f ≫ g) = extensionHomEquiv O U G H f ≫
      (PresheafOfModules.pushforward₀ (Over.forget U) O).map g := by
  simp only [extensionHomEquiv, Equiv.coe_fn_mk, Functor.map_comp, Category.assoc]

/-- Extension from `C/U`, as the concrete direct sum of the extension formula. -/
noncomputable def extensionFunctor (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    PresheafOfModules.{max v m} (overRingPresheaf O U) ⥤ PresheafOfModules.{max v m} O :=
  Adjunction.leftAdjointOfEquiv (extensionHomEquiv O U) (extensionHomEquiv_naturality O U)

/-- Extension from `C/U` is left adjoint to restriction. -/
noncomputable def extensionAdjunction (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C) :
    extensionFunctor O U ⊣ PresheafOfModules.pushforward₀ (Over.forget U) O :=
  Adjunction.adjunctionOfEquivLeft (extensionHomEquiv O U) (extensionHomEquiv_naturality O U)

/-- The inclusion of the summand of `φ` into the sections over `X` of the extension by zero of `G`.
-/
noncomputable def formulaι (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
    (G : PresheafOfModules.{max v m} (overRingPresheaf O U)) (X : Cᵒᵖ) (φ : X.unop ⟶ U) :
    extensionFormulaSummands.{v, u, w, m} O U G X.unop φ →ₗ[O.obj X]
      ((extensionFunctor O U).obj G).obj X :=
  DirectSum.lof (O.obj X) _ _ φ

/-- The extension functor acts on a summand of the extension formula by the corresponding
component of the morphism. -/
lemma extensionFunctor_map_lof (O : Cᵒᵖ ⥤ RingCat.{w}) (U : C)
    {G H : PresheafOfModules.{max v m} (overRingPresheaf O U)} (f : G ⟶ H)
    (X : Cᵒᵖ) (φ : X.unop ⟶ U) (x : extensionFormulaSummands.{v, u, w, m} O U G X.unop φ) :
    ((extensionFunctor O U).map f).app X (formulaι O U G X φ x) =
      formulaι O U H X φ (f.app (op (Over.mk φ)) x) := by
  change (DirectSum.toModule (O.obj X) (X.unop ⟶ U) (((extensionFunctor O U).obj H).obj X)
    (fun ψ => (formulaι O U H X ψ).comp (f.app (op (Over.mk ψ))).hom))
      (DirectSum.lof (O.obj X) _ _ φ x) = _
  exact (DirectSum.toModule_lof ..)

section Tensor

open AlgebraicGeometry.SheafOfModules (ringPresheaf)
open AlgebraicGeometry.SheafOfModules.PresheafOfModules (tensorRight)

variable (O : Cᵒᵖ ⥤ CommRingCat.{w}) (U : C)

/-- The presheaf of modules `G ⊗ j_U^* F` on the slice, whose extension the tensor product
with `F` of the extension of `G` is compared to. -/
noncomputable abbrev tensorPullback
    (F : PresheafOfModules.{max v m} (ringPresheaf O))
    (G : PresheafOfModules.{max v m} (overRingPresheaf (ringPresheaf O) U)) :
    PresheafOfModules.{max v m} (overRingPresheaf (ringPresheaf O) U) :=
  (presheafTensorRight (O := (Over.forget U).op ⋙ O)
    ((PresheafOfModules.pushforward₀ (Over.forget U) (ringPresheaf O)).obj F)).obj G

/-- The naturality square of `extensionTensorObjIso`, evaluated on a pure tensor of an element of
one summand. -/
lemma extensionTensor_naturality_lof
    (F : PresheafOfModules.{max v m} (ringPresheaf O))
    (G : PresheafOfModules.{max v m} (overRingPresheaf (ringPresheaf O) U))
    {X Y : Cᵒᵖ} (f : X ⟶ Y) (φ : X.unop ⟶ U)
    (a : extensionFormulaSummands.{v, u, w, m} (ringPresheaf O) U G X.unop φ)
    (b : F.obj X) :
    TensorProduct.directSumLeft ((ringPresheaf O).obj Y) ((ringPresheaf O).obj Y)
        (extensionFormulaSummands.{v, u, w, m} (ringPresheaf O) U G Y.unop) (F.obj Y)
        (extensionFormulaMap.{v, u, w, m} (ringPresheaf O) U G f.unop
            (DirectSum.lof ((ringPresheaf O).obj X) (X.unop ⟶ U)
              (extensionFormulaSummands.{v, u, w, m} (ringPresheaf O) U G X.unop) φ a)
          ⊗ₜ[(ringPresheaf O).obj Y] F.map f b) =
      extensionFormulaMap.{v, u, w, m} (ringPresheaf O) U (tensorPullback O U F G) f.unop
        (TensorProduct.directSumLeft ((ringPresheaf O).obj X) ((ringPresheaf O).obj X)
          (extensionFormulaSummands.{v, u, w, m} (ringPresheaf O) U G X.unop) (F.obj X)
          (DirectSum.lof ((ringPresheaf O).obj X) (X.unop ⟶ U)
            (extensionFormulaSummands.{v, u, w, m} (ringPresheaf O) U G X.unop) φ a
            ⊗ₜ[(ringPresheaf O).obj X] b)) := by
  refine Eq.trans (congrArg (fun t =>
      TensorProduct.directSumLeft ((ringPresheaf O).obj Y) ((ringPresheaf O).obj Y)
        (extensionFormulaSummands.{v, u, w, m} (ringPresheaf O) U G Y.unop) (F.obj Y)
        (t ⊗ₜ[(ringPresheaf O).obj Y] F.map f b))
      (extensionFormulaMap_lof (ringPresheaf O) U G f φ (f.unop ≫ φ) rfl a)) ?_
  refine Eq.trans (TensorProduct.directSumLeft_tmul_lof ((ringPresheaf O).obj Y)
      ((ringPresheaf O).obj Y) (f.unop ≫ φ) _ _) ?_
  refine Eq.trans ?_ (congrArg (fun t =>
      extensionFormulaMap.{v, u, w, m} (ringPresheaf O) U (tensorPullback O U F G) f.unop t)
      (TensorProduct.directSumLeft_tmul_lof ((ringPresheaf O).obj X) ((ringPresheaf O).obj X)
        φ a b)).symm
  exact (extensionFormulaMap_lof (ringPresheaf O) U (tensorPullback O U F G) f φ
    (f.unop ≫ φ) rfl (a ⊗ₜ[(ringPresheaf O).obj X] b)).symm

/-- Tensoring the extension of `G` with `F` is the extension of `G ⊗ j_U^* F`: objectwise
this is the distributivity of the tensor product over the direct sum of the extension
formula. -/
noncomputable def extensionTensorObjIso
    (F : PresheafOfModules.{max v m} (ringPresheaf O))
    (G : PresheafOfModules.{max v m} (overRingPresheaf (ringPresheaf O) U)) :
    (presheafTensorRight (O := O) F).obj ((extensionFunctor (ringPresheaf O) U).obj G) ≅
      (extensionFunctor (ringPresheaf O) U).obj (tensorPullback O U F G) := by
  refine PresheafOfModules.isoMk (fun X =>
    (TensorProduct.directSumLeft ((ringPresheaf O).obj X) ((ringPresheaf O).obj X)
      (extensionFormulaSummands.{v, u, w, m} (ringPresheaf O) U G X.unop)
      (F.obj X)).toModuleIso) fun X Y f => ?_
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply DirectSum.linearMap_ext
  intro φ
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  exact extensionTensor_naturality_lof O U F G f φ a b

/-- The component of `extensionTensorObjIso` on a pure tensor of a summand element. -/
lemma extensionTensorObjIso_hom_formulaι
    (F : PresheafOfModules.{max v m} (ringPresheaf O))
    (G : PresheafOfModules.{max v m} (overRingPresheaf (ringPresheaf O) U))
    (X : Cᵒᵖ) (φ : X.unop ⟶ U)
    (a : extensionFormulaSummands.{v, u, w, m} (ringPresheaf O) U G X.unop φ)
    (b : F.obj X) :
    (extensionTensorObjIso O U F G).hom.app X
        (formulaι (ringPresheaf O) U G X φ a ⊗ₜ[(ringPresheaf O).obj X] b) =
      formulaι (ringPresheaf O) U (tensorPullback O U F G) X φ
        (a ⊗ₜ[(ringPresheaf O).obj X] b) :=
  TensorProduct.directSumLeft_tmul_lof ((ringPresheaf O).obj X) ((ringPresheaf O).obj X) φ a b

/-- `extensionTensorObjIso`, as a natural isomorphism of functors. -/
noncomputable def extensionTensorIso
    (F : PresheafOfModules.{max v m} (ringPresheaf O)) :
    extensionFunctor (ringPresheaf O) U ⋙
        presheafTensorRight.{v, u, w, max v m, max v m} (O := O) F ≅
      presheafTensorRight.{v, max u v, w, max v m, max v m} (O := (Over.forget U).op ⋙ O)
          ((PresheafOfModules.pushforward₀ (Over.forget U) (ringPresheaf O)).obj F) ⋙
        extensionFunctor (ringPresheaf O) U := by
  refine NatIso.ofComponents (extensionTensorObjIso O U F) @fun G H f => ?_
  ext X : 1
  apply ModuleCat.hom_ext
  apply TensorProduct.ext
  apply DirectSum.linearMap_ext
  intro φ
  refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
  have e1 := extensionFunctor_map_lof (ringPresheaf O) U f X φ a
  have e2 := extensionTensorObjIso_hom_formulaι O U F H X φ (f.app (op (Over.mk φ)) a) b
  have e3 := extensionTensorObjIso_hom_formulaι O U F G X φ a b
  have e4 := extensionFunctor_map_lof (ringPresheaf O) U
    ((presheafTensorRight (O := (Over.forget U).op ⋙ O)
      ((PresheafOfModules.pushforward₀ (Over.forget U) (ringPresheaf O)).obj F)).map f)
    X φ (a ⊗ₜ[(ringPresheaf O).obj X] b)
  exact (congrArg (fun t => (extensionTensorObjIso O U F H).hom.app X
      (t ⊗ₜ[(ringPresheaf O).obj X] b)) e1).trans
    (e2.trans (e4.symm.trans (congrArg (fun t =>
      ((extensionFunctor (ringPresheaf O) U).map
          ((presheafTensorRight (O := (Over.forget U).op ⋙ O)
            ((PresheafOfModules.pushforward₀ (Over.forget U) (ringPresheaf O)).obj F)).map
            f)).app X t)
      e3).symm))

end Tensor

end DCAG.Sites.OverModules.FormulaExtension

end
