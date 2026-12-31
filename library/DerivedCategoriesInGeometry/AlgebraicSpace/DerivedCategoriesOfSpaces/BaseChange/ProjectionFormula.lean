/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula

/-!
# The projection map of a morphism of algebraic spaces

For a morphism `f : X ⟶ Y` of algebraic spaces, AxiomMath's `smallEtaleProjectionFormulaMap` is the
map `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` of Stacks 08IN.  This file describes it as a transpose under
`Lf^* ⊣ Rf_*`, and proves that it is natural in `K`.

## Main results

* `DCAG.BaseChange.smallEtaleProjectionFormulaMap_eq_homEquiv`: the projection map is the
  transpose of `Lf^*(Rf_*E ⊗^L K) ≅ Lf^*Rf_*E ⊗^L Lf^*K ⟶ E ⊗^L Lf^*K`.
* `DCAG.BaseChange.smallEtaleProjectionFormulaMap_naturality_right`: it is natural in `K`.

## References

* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open scoped CategoryTheory.Prod

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The projection map `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` is the transpose, under `Lf^* ⊣ Rf_*`, of
the isomorphism `Lf^*(Rf_*E ⊗^L K) ≅ Lf^*Rf_*E ⊗^L Lf^*K` (Stacks 07A4) followed by the counit
`Lf^*Rf_*E ⟶ E` in the first factor. -/
theorem smallEtaleProjectionFormulaMap_eq_homEquiv (f : X ⟶ Y) (E : D B S hS X) (K : D B S hS Y) :
    smallEtaleProjectionFormulaMap B S hS f E K =
      (pullPushAdj f).homEquiv (tensorObj ((push f).obj E) K) (tensorObj E ((pull f).obj K))
        ((smallEtaleDerivedPullbackTensorIso f).hom.app ((push f).obj E, K) ≫
          (Functor.uncurry.obj (tensor X)).map
            ((pullPushAdj f).counit.app E ×ₘ 𝟙 ((pull f).obj K))) := rfl

/-- The projection map `Rf_*E ⊗^L K ⟶ Rf_*(E ⊗^L Lf^*K)` is natural in `K`. -/
theorem smallEtaleProjectionFormulaMap_naturality_right (f : X ⟶ Y) (E : D B S hS X)
    {K K' : D B S hS Y} (k : K ⟶ K') :
    ((tensor Y).obj ((push f).obj E)).map k ≫ smallEtaleProjectionFormulaMap B S hS f E K' =
      smallEtaleProjectionFormulaMap B S hS f E K ≫
        (push f).map (((tensor X).obj E).map ((pull f).map k)) := by
  rw [smallEtaleProjectionFormulaMap_eq_homEquiv, smallEtaleProjectionFormulaMap_eq_homEquiv,
    ← Adjunction.homEquiv_naturality_left, ← Adjunction.homEquiv_naturality_right]
  congr 1
  have h := (smallEtaleDerivedPullbackTensorIso f).hom.naturality
    ((𝟙 ((push f).obj E), k) : ((push f).obj E, K) ⟶ ((push f).obj E, K'))
  simp only [Functor.comp_map, Functor.uncurry_obj_map, Functor.prod_map,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp, Category.comp_id] at h ⊢
  rw [reassoc_of% h]
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Functor.prod_obj, Category.assoc]
  refine congrArg
    (fun φ ↦ (smallEtaleDerivedPullbackTensorIso f).hom.app ((push f).obj E, K) ≫ φ) ?_
  exact (Category.id_comp _).trans
    (((tensor X).map ((pullPushAdj f).counit.app E)).naturality ((pull f).map k))

end DCAG.BaseChange
