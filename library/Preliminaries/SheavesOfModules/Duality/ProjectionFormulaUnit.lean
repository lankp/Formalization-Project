/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.ModulesOnSites.Presheaf.MonoidalClosed
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.ModulesOnSites.Sheaf.TensorUnitSections
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula

/-!
# The projection formula for the structure sheaf

## Main definitions

* `DCAG.RingedSpace.pullbackObjUnitIso`: the isomorphism `f^* 𝒪_Y ≅ 𝒪_X`.

## Main results

* `DCAG.RingedSpace.comparison_rightUnitor`: the morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is compatible
  with `A ⊗ 𝒪_Y ≅ A`.
* `DCAG.RingedSpace.comparison_leftUnitor`: the morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is compatible
  with `𝒪_Y ⊗ A ≅ A`.
* `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_unit`: the morphism `h_* G ⊗
  𝒪_S ⟶ h_*(G ⊗ h^* 𝒪_S)` of schemes is an isomorphism.

## References

* [Stacks Project, Tag 01E8](https://stacks.math.columbia.edu/tag/01E8)
-/

@[expose] public section

attribute [local implicit_reducible] TopCat.Presheaf.IsSheaf TopCat.Sheaf
  AlgebraicGeometry.SheafedSpace.sheaf

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry

open scoped CategoryTheory.Prod TensorProduct

universe u

namespace DCAG.RingedSpace

open RingedSpaceModuleAdjunction PresheafOfModules CategoryTheory.Sheaf

section

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The isomorphism `f^* 𝒪_Y ≅ 𝒪_X`. -/
noncomputable def pullbackObjUnitIso :
    (pullbackFunctor f).obj (_root_.SheafOfModules.unit (structureRingSheaf Y)) ≅
      _root_.SheafOfModules.unit (structureRingSheaf X) :=
  modulePullbackObjUnitIso f

/-- The isomorphism `f^* 𝒪_Y ≅ 𝒪_X` sends the inverse image of a section to its image in `𝒪_X`. -/
lemma pullbackObjUnitIso_hom_pullbackUnit (U : (Opens Y.carrier)ᵒᵖ)
    (r : (structureRingSheaf Y).obj.obj U) :
    (pullbackObjUnitIso f).hom.val.app ((opensMap f).op.obj U)
        (pullbackUnit f (_root_.SheafOfModules.unit (structureRingSheaf Y)) U r) =
      sharp f U r := by
  have h := _root_.SheafOfModules.pullbackPushforwardAdjunction_homEquiv_pullbackObjUnitToUnit.{u}
    (structureSheafHom f)
  rw [Adjunction.homEquiv_unit] at h
  have h2 := congrArg
    (fun k ↦ PresheafOfModules.Hom.app (_root_.SheafOfModules.Hom.val k) U r) h
  exact h2.trans
    (_root_.SheafOfModules.unitToPushforwardObjUnit_val_app_apply (structureSheafHom f) r)

end

section

variable (X : RingedSpace.{u, u})

/-- The isomorphism `A ⊗ 𝒪_X ≅ A` is natural. -/
lemma tensorSheafUnitRightIso_naturality
    {A A' : _root_.SheafOfModules.{u} (structureRingSheaf X)} (u : A ⟶ A') :
    ((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf))).map
          ((u ×ₘ 𝟙 (_root_.SheafOfModules.unit (structureRingSheaf X))) :
            ((A, _root_.SheafOfModules.unit (structureRingSheaf X)) : _ × _) ⟶
              (A', _root_.SheafOfModules.unit (structureRingSheaf X))) ≫
        (tensorSheafUnitRightIso X A').hom =
      (tensorSheafUnitRightIso X A).hom ≫ u := by
  refine DCAG.SheafOfModules.Tensor.sheafification_hom_ext (tensorObj_hom_ext fun U x r ↦ ?_)
  have l1 := tensorSheaf_map_unit_tmul X u
    (𝟙 (_root_.SheafOfModules.unit (structureRingSheaf X))) U x r
  have l2 := tensorSheafUnitRightIso_hom_tensorSheafUnit_tmul X A' U (u.val.app U x) r
  have l3 := tensorSheafUnitRightIso_hom_tensorSheafUnit_tmul X A U x r
  have l4 : ∀ (c : (structureRingSheaf X).obj.obj U) (z : A.val.obj U),
      (u.val.app U) (c • z) = c • (u.val.app U) z := fun _ _ ↦ map_smul _ _ _
  exact (congrArg ((tensorSheafUnitRightIso X A').hom.val.app U) l1).trans
    (l2.trans ((congrArg (u.val.app U) l3).trans (l4 r x)).symm)

end

section

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- A morphism out of `f^* P` is `f^* ψ` if its adjoint is. -/
private lemma comp_eq_pullbackMap_of_homEquiv
    {P A : _root_.SheafOfModules.{u} (structureRingSheaf Y)}
    {W : _root_.SheafOfModules.{u} (structureRingSheaf X)}
    (c : (pullbackFunctor f).obj P ⟶ W) (φ : W ⟶ (pullbackFunctor f).obj A) (ψ : P ⟶ A)
    (h : (pullbackAdjunction f).homEquiv _ _ c ≫ (pushforwardFunctor f).map φ =
      ψ ≫ (pullbackAdjunction f).unit.app A) : c ≫ φ = (pullbackFunctor f).map ψ := by
  refine ((pullbackAdjunction f).homEquiv _ _).injective ?_
  rw [Adjunction.homEquiv_naturality_right, h, ← Adjunction.unit_naturality,
    Adjunction.homEquiv_unit]

/-- The morphism `f^* A ⊗ f^* 𝒪_Y ⟶ f^* A ⊗ 𝒪_X` on a tensor of sections. -/
private lemma tensorSheafMap_nu_pullbackUnit_tmul
    (A : _root_.SheafOfModules.{u} (structureRingSheaf Y)) (U : (Opens Y.carrier)ᵒᵖ)
    (x : A.val.obj U) (r : (structureRingSheaf Y).obj.obj U) :
    Hom.app (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        X.sheaf))).map
          ((𝟙 ((pullbackFunctor f).obj A) ×ₘ (pullbackObjUnitIso f).hom) :
            (((pullbackFunctor f).obj A, (pullbackFunctor f).obj
                (_root_.SheafOfModules.unit (structureRingSheaf Y))) : _ × _) ⟶
              ((pullbackFunctor f).obj A,
                _root_.SheafOfModules.unit (structureRingSheaf X)))).val
        ((opensMap f).op.obj U)
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
            (PresheafOfModules.tensorObj (O := (X).presheaf) (((pullbackFunctor f).obj A)).val
            (((pullbackFunctor f).obj (_root_.SheafOfModules.unit (structureRingSheaf Y)))).val))
          ((opensMap f).op.obj U)
          (pullbackUnit f A U x ⊗ₜ
            pullbackUnit f (_root_.SheafOfModules.unit (structureRingSheaf Y)) U r)) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
          (PresheafOfModules.tensorObj (O := (X).presheaf) (((pullbackFunctor f).obj A)).val
          ((_root_.SheafOfModules.unit (structureRingSheaf X))).val)) ((opensMap f).op.obj U)
        (pullbackUnit f A U x ⊗ₜ sharp f U r) := by
  have mappedTensor := tensorSheaf_map_unit_tmul X
    (𝟙 ((pullbackFunctor f).obj A)) (pullbackObjUnitIso f).hom
    ((opensMap f).op.obj U) (pullbackUnit f A U x)
    (pullbackUnit f (_root_.SheafOfModules.unit (structureRingSheaf Y)) U r)
  refine mappedTensor.trans ?_
  exact congrArg (fun scalar ↦
    Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf) ((pullbackFunctor f).obj A).val
        (_root_.SheafOfModules.unit (structureRingSheaf X)).val))
      ((opensMap f).op.obj U) (pullbackUnit f A U x ⊗ₜ scalar))
    (pullbackObjUnitIso_hom_pullbackUnit f U r)

/-- The adjoint of the statement of `comparison_rightUnitor`. -/
lemma comparisonTranspose_rightUnitor (A : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    comparisonTranspose f A (_root_.SheafOfModules.unit (structureRingSheaf Y)) ≫
        (pushforwardFunctor f).map
          (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              X.sheaf))).map
              ((𝟙 ((pullbackFunctor f).obj A) ×ₘ (pullbackObjUnitIso f).hom) :
                (((pullbackFunctor f).obj A, (pullbackFunctor f).obj
                    (_root_.SheafOfModules.unit (structureRingSheaf Y))) : _ × _) ⟶
                  ((pullbackFunctor f).obj A,
                    _root_.SheafOfModules.unit (structureRingSheaf X))) ≫
            (tensorSheafUnitRightIso X ((pullbackFunctor f).obj A)).hom) =
      (tensorSheafUnitRightIso Y A).hom ≫ (pullbackAdjunction f).unit.app A := by
  refine DCAG.SheafOfModules.Tensor.sheafification_hom_ext (tensorObj_hom_ext fun U x r ↦ ?_)
  refine Eq.trans (congrArg (fun z ↦
      (tensorSheafUnitRightIso X ((pullbackFunctor f).obj A)).hom.val.app
          ((opensMap f).op.obj U)
        (Hom.app (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            X.sheaf))).map
            ((𝟙 ((pullbackFunctor f).obj A) ×ₘ (pullbackObjUnitIso f).hom) :
              (((pullbackFunctor f).obj A, (pullbackFunctor f).obj
                  (_root_.SheafOfModules.unit (structureRingSheaf Y))) : _ × _) ⟶
                ((pullbackFunctor f).obj A,
                  _root_.SheafOfModules.unit (structureRingSheaf X)))).val
          ((opensMap f).op.obj U) z))
    (comparisonTranspose_unit_tmul f A
      (_root_.SheafOfModules.unit (structureRingSheaf Y)) U x r)) ?_
  refine Eq.trans (congrArg
    ((tensorSheafUnitRightIso X ((pullbackFunctor f).obj A)).hom.val.app
      ((opensMap f).op.obj U)) (tensorSheafMap_nu_pullbackUnit_tmul f A U x r)) ?_
  refine Eq.trans (tensorSheafUnitRightIso_hom_tensorSheafUnit_tmul X
    ((pullbackFunctor f).obj A) ((opensMap f).op.obj U) (pullbackUnit f A U x)
    (sharp f U r)) ?_
  exact ((congrArg (fun z ↦ ((pullbackAdjunction f).unit.app A).val.app U z)
    (tensorSheafUnitRightIso_hom_tensorSheafUnit_tmul Y A U x r)).trans
      (pullbackUnit_smul f A U r x)).symm

/-- The morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is compatible with `A ⊗ 𝒪_Y ≅ A`. -/
lemma comparison_rightUnitor (A : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    comparison f A (_root_.SheafOfModules.unit (structureRingSheaf Y)) ≫
        (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            X.sheaf))).map
            ((𝟙 ((pullbackFunctor f).obj A) ×ₘ (pullbackObjUnitIso f).hom) :
              (((pullbackFunctor f).obj A, (pullbackFunctor f).obj
                  (_root_.SheafOfModules.unit (structureRingSheaf Y))) : _ × _) ⟶
                ((pullbackFunctor f).obj A,
                  _root_.SheafOfModules.unit (structureRingSheaf X))) ≫
          (tensorSheafUnitRightIso X ((pullbackFunctor f).obj A)).hom) =
      (pullbackFunctor f).map (tensorSheafUnitRightIso Y A).hom := by
  refine comp_eq_pullbackMap_of_homEquiv f _ _ _ ?_
  rw [homEquiv_comparison]
  exact comparisonTranspose_rightUnitor f A

/-! ### The same coherence with the structure sheaf in the first tensor factor -/

/-- The morphism `f^* 𝒪_Y ⊗ f^* A ⟶ 𝒪_X ⊗ f^* A` on a tensor of sections. -/
private lemma tensorSheafMap_pullbackObjUnit_tmul
    (A : _root_.SheafOfModules.{u} (structureRingSheaf Y)) (U : (Opens Y.carrier)ᵒᵖ)
    (r : (structureRingSheaf Y).obj.obj U) (x : A.val.obj U) :
    Hom.app (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        X.sheaf))).map
          (((pullbackObjUnitIso f).hom ×ₘ 𝟙 ((pullbackFunctor f).obj A)) :
            (((pullbackFunctor f).obj (_root_.SheafOfModules.unit (structureRingSheaf Y)),
                (pullbackFunctor f).obj A) : _ × _) ⟶
              (_root_.SheafOfModules.unit (structureRingSheaf X),
                (pullbackFunctor f).obj A))).val
        ((opensMap f).op.obj U)
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
            (PresheafOfModules.tensorObj (O := (X).presheaf) (((pullbackFunctor f).obj
            (_root_.SheafOfModules.unit (structureRingSheaf Y)))).val
            (((pullbackFunctor f).obj A)).val))
          ((opensMap f).op.obj U)
          (pullbackUnit f (_root_.SheafOfModules.unit (structureRingSheaf Y)) U r ⊗ₜ
            pullbackUnit f A U x)) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
          (PresheafOfModules.tensorObj (O := (X).presheaf) ((_root_.SheafOfModules.unit
          (structureRingSheaf X))).val (((pullbackFunctor f).obj A)).val)) ((opensMap f).op.obj U)
        (sharp f U r ⊗ₜ pullbackUnit f A U x) := by
  have mappedTensor := tensorSheaf_map_unit_tmul X
    (pullbackObjUnitIso f).hom (𝟙 ((pullbackFunctor f).obj A))
    ((opensMap f).op.obj U)
    (pullbackUnit f (_root_.SheafOfModules.unit (structureRingSheaf Y)) U r)
    (pullbackUnit f A U x)
  refine mappedTensor.trans ?_
  exact congrArg (fun scalar ↦
    Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction X.sheaf).unit.app
      (PresheafOfModules.tensorObj (O := X.presheaf)
        (_root_.SheafOfModules.unit (structureRingSheaf X)).val
        ((pullbackFunctor f).obj A).val))
      ((opensMap f).op.obj U) (scalar ⊗ₜ pullbackUnit f A U x))
    (pullbackObjUnitIso_hom_pullbackUnit f U r)

/-- The adjoint of the statement of `comparison_leftUnitor`. -/
lemma comparisonTranspose_leftUnitor (A : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    comparisonTranspose f (_root_.SheafOfModules.unit (structureRingSheaf Y)) A ≫
        (pushforwardFunctor f).map
          (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
              X.sheaf))).map
              (((pullbackObjUnitIso f).hom ×ₘ 𝟙 ((pullbackFunctor f).obj A)) :
                (((pullbackFunctor f).obj
                    (_root_.SheafOfModules.unit (structureRingSheaf Y)),
                      (pullbackFunctor f).obj A) : _ × _) ⟶
                  (_root_.SheafOfModules.unit (structureRingSheaf X),
                    (pullbackFunctor f).obj A)) ≫
            (tensorSheafUnitLeftIso X ((pullbackFunctor f).obj A)).hom) =
      (tensorSheafUnitLeftIso Y A).hom ≫ (pullbackAdjunction f).unit.app A := by
  refine DCAG.SheafOfModules.Tensor.sheafification_hom_ext (tensorObj_hom_ext fun U r x ↦ ?_)
  refine Eq.trans (congrArg (fun z ↦
      (tensorSheafUnitLeftIso X ((pullbackFunctor f).obj A)).hom.val.app
          ((opensMap f).op.obj U)
        (Hom.app (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            X.sheaf))).map
            (((pullbackObjUnitIso f).hom ×ₘ 𝟙 ((pullbackFunctor f).obj A)) :
              (((pullbackFunctor f).obj (_root_.SheafOfModules.unit (structureRingSheaf Y)),
                  (pullbackFunctor f).obj A) : _ × _) ⟶
                (_root_.SheafOfModules.unit (structureRingSheaf X),
                  (pullbackFunctor f).obj A))).val
          ((opensMap f).op.obj U) z))
    (comparisonTranspose_unit_tmul f
      (_root_.SheafOfModules.unit (structureRingSheaf Y)) A U r x)) ?_
  refine Eq.trans (congrArg
    ((tensorSheafUnitLeftIso X ((pullbackFunctor f).obj A)).hom.val.app
      ((opensMap f).op.obj U)) (tensorSheafMap_pullbackObjUnit_tmul f A U r x)) ?_
  refine Eq.trans (tensorSheafUnitLeftIso_hom_tensorSheafUnit_tmul X
    ((pullbackFunctor f).obj A) ((opensMap f).op.obj U) (sharp f U r)
    (pullbackUnit f A U x)) ?_
  exact ((congrArg (fun z ↦ ((pullbackAdjunction f).unit.app A).val.app U z)
    (tensorSheafUnitLeftIso_hom_tensorSheafUnit_tmul Y A U r x)).trans
      (pullbackUnit_smul f A U r x)).symm

/-- The morphism `f^*(A ⊗ B) ⟶ f^* A ⊗ f^* B` is compatible with `𝒪_Y ⊗ A ≅ A`. -/
lemma comparison_leftUnitor (A : _root_.SheafOfModules.{u} (structureRingSheaf Y)) :
    comparison f (_root_.SheafOfModules.unit (structureRingSheaf Y)) A ≫
        (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
            X.sheaf))).map
            (((pullbackObjUnitIso f).hom ×ₘ 𝟙 ((pullbackFunctor f).obj A)) :
              (((pullbackFunctor f).obj
                  (_root_.SheafOfModules.unit (structureRingSheaf Y)),
                    (pullbackFunctor f).obj A) : _ × _) ⟶
                (_root_.SheafOfModules.unit (structureRingSheaf X),
                  (pullbackFunctor f).obj A)) ≫
          (tensorSheafUnitLeftIso X ((pullbackFunctor f).obj A)).hom) =
      (pullbackFunctor f).map (tensorSheafUnitLeftIso Y A).hom := by
  refine comp_eq_pullbackMap_of_homEquiv f _ _ _ ?_
  rw [homEquiv_comparison]
  exact comparisonTranspose_leftUnitor f A

end

end DCAG.RingedSpace

namespace DCAG.AlgebraicGeometry.ProjectionFormula

/-! ### The abstract reduction -/

section Abstract

universe u₁ v₁ u₂ v₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
  (A : C × C ⥤ C) (B : D × D ⥤ D) (α : A ⋙ L ⟶ L.prod L ⋙ B)
  {eC : C} {eD : D} (ρA : ∀ Z : C, A.obj (Z, eC) ≅ Z) (ρB : ∀ W : D, B.obj (W, eD) ≅ W)
  (ν : L.obj eC ≅ eD)

/-- The morphism of the projection formula at the unit object is that of the unit constraints. -/
lemma adjunctionTensorMap_unitObj_comp
    (hρB : ∀ {W W' : D} (u : W ⟶ W'), B.map (u ×ₘ 𝟙 eD) ≫ (ρB W').hom = (ρB W).hom ≫ u)
    (hcoh : ∀ Z : C, α.app (Z, eC) ≫ B.map (𝟙 (L.obj Z) ×ₘ ν.hom) ≫ (ρB (L.obj Z)).hom =
      L.map (ρA Z).hom)
    (G : D) :
    adjunctionTensorMap adj A B α G eC ≫
        R.map (B.map (𝟙 G ×ₘ ν.hom) ≫ (ρB G).hom) = (ρA (R.obj G)).hom := by
  unfold adjunctionTensorMap
  rw [← Adjunction.homEquiv_naturality_right]
  have h1 : B.map (adj.counit.app G ×ₘ 𝟙 (L.obj eC)) ≫ B.map (𝟙 G ×ₘ ν.hom)
      = B.map (𝟙 (L.obj (R.obj G)) ×ₘ ν.hom) ≫ B.map (adj.counit.app G ×ₘ 𝟙 eD) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    apply Prod.ext <;> simp
  calc adj.homEquiv _ _ ((α.app (R.obj G, eC) ≫ B.map (adj.counit.app G ×ₘ 𝟙 (L.obj eC))) ≫
          (B.map (𝟙 G ×ₘ ν.hom) ≫ (ρB G).hom))
      = adj.homEquiv _ _ (L.map (ρA (R.obj G)).hom ≫ adj.counit.app G) := by
        congr 1
        rw [Category.assoc, ← Category.assoc (B.map (adj.counit.app G ×ₘ 𝟙 (L.obj eC))), h1,
          Category.assoc, hρB (W := L.obj (R.obj G)) (W' := G) (adj.counit.app G),
          ← Category.assoc (B.map (𝟙 (L.obj (R.obj G)) ×ₘ ν.hom)), ← Category.assoc,
          hcoh (R.obj G)]
    _ = (ρA (R.obj G)).hom := by
        rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_unit,
          adj.right_triangle_components, Category.comp_id]

/-- The morphism of the projection formula at the unit object is an isomorphism. -/
lemma isIso_adjunctionTensorMap_unitObj
    (hρB : ∀ {W W' : D} (u : W ⟶ W'), B.map (u ×ₘ 𝟙 eD) ≫ (ρB W').hom = (ρB W).hom ≫ u)
    (hcoh : ∀ Z : C, α.app (Z, eC) ≫ B.map (𝟙 (L.obj Z) ×ₘ ν.hom) ≫ (ρB (L.obj Z)).hom =
      L.map (ρA Z).hom)
    (G : D) : IsIso (adjunctionTensorMap adj A B α G eC) := by
  have : IsIso ((𝟙 G ×ₘ ν.hom) : ((G, L.obj eC) : D × D) ⟶ (G, eD)) :=
    ⟨(𝟙 G ×ₘ ν.inv), by apply Prod.ext <;> simp, by apply Prod.ext <;> simp⟩
  have : IsIso (B.map (𝟙 G ×ₘ ν.hom) ≫ (ρB G).hom) := inferInstance
  have h2 : adjunctionTensorMap adj A B α G eC =
      (ρA (R.obj G)).hom ≫ inv (R.map (B.map (𝟙 G ×ₘ ν.hom) ≫ (ρB G).hom)) := by
    rw [← adjunctionTensorMap_unitObj_comp adj A B α ρA ρB ν hρB hcoh G, Category.assoc,
      IsIso.hom_inv_id, Category.comp_id]
  rw [h2]
  infer_instance

end Abstract

/-! ### The projection formula at the structure sheaf -/

open RingedSpaceModuleAdjunction DCAG.RingedSpace

/-- The morphism `f_* G ⊗ 𝒪_Y ⟶ f_*(G ⊗ f^* 𝒪_Y)` is an isomorphism for every morphism of ringed
spaces. -/
lemma isIso_adjunctionTensorMap_comparisonNatTrans_unit {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (G : _root_.SheafOfModules.{u} (structureRingSheaf X)) :
    IsIso (adjunctionTensorMap (pullbackAdjunction f) ((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))) ((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)))
      (comparisonNatTrans f) G (_root_.SheafOfModules.unit (structureRingSheaf Y))) :=
  isIso_adjunctionTensorMap_unitObj (pullbackAdjunction f) ((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} Y.sheaf))) ((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.sheaf)))
    (comparisonNatTrans f) (tensorSheafUnitRightIso Y) (tensorSheafUnitRightIso X)
    (pullbackObjUnitIso f) (fun u ↦ tensorSheafUnitRightIso_naturality X u)
    (fun Z ↦ comparison_rightUnitor f Z) G

/-- The morphism `h_* G ⊗ 𝒪_S ⟶ h_*(G ⊗ h^* 𝒪_S)` of schemes is an isomorphism. -/
lemma isIso_projectionFormulaMap_unit {T S : Scheme.{u}} (h : T ⟶ S)
    (G : _root_.SheafOfModules.{u} (structureSheafRing T.toRingedSpace)) :
    IsIso (projectionFormulaMap h G
      (_root_.SheafOfModules.unit (structureSheafRing S.toRingedSpace))) := by
  rw [projectionFormulaMap_eq]
  exact isIso_adjunctionTensorMap_comparisonNatTrans_unit h.toLRSHom.toShHom G

end DCAG.AlgebraicGeometry.ProjectionFormula

end
