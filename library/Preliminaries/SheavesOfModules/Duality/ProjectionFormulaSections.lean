/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectionFormulaSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.Duality.AffineProjectionFormula

/-!
# The morphism of the projection formula on sections

## Main results

* `DCAG.RingedSpace.counit_pullbackUnit`: the counit of `f^* ⊣ f_*` sends the inverse image of a
  section `x` of `f_* F` to `x`.
* `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap_app_eq`: on sections, the morphism
  of the projection formula is the composition of `h_* G ⊗ H ⟶ h_*(h^* h_* G ⊗ h^* H)` with the
  counit.
* `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap_unit_tmul`: the morphism of the
  projection formula sends `x ⊗ y` to `x ⊗ h^* y`.
* `DCAG.AlgebraicGeometry.ProjectionFormula.projectionFormulaMap_unique`: a morphism `h_* G ⊗ H ⟶
  h_*(G ⊗ h^* H)` that sends `x ⊗ y` to `x ⊗ h^* y` is that of the projection formula.
* `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_isOpenCover`: the morphism
  of the projection formula is an isomorphism if it is so over the members of an open covering.
* `DCAG.AlgebraicGeometry.ProjectionFormula.isIso_projectionFormulaMap_of_restrict_affineOpens`: the
  morphism of the projection formula is an isomorphism if it is so over all affine open sets.
* `DCAG.AlgebraicGeometry.ProjectionFormula.isAffineHom_morphismRestrict`: the restriction of an
  affine morphism over an open set is affine.

## References

* [Stacks Project, Tag 01E6](https://stacks.math.columbia.edu/tag/01E6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped TensorProduct
open scoped CategoryTheory.Prod

universe u

namespace DCAG.RingedSpace

open RingedSpaceModuleAdjunction _root_.PresheafOfModules

/-- The counit of `f^* ⊣ f_*` sends the inverse image of a section `x` of `f_* F` to `x`. -/
lemma counit_pullbackUnit {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (F : SheafOfModules.{u} (structureSheafRing X)) (U : (Opens Y.carrier)ᵒᵖ)
    (x : ((modulePushforward f).obj F).val.obj U) :
    Hom.app ((modulePullbackPushforwardAdjunction f).counit.app F).val
        ((opensMap f).op.obj U) (pullbackUnit f ((modulePushforward f).obj F) U x) = x :=
  hom_congr_apply (congrArg (fun k ↦ SheafOfModules.Hom.val k)
    ((modulePullbackPushforwardAdjunction f).right_triangle_components (Y := F))) U x

end DCAG.RingedSpace

namespace DCAG.AlgebraicGeometry.ProjectionFormula

open RingedSpaceModuleAdjunction DCAG.RingedSpace _root_.PresheafOfModules

variable {T S : Scheme.{u}} (h : T ⟶ S)
  (G : SheafOfModules.{u} (structureSheafRing T.toRingedSpace))
  (H : SheafOfModules.{u} (structureSheafRing S.toRingedSpace))

/-! ### The projection-formula morphism on local sections -/

/-- On sections, the morphism of the projection formula is the composition of `h_* G ⊗ H ⟶ h_*(h^*
h_* G ⊗ h^* H)` with the counit. -/
lemma projectionFormulaMap_app_eq (W : (Opens S.toRingedSpace.carrier)ᵒᵖ)
    (x : ((modulePushforward h.toLRSHom.toShHom).obj G).val.obj W) (y : H.val.obj W) :
    Hom.app (projectionFormulaMap h G H).val W
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
            S.toRingedSpace.sheaf).unit.app
            (PresheafOfModules.tensorObj (O := (S.toRingedSpace).presheaf)
              (((modulePushforward h.toLRSHom.toShHom).obj G)).val (H).val)) W (x ⊗ₜ y)) =
      Hom.app (((Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((T.toRingedSpace)).presheaf, ((T.toRingedSpace)).IsSheaf⟩)).map
          ((((modulePullbackPushforwardAdjunction h.toLRSHom.toShHom).counit.app G),
            (𝟙 ((modulePullback h.toLRSHom.toShHom).obj H))) : (_, _) ⟶ (_, _)))).val
        ((opensMap h.toLRSHom.toShHom).op.obj W)
        (Hom.app ((modulePullbackPushforwardAdjunction h.toLRSHom.toShHom).homEquiv _ _
            (comparison h.toLRSHom.toShHom
              ((modulePushforward h.toLRSHom.toShHom).obj G) H)).val W
          (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
              S.toRingedSpace.sheaf).unit.app
              (PresheafOfModules.tensorObj (O := (S.toRingedSpace).presheaf)
                (((modulePushforward h.toLRSHom.toShHom).obj G)).val (H).val)) W (x ⊗ₜ y))) :=
  hom_congr_apply (congrArg SheafOfModules.Hom.val (projectionFormulaMap_eq h G H)) W _

/-- The morphism of the projection formula sends `x ⊗ y` to `x ⊗ h^* y`. -/
lemma projectionFormulaMap_unit_tmul (W : (Opens S.toRingedSpace.carrier)ᵒᵖ)
    (x : ((modulePushforward h.toLRSHom.toShHom).obj G).val.obj W) (y : H.val.obj W) :
    Hom.app (projectionFormulaMap h G H).val W
        (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
            S.toRingedSpace.sheaf).unit.app
            (PresheafOfModules.tensorObj (O := (S.toRingedSpace).presheaf)
              (((modulePushforward h.toLRSHom.toShHom).obj G)).val (H).val)) W (x ⊗ₜ y)) =
      Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
          T.toRingedSpace.sheaf).unit.app
          (PresheafOfModules.tensorObj (O := (T.toRingedSpace).presheaf)
            (G).val (((modulePullback h.toLRSHom.toShHom).obj H)).val))
        ((opensMap h.toLRSHom.toShHom).op.obj W)
        (x ⊗ₜ pullbackUnit h.toLRSHom.toShHom H W y) := by
  refine (projectionFormulaMap_app_eq h G H W x y).trans ?_
  refine (congrArg (Hom.app _ ((opensMap h.toLRSHom.toShHom).op.obj W))
    (comparison_homEquiv_unit_tmul h.toLRSHom.toShHom
      ((modulePushforward h.toLRSHom.toShHom).obj G) H W x y)).trans ?_
  refine (tensorSheaf_map_unit_tmul T.toRingedSpace
      ((modulePullbackPushforwardAdjunction h.toLRSHom.toShHom).counit.app G)
      (𝟙 ((modulePullback h.toLRSHom.toShHom).obj H))
      ((opensMap h.toLRSHom.toShHom).op.obj W)
      (pullbackUnit h.toLRSHom.toShHom ((modulePushforward h.toLRSHom.toShHom).obj G) W x)
      (pullbackUnit h.toLRSHom.toShHom H W y)).trans ?_
  exact congrArg (Hom.app _ ((opensMap h.toLRSHom.toShHom).op.obj W))
    (congrArg (· ⊗ₜ pullbackUnit h.toLRSHom.toShHom H W y)
      (counit_pullbackUnit h.toLRSHom.toShHom G W x))

/-- A morphism `h_* G ⊗ H ⟶ h_*(G ⊗ h^* H)` that sends `x ⊗ y` to `x ⊗ h^* y` is that of the
projection formula. -/
lemma projectionFormulaMap_unique
    (θ : (((DCAG.SheafOfModules.Tensor.sheafTensor
          ⟨((S.toRingedSpace)).presheaf, ((S.toRingedSpace)).IsSheaf⟩).obj
          (((modulePushforward h.toLRSHom.toShHom).obj G))).obj (H)) ⟶
      (modulePushforward h.toLRSHom.toShHom).obj
        ((((DCAG.SheafOfModules.Tensor.sheafTensor
            ⟨((T.toRingedSpace)).presheaf, ((T.toRingedSpace)).IsSheaf⟩).obj (G)).obj
            (((modulePullback h.toLRSHom.toShHom).obj H)))))
    (hθ : ∀ (W : (Opens S.toRingedSpace.carrier)ᵒᵖ)
      (x : ((modulePushforward h.toLRSHom.toShHom).obj G).val.obj W) (y : H.val.obj W),
      Hom.app θ.val W
          (Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
              S.toRingedSpace.sheaf).unit.app
              (PresheafOfModules.tensorObj (O := (S.toRingedSpace).presheaf)
                (((modulePushforward h.toLRSHom.toShHom).obj G)).val (H).val)) W (x ⊗ₜ y)) =
        Hom.app ((DCAG.SheafOfModules.Tensor.sheafificationAdjunction
            T.toRingedSpace.sheaf).unit.app
            (PresheafOfModules.tensorObj (O := (T.toRingedSpace).presheaf)
              (G).val (((modulePullback h.toLRSHom.toShHom).obj H)).val))
          ((opensMap h.toLRSHom.toShHom).op.obj W)
          (x ⊗ₜ pullbackUnit h.toLRSHom.toShHom H W y)) :
    θ = projectionFormulaMap h G H :=
  DCAG.SheafOfModules.Tensor.sheafification_hom_ext (tensorObj_hom_ext fun W x y ↦
    (hθ W x y).trans (projectionFormulaMap_unit_tmul h G H W x y).symm)

/-! ### Invertibility of the projection-formula morphism is local on the base -/

/-- The morphism of the projection formula is an isomorphism if it is so over the members of an open
covering. -/
theorem isIso_projectionFormulaMap_of_isOpenCover {I : Type*} (V : I → S.Opens)
    (hV : IsOpenCover V)
    (hloc : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (V i).ι).map
      (projectionFormulaMap h G H))) :
    IsIso (projectionFormulaMap h G H) :=
  Scheme.Modules.isIso_of_isIso_restrict _ V hV hloc

/-- The morphism of the projection formula is an isomorphism if it is so over all affine open sets.
-/
theorem isIso_projectionFormulaMap_of_restrict_affineOpens
    (hloc : ∀ V : S.affineOpens, IsIso ((Scheme.Modules.restrictFunctor
      (V : S.Opens).ι).map (projectionFormulaMap h G H))) :
    IsIso (projectionFormulaMap h G H) :=
  isIso_projectionFormulaMap_of_isOpenCover h G H (fun V : S.affineOpens ↦ (V : S.Opens))
    S.isBasis_affineOpens.isOpenCover hloc

/-- The restriction of an affine morphism over an open set is affine. -/
instance isAffineHom_morphismRestrict {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffineHom f]
    (V : Y.Opens) : IsAffineHom (f ∣_ V) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_morphismRestrict f V).flip inferInstance

end DCAG.AlgebraicGeometry.ProjectionFormula

end
