/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/QcohRestrictEquiv/PushforwardRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.BeckChevalley
public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality
public import SchemeTheory.MorphismsOfSchemes.AffineQcohRestriction.Basic

/-!
# The unit and the counit are local on the target

Let `f : X ⟶ S` be a morphism of schemes. The direct image from `𝒪_X`-modules to `f_* 𝒪_X`-modules
commutes with restriction to an open `V` of `S`. So the unit and the counit of its adjunction are
isomorphisms if they are over the members of an open cover of `S`.

## Main definitions

* `DCAG.AlgebraicGeometry.QcohRestrictEquiv.pushRestrict`: the morphism from the restriction of the
  direct image to the direct image of the restriction.

## Main results

* `DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_pushRestrict`: it is an isomorphism.
* `DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_unit_of_isIso_unit_affineOpens`,
  `DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_counit_of_isIso_counit_affineOpens`: the unit and
  the counit are isomorphisms if they are over the affine opens of `S`.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG

namespace CategoryTheory

/-- A functor on a thin category sends the composite of three morphisms and any morphism with the
same ends to the same map. -/
theorem map_map_map_apply {C : Type*} [Category C] [Quiver.IsThin C]
    (P : C ⥤ AddCommGrpCat.{u}) {a b c d : C} (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₃ : c ⟶ d)
    (g : a ⟶ d) (y : P.obj a) : P.map g₃ (P.map g₂ (P.map g₁ y)) = P.map g y := by
  have h : P.map g₁ ≫ P.map g₂ ≫ P.map g₃ = P.map g := by
    rw [← P.map_comp, ← P.map_comp]
    exact congrArg P.map (Subsingleton.elim _ _)
  exact congr($h y)

end CategoryTheory

namespace AlgebraicGeometry.QcohRestrictEquiv

open DCAG.AlgebraicGeometry.AffineQcohPushforward
open DCAG.AlgebraicGeometry.AffineQcohRestriction

attribute [local instance] Topology.IsOpenEmbedding.functor_isContinuous

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-- The morphism from the restriction to `V` of the direct image along `f` to the direct image along
`f|_U` of the restriction to `U = f⁻¹V`. -/
def pushRestrict : CategoryTheory.TwoSquare
    (pushforwardModules.{u} f.base X.ringCatSheaf)
    (restrictOver (f ⁻¹ᵁ V) X.ringCatSheaf)
    (SheafOfModules.pushforward.{u} (restrictCompareRing f V))
    (pushforwardModules.{u} (resPreimage f V).base (f ⁻¹ᵁ V).toScheme.ringCatSheaf) :=
  CategoryTheory.Adjunction.beckChevalley (restrictCompareAdjunction f V)
    (restrictOverAdjunction (f ⁻¹ᵁ V) X.ringCatSheaf) (rightSquare f V)

/-- The morphism `pushRestrict f V` is the composite of a unit, the isomorphism `rightSquare f V`
and a counit. -/
theorem pushRestrict_app (M : SheafOfModules.{u} X.ringCatSheaf) :
    (pushRestrict f V).app M =
      (SheafOfModules.pushforward.{u} (restrictCompareRing f V)).map
          ((pushforwardModules.{u} f.base X.ringCatSheaf).map
            ((restrictOverAdjunction (f ⁻¹ᵁ V) X.ringCatSheaf).unit.app M)) ≫
        (SheafOfModules.pushforward.{u} (restrictCompareRing f V)).map
            ((rightSquare f V).inv.app
              ((restrictOver (f ⁻¹ᵁ V) X.ringCatSheaf).obj M)) ≫
          (restrictCompareAdjunction f V).counit.app _ :=
  CategoryTheory.Adjunction.beckChevalley_app _ _ _ M

/-- Over an open `W` of `V`, the morphism `pushRestrict f V` is the identification of the sections
of `M` over two equal opens of `X`. -/
theorem pushRestrict_app_val_app (M : SheafOfModules.{u} X.ringCatSheaf)
    (W : (Opens (V : S.Opens))ᵒᵖ) (x) :
    ((pushRestrict f V).app M).val.app W x =
      M.val.presheaf.map
        (eqToHom (congrArg op (preimage_image_eq_image_resLE_preimage f V W.unop))) x := by
  rw [pushRestrict_app]
  exact DCAG.CategoryTheory.map_map_map_apply M.val.presheaf _ _ _ _ x

/-- The morphism `pushRestrict f V` is an isomorphism on sections. -/
instance isIso_pushRestrict_app_val_app (M : SheafOfModules.{u} X.ringCatSheaf)
    (W : (Opens (V : S.Opens))ᵒᵖ) : IsIso (((pushRestrict f V).app M).val.app W) := by
  have hiso : IsIso (M.val.presheaf.map
      (eqToHom (congrArg op (preimage_image_eq_image_resLE_preimage f V W.unop)))) :=
    inferInstance
  rw [ConcreteCategory.isIso_iff_bijective]
  have hfun : ⇑(((pushRestrict f V).app M).val.app W) =
      ⇑(M.val.presheaf.map
        (eqToHom (congrArg op (preimage_image_eq_image_resLE_preimage f V W.unop)))) :=
    funext (pushRestrict_app_val_app f V M W)
  rw [hfun]
  exact ConcreteCategory.bijective_of_isIso _

/-- The morphism `pushRestrict f V` is an isomorphism at each module. -/
instance isIso_pushRestrict_app (M : SheafOfModules.{u} X.ringCatSheaf) :
    IsIso ((pushRestrict f V).app M) :=
  isIso_of_isIso_val_app _ fun _ ↦ isIso_pushRestrict_app_val_app f V M _

/-- The direct image commutes with restriction to an open of the target. -/
instance isIso_pushRestrict : IsIso (pushRestrict f V) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun _ ↦ isIso_pushRestrict_app f V _

/-! ### Transport of the unit and the counit to an open of the base -/

/-- The restriction to `V` of the unit at `𝒢` is an isomorphism if and only if the unit for `f|_U`
at the restriction of `𝒢` is. -/
theorem isIso_restrict_unit_iff
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)) :
    IsIso ((SheafOfModules.pushforward.{u} (restrictCompareRing f V)).map
        ((AffineQcohEquivalence.pullbackPushforwardAdjunction f).unit.app G)) ↔
      IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction (resPreimage f V)).unit.app
        ((SheafOfModules.pushforward.{u} (restrictCompareRing f V)).obj G)) :=
  CategoryTheory.Adjunction.isIso_map_unit_iff
    (AffineQcohEquivalence.pullbackPushforwardAdjunction (resPreimage f V))
    (restrictCompareAdjunction f V) (restrictOverAdjunction (f ⁻¹ᵁ V) X.ringCatSheaf)
    (AffineQcohEquivalence.pullbackPushforwardAdjunction f) (rightSquare f V) G
    (isIso_pushRestrict_app f V _)

/-- The restriction to `U = f⁻¹V` of the counit at `ℳ` is an isomorphism if and only if the counit
for `f|_U` at the restriction of `ℳ` is. -/
theorem isIso_restrict_counit_iff (M : SheafOfModules.{u} X.ringCatSheaf) :
    IsIso ((restrictOver (f ⁻¹ᵁ V) X.ringCatSheaf).map
        ((AffineQcohEquivalence.pullbackPushforwardAdjunction f).counit.app M)) ↔
      IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction (resPreimage f V)).counit.app
        ((restrictOver (f ⁻¹ᵁ V) X.ringCatSheaf).obj M)) :=
  CategoryTheory.Adjunction.isIso_map_counit_iff
    (AffineQcohEquivalence.pullbackPushforwardAdjunction (resPreimage f V))
    (restrictCompareAdjunction f V) (restrictOverAdjunction (f ⁻¹ᵁ V) X.ringCatSheaf)
    (AffineQcohEquivalence.pullbackPushforwardAdjunction f) (rightSquare f V) M
    (isIso_pushRestrict_app f V M)

/-! ### The unit and the counit are local on the base -/

/-- The preimage of an open cover is an open cover. -/
theorem isOpenCover_preimage {ι : Type*} {U : ι → S.Opens} (hU : IsOpenCover U) :
    IsOpenCover fun i ↦ f ⁻¹ᵁ U i :=
  hU.comap (TopCat.Hom.hom f.base)

/-- A morphism of `f_* 𝒪_X`-modules is an isomorphism if its restrictions to the members of an open
cover of `S` are. -/
theorem isIso_of_isIso_pushRestrictRing
    {M N : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf)} (φ : M ⟶ N)
    {ι : Type*} (U : ι → S.Opens) (hU : IsOpenCover U)
    (h : ∀ i, IsIso ((SheafOfModules.pushforward.{u} (restrictCompareRing f (U i))).map φ)) :
    IsIso φ := by
  refine isIso_of_coversTop ((Opens.coversTop_iff _ U).mpr hU) φ fun i W g ↦ ?_
  refine isIso_val_app_congr φ (congrArg op (image_preimage_of_le (leOfHom g))) ?_
  exact isIso_val_app_of_isIso_pushforward (restrictCompareRing f (U i)) φ (h i)
    (op ((U i).ι ⁻¹ᵁ W))

/-- The unit is an isomorphism at `𝒢` if it is one over the members of an open cover of `S`. -/
theorem isIso_unit_of_isIso_unit_resPreimage
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))
    {ι : Type*} (U : ι → S.Opens) (hU : IsOpenCover U)
    (h : ∀ i, IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction
      (resPreimage f (U i))).unit.app
      ((SheafOfModules.pushforward.{u} (restrictCompareRing f (U i))).obj G))) :
    IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction f).unit.app G) :=
  isIso_of_isIso_pushRestrictRing f _ U hU fun i ↦
    (isIso_restrict_unit_iff f (U i) G).mpr (h i)

/-- The counit is an isomorphism at `ℳ` if it is one over the members of an open cover of `S`. -/
theorem isIso_counit_of_isIso_counit_resPreimage (M : SheafOfModules.{u} X.ringCatSheaf)
    {ι : Type*} (U : ι → S.Opens) (hU : IsOpenCover U)
    (h : ∀ i, IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction
      (resPreimage f (U i))).counit.app ((restrictOver (f ⁻¹ᵁ U i) X.ringCatSheaf).obj M))) :
    IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction f).counit.app M) :=
  isIso_of_isIso_restrictOver _ (fun i ↦ f ⁻¹ᵁ U i) (isOpenCover_preimage f hU) fun i ↦
    (isIso_restrict_counit_iff f (U i) M).mpr (h i)

/-! ### Reduction to the affine opens of the base -/

/-- The unit is an isomorphism at `𝒢` if it is one over the affine opens of `S`. -/
theorem isIso_unit_of_isIso_unit_affineOpens
    (G : SheafOfModules.{u} (pushforwardRing f.base X.ringCatSheaf))
    (h : ∀ U : S.affineOpens, IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction
      (resPreimage f (U : S.Opens))).unit.app
      ((SheafOfModules.pushforward.{u} (restrictCompareRing f (U : S.Opens))).obj G))) :
    IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction f).unit.app G) :=
  isIso_unit_of_isIso_unit_resPreimage f G (fun U : S.affineOpens ↦ (U : S.Opens))
    (IsOpenCover.mk (iSup_affineOpens_eq_top S)) h

/-- The counit is an isomorphism at `ℳ` if it is one over the affine opens of `S`. -/
theorem isIso_counit_of_isIso_counit_affineOpens (M : SheafOfModules.{u} X.ringCatSheaf)
    (h : ∀ U : S.affineOpens, IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction
      (resPreimage f (U : S.Opens))).counit.app
      ((restrictOver (f ⁻¹ᵁ (U : S.Opens)) X.ringCatSheaf).obj M))) :
    IsIso ((AffineQcohEquivalence.pullbackPushforwardAdjunction f).counit.app M) :=
  isIso_counit_of_isIso_counit_resPreimage f M (fun U : S.affineOpens ↦ (U : S.Opens))
    (IsOpenCover.mk (iSup_affineOpens_eq_top S)) h

end AlgebraicGeometry.QcohRestrictEquiv

end DCAG
