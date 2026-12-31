/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineQcohRestriction/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.Restriction
public import SchemeTheory.MorphismsOfSchemes.RestrictionExact.MateFree

/-!
# The left adjoint of a direct image and restriction to an open

Let `f : X ⟶ S` be a morphism of schemes, `V` an open of `S` and `U = f⁻¹V`. The left adjoint `𝒢 ↦
f^*𝒢 ⊗_{f^* f_* 𝒪_X} 𝒪_X` of the direct image from `𝒪_X`-modules to `f_* 𝒪_X`-modules commutes with
restriction to `V`.

## Main definitions

* `DCAG.AlgebraicGeometry.AffineQcohRestriction.restrictCompareRing`: the isomorphism from `(f|_U)_*
  𝒪_U` to the restriction of `f_* 𝒪_X` to `V`.
* `DCAG.AlgebraicGeometry.AffineQcohRestriction.rightSquare`: the direct images along `U ⟶ V ⟶ S`
  and `U ⟶ X ⟶ S` agree.
* `DCAG.AlgebraicGeometry.AffineQcohRestriction.leftSquare`: the left adjoint commutes with
  restriction.

## References

* [Stacks Project, Tag 01SB](https://stacks.math.columbia.edu/tag/01SB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG

/-! ### Composites of a functor out of a thin category -/

namespace CategoryTheory

/-- A functor on a thin category sends any two composites with the same ends to the same morphism.
-/
theorem map_comp_eq_map_comp {C : Type*} {D : Type*} [Category C] [Category D]
    [Quiver.IsThin C] (P : C ⥤ D) {a b c d : C} (g₁ : a ⟶ b) (g₂ : b ⟶ d) (g₃ : a ⟶ c)
    (g₄ : c ⟶ d) : P.map g₁ ≫ P.map g₂ = P.map g₃ ≫ P.map g₄ := by
  rw [← P.map_comp, ← P.map_comp]
  exact congrArg P.map (Subsingleton.elim _ _)

/-- A functor on a thin category sends a morphism to the composite of the images of any
factorization. -/
theorem map_eq_map_comp {C : Type*} {D : Type*} [Category C] [Category D]
    [Quiver.IsThin C] (P : C ⥤ D) {a c d : C} (g₁ : a ⟶ d) (g₃ : a ⟶ c) (g₄ : c ⟶ d) :
    P.map g₁ = P.map g₃ ≫ P.map g₄ := by
  simpa using map_comp_eq_map_comp P g₁ (𝟙 d) g₃ g₄

/-- For a functor on a thin category, the composite of two images is the image of any morphism with
the same ends, up to identities. -/
theorem map_comp_id_comp_eq {C : Type*} {D : Type*} [Category C] [Category D]
    [Quiver.IsThin C] (P : C ⥤ D) {a b c : C} (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₃ : a ⟶ c) :
    (P.map g₁ ≫ 𝟙 (P.obj b)) ≫ P.map g₂ = 𝟙 (P.obj a) ≫ P.map g₃ := by
  rw [Category.comp_id, Category.id_comp]
  exact (map_eq_map_comp P g₃ g₁ g₂).symm

/-- For a functor on a thin category, the composite of the images of three morphisms that return to
their source is the identity. -/
theorem map_comp_comp_eq_id {C : Type*} {D : Type*} [Category C] [Category D]
    [Quiver.IsThin C] (P : C ⥤ D) {a b c : C} (g₁ : a ⟶ b) (g₂ : b ⟶ c) (g₃ : c ⟶ a) :
    P.map g₁ ≫ P.map g₂ ≫ P.map g₃ = 𝟙 (P.obj a) := by
  simpa using (map_eq_map_comp P (𝟙 a) g₁ (g₂ ≫ g₃)).symm

/-- In a full subcategory of a functor category, the components of `eqToHom h` are `eqToHom` of the
values. -/
theorem fullSubcategory_eqToHom_hom_app {C : Type*} {D : Type*} [Category C] [Category D]
    {P : ObjectProperty (C ⥤ D)} {A B : P.FullSubcategory} (h : A = B) (W : C) :
    (eqToHom h).hom.app W = (eqToHom (congrArg ObjectProperty.FullSubcategory.obj h)).app W := by
  subst h
  rfl

/-- For equal functors `H₁` and `H₂`, the components of `eqToHom` between their composites with `P`
are the images under `P` of `eqToHom`. -/
theorem eqToHom_op_comp_app {C : Type*} {D : Type*} {E : Type*} [Category C] [Category D]
    [Category E] {H₁ H₂ : C ⥤ D} (P : Dᵒᵖ ⥤ E) (hH : H₁ = H₂) (W : Cᵒᵖ) :
    (eqToHom (congrArg (fun H : C ⥤ D ↦ H.op ⋙ P) hH)).app W =
      P.map (eqToHom (congrArg (fun H : C ⥤ D ↦ H.obj W.unop) hH).symm).op := by
  subst hH
  exact (P.map_id _).symm

end CategoryTheory

namespace AlgebraicGeometry.AffineQcohRestriction

open DCAG.AlgebraicGeometry.AffineQcohPushforward

attribute [local instance] Topology.IsOpenEmbedding.functor_isContinuous

variable {X S : Scheme.{u}} (f : X ⟶ S) (V : S.Opens)

/-! ### Restriction to `V`, over the sheaf of rings `(f|_U)_* 𝒪_U` -/

/-- The sheaf of rings `(f|_U)_* 𝒪_U` on `V`, for `U = f⁻¹V`. -/
abbrev resPushforwardRing :
    Sheaf (Opens.grothendieckTopology (V : S.Opens)) RingCat.{u} :=
  pushforwardRing (resPreimage f V).base (f ⁻¹ᵁ V).toScheme.ringCatSheaf

/-- The morphism from `(f|_U)_* 𝒪_U` to the restriction of `f_* 𝒪_X` to `V`. Over an open `W` of `V`
both have the sections of `𝒪_X` over `f⁻¹W`. -/
def restrictCompareRing :
    resPushforwardRing f V ⟶ ((opensImageFunctor V).sheafPushforwardContinuous RingCat.{u}
      (Opens.grothendieckTopology (V : S.Opens)) (Opens.grothendieckTopology S)).obj
      (pushforwardRing f.base X.ringCatSheaf) :=
  ⟨{ app W := X.ringCatSheaf.obj.map
       (eqToHom (preimage_image_eq_image_resLE_preimage f V W.unop)).op
     naturality _ _ _ :=
       DCAG.CategoryTheory.map_comp_eq_map_comp X.ringCatSheaf.obj _ _ _ _ }⟩

/-- The restriction morphism from `f_* 𝒪_X` to the direct image of `(f|_U)_* 𝒪_U` along the
inclusion of `V`. -/
def toResPushforwardRing :
    pushforwardRing f.base X.ringCatSheaf ⟶
      ((Opens.map V.ι.base).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology S)
        (Opens.grothendieckTopology (V : S.Opens))).obj (resPushforwardRing f V) :=
  ⟨{ app W := X.ringCatSheaf.obj.map (homOfLE
       ((preimage_image_eq_image_resLE_preimage f V (V.ι ⁻¹ᵁ W.unop)).symm.trans_le
         ((Opens.map f.base).monotone
           (leOfHom (V.ι.isOpenEmbedding.isOpenMap.adjunction.counit.app W.unop))))).op
     naturality _ _ _ :=
       DCAG.CategoryTheory.map_comp_eq_map_comp X.ringCatSheaf.obj _ _ _ _ }⟩

/-- The morphism `restrictCompareRing f V` is `eqToHom` of the equality of the two sheaves of rings.
-/
theorem restrictCompareRing_eq_eqToHom :
    restrictCompareRing f V = eqToHom (restrictPushforwardRing_eq f V).symm := by
  ext : 2
  funext W
  exact ((DCAG.CategoryTheory.fullSubcategory_eqToHom_hom_app _ W).trans
    (DCAG.CategoryTheory.eqToHom_op_comp_app X.ringCatSheaf.obj
      (restrictOpensFunctor_comp_eq f V).symm W)).symm

/-- Restriction to `V`, from `f_* 𝒪_X`-modules to `(f|_U)_* 𝒪_U`-modules, is left adjoint to the
direct image along the inclusion of `V`. -/
def restrictCompareAdjunction :
    SheafOfModules.pushforward.{u} (restrictCompareRing f V) ⊣
      SheafOfModules.pushforward.{u} (toResPushforwardRing f V) := by
  refine SheafOfModules.pushforwardPushforwardAdj
    (by exact V.ι.isOpenEmbedding.isOpenMap.adjunction) (restrictCompareRing f V)
    (toResPushforwardRing f V) ?_ ?_
  · refine CategoryTheory.NatTrans.ext (funext fun _ ↦ ?_)
    exact DCAG.CategoryTheory.map_eq_map_comp X.ringCatSheaf.obj _ _ _
  · refine CategoryTheory.NatTrans.ext (funext fun _ ↦ ?_)
    exact DCAG.CategoryTheory.map_comp_comp_eq_id X.ringCatSheaf.obj _ _ _

/-! ### The square of direct images -/

/-- The two functors of preimages from opens of `S` to opens of `U`, through `V` and through `X`,
are equal. -/
theorem opensMapComp_eq :
    Opens.map V.ι.base ⋙ Opens.map (resPreimage f V).base =
      Opens.map f.base ⋙ Opens.map (f ⁻¹ᵁ V).ι.base :=
  CategoryTheory.Functor.ext (fun W ↦ by
      change (resPreimage f V) ⁻¹ᵁ (V.ι ⁻¹ᵁ W) = (f ⁻¹ᵁ V).ι ⁻¹ᵁ (f ⁻¹ᵁ W)
      rw [← Scheme.Hom.comp_preimage, ← Scheme.Hom.comp_preimage, Scheme.Hom.resLE_comp_ι])
    fun _ _ _ ↦ Subsingleton.elim _ _

/-- The direct image along `f|_U` followed by that along the inclusion of `V` is the direct image
along the inclusion of `U` followed by that along `f`. -/
def rightSquare :
    pushforwardModules.{u} (resPreimage f V).base (f ⁻¹ᵁ V).toScheme.ringCatSheaf ⋙
        SheafOfModules.pushforward.{u} (toResPushforwardRing f V) ≅
      SheafOfModules.pushforward.{u} (toPushforwardRestrictRing (f ⁻¹ᵁ V) X.ringCatSheaf) ⋙
        pushforwardModules.{u} f.base X.ringCatSheaf := by
  refine SheafOfModules.pushforwardComp (toResPushforwardRing f V) (𝟙 _) ≪≫ ?_ ≪≫
    (SheafOfModules.pushforwardComp (AffineQcohEquivalence.idPushforwardRing f)
      (toPushforwardRestrictRing (f ⁻¹ᵁ V) X.ringCatSheaf)).symm
  refine SheafOfModules.pushforwardCongr₂ _ (eqToIso (opensMapComp_eq f V).symm) ?_
  ext : 2
  funext _
  exact DCAG.CategoryTheory.map_comp_id_comp_eq X.ringCatSheaf.obj _ _ _

/-! ### The comparison square for the left adjoints -/

/-- The left adjoint of the direct image commutes with restriction: on `f_* 𝒪_X`-modules,
restriction to `V` followed by the left adjoint for `f|_U` is the left adjoint for `f` followed by
restriction to `U`. -/
def leftSquare :
    SheafOfModules.pushforward.{u} (restrictCompareRing f V) ⋙
        AffineQcohEquivalence.pullbackModules (resPreimage f V) ≅
      AffineQcohEquivalence.pullbackModules f ⋙ restrictOver (f ⁻¹ᵁ V) X.ringCatSheaf :=
  DCAG.CategoryTheory.leftAdjointsCommOfRightAdjointsComm
    (AffineQcohEquivalence.pullbackPushforwardAdjunction (resPreimage f V))
    (restrictCompareAdjunction f V)
    (restrictOverAdjunction (f ⁻¹ᵁ V) X.ringCatSheaf)
    (AffineQcohEquivalence.pullbackPushforwardAdjunction f)
    (rightSquare f V)

end AlgebraicGeometry.AffineQcohRestriction

end DCAG
