/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormula/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: a part of the file; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.ProjectionFormula.Locality
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.BaseChange
public import SchemeTheory.CohomologyOfSchemes.ProjectionFormula.FiniteFree
public import SchemeTheory.Varieties.AffineClosedUnion.TwistedUnit

/-!
# The projection formula on an open of the target

Whether the restriction of the projection-formula map to an open of the target is invertible
depends only on the restriction of the module on the target.
-/
@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.RingedSpace
open DCAG.AlgebraicGeometry
open scoped CategoryTheory.Prod

namespace DCAG.AffineProjectionFormula

universe u

/-- **A component of a natural transformation is invertible exactly when a neighbouring one is**,
provided the two are joined by a morphism whose images under both functors are invertible. -/
theorem isIso_natTrans_app_iff_of_isIso_map {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (β : F ⟶ G) {H H' : C} (k : H ⟶ H')
    (hF : IsIso (F.map k)) (hG : IsIso (G.map k)) :
    IsIso (β.app H) ↔ IsIso (β.app H') := by
  constructor <;> intro h
  · have : IsIso (F.map k ≫ β.app H') := by rw [β.naturality]; infer_instance
    exact IsIso.of_isIso_comp_left (F.map k) _
  · have : IsIso (β.app H ≫ G.map k) := by rw [← β.naturality]; infer_instance
    exact IsIso.of_isIso_comp_right _ (G.map k)

/-- The free module `𝒪_X^{⊕ J}` of finite rank on a ringed space. -/
abbrev freeStructureModule (X : AlgebraicGeometry.RingedSpace.{u, u}) (J : Type) [Finite J] :
    SheafOfModules.{u} (structureRingSheaf X) :=
  ⨁ fun _ : J => structureModule X

/-- The restriction of a sheaf of modules on a scheme to an open, with its codomain declared at
the `DCAG.RingedSpace.structureRingSheaf` spelling rather than at
`AlgebraicGeometry.Scheme.Modules`. -/
abbrev openRestrictModule {X : Scheme.{u}} (V : X.Opens)
    (M : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    SheafOfModules.{u} (structureRingSheaf (V : Scheme.{u}).toRingedSpace) :=
  (Scheme.Modules.restrictFunctor V.ι).obj (show X.Modules from M)

/-- The restriction of a morphism of sheaves of modules on a scheme to an open, at the same
spelling. -/
abbrev openRestrictHom {X : Scheme.{u}} (V : X.Opens)
    {M N : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)} (φ : M ⟶ N) :
    openRestrictModule V M ⟶ openRestrictModule V N :=
  (Scheme.Modules.restrictFunctor V.ι).map
    (show (show X.Modules from M) ⟶ (show X.Modules from N) from φ)

/-- The direct image along the inclusion of an open of the restriction of a module to that open,
at the same spelling. -/
abbrev openRestrictPushforwardModule {X : Scheme.{u}} (V : X.Opens)
    (M : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    SheafOfModules.{u} (structureRingSheaf X.toRingedSpace) :=
  (Scheme.Modules.pushforward V.ι).obj (openRestrictModule V M)

/-- The unit of the restriction adjunction at an open, at the same spelling: the canonical
morphism from a module to the direct image of its restriction. -/
abbrev openRestrictUnit {X : Scheme.{u}} (V : X.Opens)
    (M : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    M ⟶ openRestrictPushforwardModule V M :=
  show _ ⟶ _ from
    (Scheme.Modules.restrictAdjunction V.ι).unit.app (show X.Modules from M)

/-- **Restriction to an open and inverse image along its inclusion carry the same morphisms to
isomorphisms.** -/
theorem isIso_openRestrictHom_iff {X : Scheme.{u}} (V : X.Opens)
    {M N : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)} (φ : M ⟶ N) :
    IsIso (openRestrictHom V φ) ↔
      IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map φ) :=
  ⟨fun h => isIso_functor_map_of_natIso
      (Scheme.Modules.restrictFunctorIsoPullback V.ι).symm _ h,
    fun h => isIso_functor_map_of_natIso
      (Scheme.Modules.restrictFunctorIsoPullback V.ι) _ h⟩

/-- **The unit of the restriction adjunction becomes invertible on the open it restricts to.** -/
theorem isIso_pullback_openRestrictUnit {X : Scheme.{u}} (V : X.Opens)
    (M : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)) :
    IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map (openRestrictUnit V M)) :=
  (isIso_openRestrictHom_iff V (openRestrictUnit V M)).mp
    (isIso_map_unit_of_isIso_counit (Scheme.Modules.restrictAdjunction V.ι)
      (show X.Modules from M) inferInstance)

/-- A morphism is inverted by `F` if it is inverted by `G` and a natural transformation `F ⟶ G` is
invertible at both ends. -/
private theorem isIso_map_of_isIso_natTrans_app {C D : Type*} [Category C] [Category D]
    {F G : C ⥤ D} (β : F ⟶ G) {H H' : C} (k : H ⟶ H') [IsIso (β.app H)] [IsIso (β.app H')]
    (hG : IsIso (G.map k)) : IsIso (F.map k) := by
  have : IsIso (F.map k ≫ β.app H') := by rw [β.naturality]; infer_instance
  exact IsIso.of_isIso_comp_right _ (β.app H')

/-- If the inverse image `j^*k` of a morphism of modules is invertible, then so is
`j^*(A ⊗ k)`. -/
theorem isIso_pullback_tensorSheaf_map {V X : AlgebraicGeometry.RingedSpace.{u, u}} (j : V ⟶ X)
    (A : SheafOfModules.{u} (structureRingSheaf X))
    {H H' : SheafOfModules.{u} (structureRingSheaf X)} (k : H ⟶ H')
    (hk : IsIso ((pullbackFunctor j).map k)) :
    IsIso ((pullbackFunctor j).map ((Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩)).map (𝟙 A ×ₘ k))) := by
  have hc₁ : IsIso ((comparisonNatTrans j).app (A, H)) := comparisonNatTrans_app_isIso j _
  have hc₂ : IsIso ((comparisonNatTrans j).app (A, H')) := comparisonNatTrans_app_isIso j _
  have e : ((pullbackFunctor j).prod (pullbackFunctor j)).map (𝟙 A ×ₘ k) =
      (𝟙 ((pullbackFunctor j).obj A) ×ₘ (pullbackFunctor j).map k) :=
    Prod.ext (CategoryTheory.Functor.map_id _ _) rfl
  have hpair : IsIso (((pullbackFunctor j).prod (pullbackFunctor j)).map (𝟙 A ×ₘ k)) := by
    rw [e]
    exact ((Iso.refl ((pullbackFunctor j).obj A)).prod (@asIso _ _ _ _ _ hk)).isIso_hom
  have hright : IsIso ((((pullbackFunctor j).prod (pullbackFunctor j)) ⋙ (Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨V.presheaf, V.IsSheaf⟩))).map (𝟙 A ×ₘ k)) :=
    @Functor.map_isIso _ _ _ _ _ _ (Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨V.presheaf, V.IsSheaf⟩)) _ hpair
  exact isIso_map_of_isIso_natTrans_app (comparisonNatTrans j) (𝟙 A ×ₘ k) hright

/-- If the inverse image of `m` to `f ⁻¹ᵁ V` is invertible, then so is the inverse image to `V`
of `f_* m`. -/
theorem isIso_pullback_pushforward_map {Z X : Scheme.{u}} (f : Z ⟶ X) (V : X.Opens)
    {M N : Z.Modules} (m : M ⟶ N)
    (hm : IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map m)) :
    IsIso ((Scheme.Modules.pullback V.ι).map ((Scheme.Modules.pushforward f).map m)) := by
  have hr : IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι ⋙
      Scheme.Modules.pushforward (f ∣_ V)).map m) :=
    Functor.map_isIso (Scheme.Modules.pushforward (f ∣_ V)) _
  have hb₁ := AffineBaseChange.isIso_baseChangeNatTrans_restrictSquare f V M
  have hb₂ := AffineBaseChange.isIso_baseChangeNatTrans_restrictSquare f V N
  exact isIso_map_of_isIso_natTrans_app
    (AffinePushforward.baseChangeNatTrans (AffineBaseChange.restrictSquare f V)) m hr

/-- **The two ways of pulling back around the restriction square agree**: restricting to
`f ⁻¹ᵁ V` an inverse image along `f` is the inverse image along `f ∣_ V` of a restriction to `V`.
-/
def pullbackRestrictSquareIso {Z X : Scheme.{u}} (f : Z ⟶ X) (V : X.Opens) :
    Scheme.Modules.pullback f ⋙ Scheme.Modules.pullback (f ⁻¹ᵁ V).ι ≅
      Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback (f ∣_ V) :=
  Scheme.Modules.pullbackComp (f ⁻¹ᵁ V).ι f ≪≫
    Scheme.Modules.pullbackCongr (AffineBaseChange.restrictSquare f V) ≪≫
    (Scheme.Modules.pullbackComp (f ∣_ V) V.ι).symm

/-- If the inverse image of `k` to `V` is invertible, then so is the inverse image to `f ⁻¹ᵁ V`
of `f^* k`. -/
theorem isIso_pullback_pullback_map {Z X : Scheme.{u}} (f : Z ⟶ X) (V : X.Opens)
    {H H' : X.Modules} (k : H ⟶ H')
    (hk : IsIso ((Scheme.Modules.pullback V.ι).map k)) :
    IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map ((Scheme.Modules.pullback f).map k)) := by
  have hr : IsIso ((Scheme.Modules.pullback V.ι ⋙ Scheme.Modules.pullback (f ∣_ V)).map k) :=
    Functor.map_isIso (Scheme.Modules.pullback (f ∣_ V)) _
  exact isIso_functor_map_of_natIso (pullbackRestrictSquareIso f V) k hr

section Functors

variable {Z X : Scheme.{u}} (f : Z ⟶ X) (V : X.Opens)
  (G : SheafOfModules.{u} (structureRingSheaf Z.toRingedSpace))

/-- The source functor `ℋ ↦ f_*𝒢 ⊗ ℋ` of the projection formula, followed by restriction to an
open of the target, carries a morphism restricting to an isomorphism to an isomorphism. -/
theorem isIso_pullback_tensorPushforward_map
    {H H' : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)} (k : H ⟶ H')
    (hk : IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map k)) :
    IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map
      ((tensorPushforwardFunctor f.toLRSHom.toShHom G).map k)) :=
  isIso_pullback_tensorSheaf_map V.ι.toLRSHom.toShHom
    ((pushforwardFunctor f.toLRSHom.toShHom).obj G) k hk

/-- The target functor `ℋ ↦ f_*(𝒢 ⊗ f^*ℋ)` of the projection formula, followed by restriction to
an open of the target, carries a morphism restricting to an isomorphism to an isomorphism. -/
theorem isIso_pullback_pushforwardTensorPullback_map
    {H H' : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)} (k : H ⟶ H')
    (hk : IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map k)) :
    IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map
      ((pushforwardTensorPullbackFunctor f.toLRSHom.toShHom G).map k)) := by
  have hd : IsIso ((Scheme.Modules.pullback (f ⁻¹ᵁ V).ι).map
      ((Scheme.Modules.pullback f).map k)) :=
    isIso_pullback_pullback_map f V k hk
  have hB := isIso_pullback_tensorSheaf_map (f ⁻¹ᵁ V).ι.toLRSHom.toShHom G
    ((pullbackFunctor f.toLRSHom.toShHom).map k) hd
  exact isIso_pullback_pushforward_map f V _ hB

/-- **Invertibility of the restricted projection-formula map is transported along any morphism of
modules on the target whose own restriction is invertible.** -/
theorem isIso_pullback_projectionFormulaMap_congr
    {H H' : SheafOfModules.{u} (structureRingSheaf X.toRingedSpace)} (k : H ⟶ H')
    (hk : IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map k)) :
    IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map
        (projectionFormulaMap f.toLRSHom.toShHom G H)) ↔
      IsIso ((pullbackFunctor V.ι.toLRSHom.toShHom).map
        (projectionFormulaMap f.toLRSHom.toShHom G H')) :=
  isIso_natTrans_app_iff_of_isIso_map
    (CategoryTheory.Functor.whiskerRight (projectionFormulaNatTrans f.toLRSHom.toShHom G)
      (pullbackFunctor V.ι.toLRSHom.toShHom)) k
    (isIso_pullback_tensorPushforward_map f V G k hk)
    (isIso_pullback_pushforwardTensorPullback_map f V G k hk)

end Functors

end DCAG.AffineProjectionFormula

end
