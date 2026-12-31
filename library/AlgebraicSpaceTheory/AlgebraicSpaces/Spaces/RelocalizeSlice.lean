/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeSlice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.Perfect.CohomologyBaseChangeChartReduction
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperRepresentableDirectImageCoherence
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePushforwardFiniteType
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.CoproductSummands
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ProperSupport
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelocalizedSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineChartBaseChangePresieve
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationArrowIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelocalizeModulesFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelocalizeProperSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.ModulePullbackFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRepresentability
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelocalizeSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import Preliminaries.Categories.Functor.ConjugateHom
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModulesId
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.TopologiesOnSchemes.Fppf.Sheafification

/-!
# Algebraic spaces over a scheme of the site

Let `g : T ⟶ S` be a morphism of the site.  An algebraic space `X` over `S` with a morphism
`f : X ⟶ h_T` is an algebraic space `X_T` over `T`.  This identification respects finite
presentation of `f`, and finite presentation, flatness and proper support of modules.

## Main definitions

* `Space.relocalizeBaseHom`: the isomorphism of `h_T` over `T`, taken over `S`, with `h_T` over `S`.

## Main results

* `Space.exists_relocalizeSpace_iso`: the algebraic space `X_T`.
* `Space.isFinitePresentation_iff_of_relocalizeSpace_iso`
* `Space.coefficientConditions_iff_of_relocalizeSpace_iso`: the conditions on modules.

## References

* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

section RelocalizeBase

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS)

/-- The structure morphism `Λ h_T ⟶ h_T` over `S`. -/
def relocalizeBaseHom :
    relocalizeSpace B hT hS g (schemeSpace (Over.mk (𝟙 (B.obj hT)))) ⟶ schemeSpace (Over.mk g) :=
  ObjectProperty.homMk (OverShriek.viewStructureMap g (yoneda.obj (Over.mk (𝟙 (B.obj hT)))))

/-- The structure morphism `Λ h_T ⟶ h_T` is an isomorphism. -/
instance : IsIso (relocalizeBaseHom B hT hS g) := by
  have (W : (BigFppfOver B S hS)ᵒᵖ) : IsIso ((OverShriek.viewStructureMap g
      (yoneda.obj (Over.mk (𝟙 (B.obj hT))))).app W) := by
    rw [isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ ?_, fun α ↦ ?_⟩
    · obtain ⟨⟨ψ, t⟩, hψ⟩ := x
      obtain ⟨⟨ψ', t'⟩, hψ'⟩ := y
      obtain rfl : ψ = ψ' := congrArg CommaMorphism.left hxy
      obtain rfl : t = t' := (OverShriek.subsingleton_yoneda_obj_mkId _).elim _ _
      rfl
    · exact ⟨⟨⟨α.left, Over.homMk α.left (Category.comp_id _)⟩, Over.w α⟩,
        Over.OverMorphism.ext rfl⟩
  have : IsIso ((ObjectProperty.ι _).map (relocalizeBaseHom B hT hS g)) :=
    NatIso.isIso_of_isIso_app (OverShriek.viewStructureMap g (yoneda.obj (Over.mk (𝟙 (B.obj hT)))))
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

variable {X : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B T hT X)

/-- The structure morphism of `Λ X` is `Λ` of that of `X`. -/
theorem relocalizeHom_comp_relocalizeBaseHom
    (f : (⟨X, hX⟩ : AlgebraicSpaces B T hT) ⟶ schemeSpace (Over.mk (𝟙 (B.obj hT)))) :
    (relocalizeHom B hT hS g f ≫ relocalizeBaseHom B hT hS g).hom =
      OverShriek.viewStructureMap g X := by
  ext W x
  rfl

end RelocalizeBase

/-- The structure morphism of `Λ` of a restriction is the first projection of the product. -/
theorem OverShriek.relocalizeRestrictIsoProduct_hom_fst {C : Type*} [Category.{u} C] {U V : C}
    (f : V ⟶ U) (F : (Over U)ᵒᵖ ⥤ Type u) :
    (OverShriek.relocalizeRestrictIsoProduct f F).hom ≫ prod.fst =
      OverShriek.viewStructureMap f ((OverShriek.relocalizeRestrict f).obj F) :=
  (Category.assoc _ _ _).trans <|
    (congrArg _ (FunctorToTypes.binaryProductIso_inv_comp_fst _ _)).trans (by ext W x; rfl)

/-- The morphism `Λ α` commutes with the structure morphisms. -/
theorem OverShriek.relocalize_map_viewStructureMap {C : Type*} [Category.{u} C] {U V : C}
    (f : V ⟶ U) {F G : (Over V)ᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    (OverShriek.relocalizePresheafFunctor f).map α ≫ OverShriek.viewStructureMap f G =
      OverShriek.viewStructureMap f F := by
  ext W x
  rfl

section Slice

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS)

/-- The structure morphism of an algebraic space over `T`. -/
abbrev toFinalHom (X : AlgebraicSpaces B T hT) : X ⟶ schemeSpace (Over.mk (𝟙 (B.obj hT))) :=
  ObjectProperty.homMk (OverShriek.toYonedaMkId X.1)

/-- An algebraic space over `S` with a morphism `f` to `h_T` is `Λ X_T` for an algebraic space `X_T`
over `T`, and `f` is its structure morphism. -/
theorem exists_relocalizeSpace_iso (X : AlgebraicSpaces B S hS) (f : X ⟶ schemeSpace (Over.mk g)) :
    ∃ (XT : AlgebraicSpaces B T hT) (e : relocalizeSpace B hT hS g XT ≅ X),
      e.hom ≫ f = relocalizeHom B hT hS g (toFinalHom B hT XT) ≫ relocalizeBaseHom B hT hS g := by
  obtain ⟨F, hF, ⟨e, he⟩⟩ := exists_relocalizePresheaf_iso B S hS T hT g X.2 f.hom
  refine ⟨⟨F, hF⟩, ObjectProperty.isoMk _ e, ObjectProperty.hom_ext _ ?_⟩
  exact he.trans (relocalizeHom_comp_relocalizeBaseHom B hT hS g hF (toFinalHom B hT ⟨F, hF⟩)).symm

variable {B hT hS g} {X : AlgebraicSpaces B S hS} {f : X ⟶ schemeSpace (Over.mk g)}
  {XT : AlgebraicSpaces B T hT} {fT : XT ⟶ schemeSpace (Over.mk (𝟙 (B.obj hT)))}
  (e : relocalizeSpace B hT hS g XT ≅ X)
  (he : e.hom ≫ f = relocalizeHom B hT hS g fT ≫ relocalizeBaseHom B hT hS g)

include he in
/-- The square of `f` and `Λ` of the structure morphism of `X_T`, as presheaves. -/
theorem arrowIso_of_relocalizeSpace_iso :
    (ObjectProperty.ι _).map e.hom ≫ f.hom =
      (relocalizeHom B hT hS g fT).hom ≫ (ObjectProperty.ι _).map (relocalizeBaseHom B hT hS g) :=
  congrArg (fun φ ↦ φ.hom) he

/-- A property holds on the étale charts of `f` if and only if it does on those of `X_T ⟶ T`. -/
private theorem holdsOnEveryEtaleChart_iff_of_relocalizeSpace_iso
    (Q : MorphismProperty Scheme.{u})
    (w : (ObjectProperty.ι _).map e.hom ≫ f.hom =
      (relocalizeHom B hT hS g fT).hom ≫ (ObjectProperty.ι _).map (relocalizeBaseHom B hT hS g)) :
    HoldsOnEveryEtaleChart B S hS Q f.hom ↔ HoldsOnEveryEtaleChart B T hT Q fT.hom := by
  refine (holdsOnEveryEtaleChart_iso_comp_iff B S hS _ ((ObjectProperty.ι _).map e.hom)
    f.hom).symm.trans ?_
  rw [w]
  exact (holdsOnEveryEtaleChart_comp_iso_iff B S hS _ _ _).trans
    (holdsOnEveryEtaleChart_relocalizeMap_iff B T S hT hS g _ fT.hom)

include he in
/-- `f` is of finite presentation if and only if `X_T ⟶ T` is. -/
theorem isFinitePresentation_iff_of_relocalizeSpace_iso :
    IsFinitePresentation B S hS f.hom ↔ IsFinitePresentation B T hT fT.hom := by
  have w := arrowIso_of_relocalizeSpace_iso e he
  have hΛ : IsFinitePresentation B S hS (relocalizeHom B hT hS g fT).hom ↔
      IsFinitePresentation B T hT fT.hom :=
    and_congr (holdsOnEveryEtaleChart_relocalizeMap_iff B T S hT hS g _ fT.hom)
      (and_congr (isQuasiCompact_relocalize_iff B T hT S hS g fT.hom)
        (isQuasiSeparated_relocalize_iff B T hT S hS g fT.hom))
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ hΛ
  · exact isFinitePresentation_of_arrowIso B S hS _ _ (inv ((ObjectProperty.ι _).map e.hom))
      (inv ((ObjectProperty.ι _).map (relocalizeBaseHom B hT hS g)))
      (by rw [IsIso.inv_comp_eq, ← Category.assoc, w, Category.assoc, IsIso.hom_inv_id,
        Category.comp_id]) h
  · exact isFinitePresentation_of_arrowIso B S hS _ _ ((ObjectProperty.ι _).map e.hom)
      ((ObjectProperty.ι _).map (relocalizeBaseHom B hT hS g)) w h

include he in
/-- `f` is locally of finite type if and only if `X_T ⟶ T` is. -/
theorem isLocallyOfFiniteType_iff_of_relocalizeSpace_iso :
    IsLocallyOfFiniteType B S hS f.hom ↔ IsLocallyOfFiniteType B T hT fT.hom :=
  holdsOnEveryEtaleChart_iff_of_relocalizeSpace_iso e _ (arrowIso_of_relocalizeSpace_iso e he)

/-- The module on `X_T` given by one on `X`. -/
abbrev relocalizeSpaceModule (F : Modules.{u, u} B S hS X.1 X.2) :
    Modules.{u, u} B T hT XT.1 XT.2 :=
  (relocalizeModulesEquivalence B hT hS g XT.1 XT.2).inverse.obj
    ((modulePullback B S hS e.hom).obj F)

include he in
/-- If a module on `X` is of finite presentation, flat and with proper support over `h_T`, then so
is the module on `X_T` over `T`. -/
private theorem coefficientConditions_relocalizeSpaceModule
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2)
    (h : F.IsFinitePresentation ∧ IsFlatOver B S hS X.2 f.hom F ∧
        HasProperSupport B S hS X.2 (schemeSpace (Over.mk g)).2 f.hom hf
          ((SheafOfModules.toSheaf _).obj F)) :
    (relocalizeSpaceModule e F).IsFinitePresentation ∧
      IsFlatOver B T hT XT.2 fT.hom (relocalizeSpaceModule e F) ∧
      HasProperSupport B T hT XT.2 (schemeSpace (Over.mk (𝟙 (B.obj hT)))).2 fT.hom
        ((isLocallyOfFiniteType_iff_of_relocalizeSpace_iso e he).1 hf)
        ((SheafOfModules.toSheaf _).obj (relocalizeSpaceModule e F)) := by
  have hfT := (isLocallyOfFiniteType_iff_of_relocalizeSpace_iso e he).1 hf
  have hY := (schemeSpace (Over.mk (𝟙 (B.obj hT)))).2
  obtain ⟨hFfp, hFflat, hFsupp⟩ := h
  have sq : IsPullback e.hom (relocalizeHom B hT hS g fT) f (relocalizeBaseHom B hT hS g) :=
    IsPullback.of_horiz_isIso ⟨he⟩
  obtain ⟨hMfp, hMflat, hMsupp⟩ :=
    modulePullback_coefficient_conditions sq hf F hFfp hFflat hFsupp
  exact ⟨isFinitePresentation_relocalizeModulesEquivalence_inverse B hT hS g XT.1 XT.2 _ hMfp,
    isFlatOver_relocalizeModulesEquivalence_inverse B hT hS g XT.2 hY fT.hom _ hMflat,
    (hasProperSupport_relocalizeModulesEquivalence_inverse_iff B hT hS g XT.2 hY fT.hom hfT
      _).2 hMsupp⟩

/-- If the module on `X_T` is of finite presentation, flat and with proper support over `T`, then so
is the module on `X` over `h_T`. -/
private theorem coefficientConditions_of_relocalizeSpaceModule
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2)
    (h : (relocalizeSpaceModule e F).IsFinitePresentation ∧
      IsFlatOver B T hT XT.2 fT.hom (relocalizeSpaceModule e F) ∧
      HasProperSupport B T hT XT.2 (schemeSpace (Over.mk (𝟙 (B.obj hT)))).2 fT.hom
        ((isLocallyOfFiniteType_iff_of_relocalizeSpace_iso e he).1 hf)
        ((SheafOfModules.toSheaf _).obj (relocalizeSpaceModule e F))) :
    F.IsFinitePresentation ∧ IsFlatOver B S hS X.2 f.hom F ∧
      HasProperSupport B S hS X.2 (schemeSpace (Over.mk g)).2 f.hom hf
        ((SheafOfModules.toSheaf _).obj F) := by
  have hfT := (isLocallyOfFiniteType_iff_of_relocalizeSpace_iso e he).1 hf
  have hY := (schemeSpace (Over.mk (𝟙 (B.obj hT)))).2
  let E := relocalizeModulesEquivalence B hT hS g XT.1 XT.2
  have hlftrel : IsLocallyOfFiniteType B S hS (relocalizeHom B hT hS g fT).hom :=
    (isLocallyOfFiniteType_relocalize_iff B T hT S hS g fT.hom).2 hfT
  obtain ⟨hfp, hflat, hsupp⟩ := h
  let N := E.functor.obj (relocalizeSpaceModule e F)
  have hNfp := isFinitePresentation_relocalizeModulesEquivalence_functor B hT hS g XT.1 XT.2 _ hfp
  have hNflat := isFlatOver_relocalizeModulesEquivalence_functor B hT hS g XT.2 hY fT.hom _ hflat
  have hNsupp := (hasProperSupport_relocalizeModulesEquivalence_functor_iff B hT hS g XT.2 hY
    fT.hom hfT _).2 hsupp
  have sq :
      IsPullback e.inv f (relocalizeHom B hT hS g fT) (inv (relocalizeBaseHom B hT hS g)) := by
    refine IsPullback.of_horiz_isIso ⟨?_⟩
    rw [IsIso.eq_comp_inv, Category.assoc, ← he, Iso.inv_hom_id_assoc]
  obtain ⟨hPfp, hPflat, hPsupp⟩ :=
    modulePullback_coefficient_conditions sq hlftrel N hNfp hNflat hNsupp
  let ι : (modulePullback B S hS e.inv).obj N ≅ F :=
    (modulePullback B S hS e.inv).mapIso (E.counitIso.app _) ≪≫
      (modulePullbackCompIso B S hS e.inv e.hom).app F ≪≫
      eqToIso (congrArg (fun φ ↦ (modulePullback B S hS φ).obj F) e.inv_hom_id) ≪≫
      (modulePullbackIdIso B S hS X).app F
  exact ⟨(SheafOfModules.isFinitePresentation _).prop_of_iso ι hPfp,
    IsFlatOver.of_iso B S hS _ ι hPflat, hasProperSupport_of_iso _ _ hf ι hPsupp⟩

/-- A module on `X` is of finite presentation, flat and with proper support over `h_T` if and only
if the module on `X_T` is so over `T`. -/
theorem coefficientConditions_iff_of_relocalizeSpace_iso (hf : IsLocallyOfFiniteType B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (F.IsFinitePresentation ∧ IsFlatOver B S hS X.2 f.hom F ∧
      HasProperSupport B S hS X.2 (schemeSpace (Over.mk g)).2 f.hom hf
        ((SheafOfModules.toSheaf _).obj F)) ↔
    ((relocalizeSpaceModule e F).IsFinitePresentation ∧
      IsFlatOver B T hT XT.2 fT.hom (relocalizeSpaceModule e F) ∧
      HasProperSupport B T hT XT.2 (schemeSpace (Over.mk (𝟙 (B.obj hT)))).2 fT.hom
        ((isLocallyOfFiniteType_iff_of_relocalizeSpace_iso e he).1 hf)
        ((SheafOfModules.toSheaf _).obj (relocalizeSpaceModule e F))) :=
  ⟨coefficientConditions_relocalizeSpaceModule e he hf F,
    coefficientConditions_of_relocalizeSpaceModule e he hf F⟩

end Slice

end AlgebraicGeometry.Space
