/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/FiniteTwistedInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineConservative
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DirectImageInDerivedCategory
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardOverRingConservative
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardOverRingEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.KoszulExtComputation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ConstructedDerivedAdjunctionRestrictScalars
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.FinitePseudoCoherent
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelow
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.BoundedBelowPlus
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOnSites.CohomologicalDescent.UnitAndCounitIsomorphisms
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedEvaluation
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModelTargetIso
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecFinish.AlgebraStalk

/-!
# The twisted inverse image of a finite pseudo-coherent morphism

Let `f : Y ⟶ X` be a finite pseudo-coherent morphism with `X` quasi-compact and quasi-separated.
Let `a : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` be the right adjoint of `Rf_*` and
`Φ : D_QCoh(𝒪_Y) ⥤ D_QCoh(f₊ 𝒪_Y)` the equivalence given by the direct image.  Then `Φ ∘ a` and
`R ℰom(f₊ 𝒪_Y, -)` agree on `D⁺_QCoh(𝒪_X)`: both are right adjoint to restriction of scalars
`res : D⁺_QCoh(f₊ 𝒪_Y) ⥤ D⁺_QCoh(𝒪_X)`.

## Main definitions

* `AlgebraicGeometry.scalarRestrictionAdjunctionLS`: the adjunction `res ⊣ R ℰom(f₊ 𝒪_Y, -)`.
* `AlgebraicGeometry.quasicoherentScalarRestrictionAdjunction`: the adjunction `res ⊣ Φ ∘ a` on
  `D_QCoh`.
* `AlgebraicGeometry.derivedPushforwardOverRingCompTwistedInverseImageIso`: the isomorphism
  `Φ ∘ a ≅ R ℰom(f₊ 𝒪_Y, -)` on `D⁺_QCoh(𝒪_X)`.

## Main results

* `AlgebraicGeometry.ι_map_twistedInverseImageAdjunction_counit_app_eq`: under this isomorphism the
  counit of `Rf_* ⊣ a` is the counit of `res ⊣ R ℰom(f₊ 𝒪_Y, -)`.

## Implementation notes

The functors `a` and `Φ` are defined on the locally small models of the derived categories, and
`R ℰom(f₊ 𝒪_Y, -)` on the models `HasDerivedCategory.standard`.  The equivalences
`AlgebraicGeometry.pushforwardRingModelEquiv` and `AlgebraicGeometry.structureSheafModelEquiv`
compare them.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
* [Stacks Project, Tag 0AVW](https://stacks.math.columbia.edu/tag/0AVW)
* [Stacks Project, Tag 0AX2](https://stacks.math.columbia.edu/tag/0AX2)
* [Stacks Project, Tag 0BV0](https://stacks.math.columbia.edu/tag/0BV0)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.DerivedAffinePushforward
  DCAG.AlgebraicGeometry.AffineQcohPushforward

universe u

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- The equivalence of the standard and the locally small model of `D(f₊ 𝒪_Y)`. -/
abbrev pushforwardRingModelEquiv :=
  DCAG.Injectives.grothendieckModelEquiv.{u}
    (SheafOfModules.{u} (pushforwardRing f.base Y.ringCatSheaf))

/-- The equivalence of the standard and the locally small model of `D(𝒪_X)`. -/
abbrev structureSheafModelEquiv (X : Scheme.{u}) :=
  DCAG.Injectives.grothendieckModelEquiv.{u} (SheafOfModules.{u} X.ringCatSheaf)

/-- Restriction of scalars commutes with the equivalences of the two models. -/
def derivedRestrictionOfScalarsModelIso :
    derivedRestrictionOfScalars f ⋙ (structureSheafModelEquiv X).functor ≅
      (pushforwardRingModelEquiv f).functor ⋙ (scalarRestriction f).mapDerivedCategory :=
  DCAG.Injectives.mapDerivedCategoryTargetModelIso (SheafOfModules.{u} X.ringCatSheaf)
      (hd₁ := HasDerivedCategory.standard _) (scalarRestriction f) ≪≫
    DCAG.Injectives.mapDerivedCategoryModelIso
      (SheafOfModules.{u} (pushforwardRing f.base Y.ringCatSheaf)) (scalarRestriction f)

/-- Restriction of scalars on the standard models, conjugated by the equivalences of models, is
restriction of scalars on the locally small models. -/
def derivedRestrictionOfScalarsModelCompIso :
    ((pushforwardRingModelEquiv f).inverse ⋙ derivedRestrictionOfScalars f) ⋙
        (structureSheafModelEquiv X).functor ≅ (scalarRestriction f).mapDerivedCategory :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedRestrictionOfScalarsModelIso f) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pushforwardRingModelEquiv f).counitIso _ ≪≫
    Functor.leftUnitor _

/-- **The adjunction between restriction of scalars and `R ℰom(f₊ 𝒪_Y, -)`** on the locally small
models.  See also [Stacks, Tag 0BV0]. -/
def scalarRestrictionAdjunctionLS :
    (scalarRestriction f).mapDerivedCategory ⊣
      (structureSheafModelEquiv X).inverse ⋙ derivedHomSheaf f ⋙
        (pushforwardRingModelEquiv f).functor :=
  (((pushforwardRingModelEquiv f).symm.toAdjunction.comp
      (derivedRestrictScalarsHomAdjunction f)).comp
      (structureSheafModelEquiv X).toAdjunction).ofNatIsoLeft
    (derivedRestrictionOfScalarsModelCompIso f)

/-- The category `D_QCoh(f₊ 𝒪_Y)`, in the locally small model. -/
abbrev pushforwardRingQCoh : Type (u + 1) :=
  (DerivedCategoryB.derivedCategoryB
    (SheafOfModules.isQuasicoherent (pushforwardRing f.base Y.ringCatSheaf))).FullSubcategory

/-- Restriction of scalars along an affine morphism carries `D_QCoh(f₊ 𝒪_Y)` into `D_QCoh(𝒪_X)`. -/
theorem derivedCategoryB_scalarRestriction_mapDerivedCategory_obj [IsAffineHom f]
    (M : DerivedCategory (SheafOfModules.{u} (pushforwardRing f.base Y.ringCatSheaf)))
    (hM : DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent (pushforwardRing f.base Y.ringCatSheaf)) M) :
    DerivedCategoryB.derivedCategoryB (SheafOfModules.isQuasicoherent X.ringCatSheaf)
      ((scalarRestriction f).mapDerivedCategory.obj M) := fun n ↦
  (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso
    (((scalarRestriction f).mapDerivedCategoryHomologyIso n).app M).symm
    ((DCAG.AlgebraicGeometry.QcohLimits.affine_isQuasicoherent_restrictScalars_iff f _).2 (hM n))

/-- Restriction of scalars `D_QCoh(f₊ 𝒪_Y) ⥤ D_QCoh(𝒪_X)` along an affine morphism. -/
def quasicoherentScalarRestriction [IsAffineHom f] :
    pushforwardRingQCoh f ⥤ DCAG.Duality.quasiCoherentDerivedCategory X :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (scalarRestriction f).mapDerivedCategory)
    fun M ↦ derivedCategoryB_scalarRestriction_mapDerivedCategory_obj f M.obj M.property

section QCoh

variable [IsAffineHom f] [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- The right adjoint `a : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)` of `Rf_*` [Stacks, Tag 0A9E]. -/
abbrev twistedInverseImageQcqs :
    DCAG.Duality.quasiCoherentDerivedCategory X ⥤ DCAG.Duality.quasiCoherentDerivedCategory Y :=
  DCAG.Duality.twistedInverseImage f
    (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)

/-- The equivalence `Φ : D_QCoh(𝒪_Y) ≌ D_QCoh(f₊ 𝒪_Y)`, the derived direct image with its structure
over `f₊ 𝒪_Y` ([Stacks, Tag 0AVW]). -/
abbrev derivedQuasicoherentPushforwardOverRingEquivalence :
    DCAG.Duality.quasiCoherentDerivedCategory Y ≌ pushforwardRingQCoh f :=
  haveI := isEquivalence_derivedQuasicoherentPushforwardOverRing.{u} f
  (derivedQuasicoherentPushforwardOverRing.{u} f).asEquivalence

/-- The functor `Φ⁻¹` followed by `Rf_*` is restriction of scalars on `D_QCoh(f₊ 𝒪_Y)`. -/
def inverseCompDerivedPushforwardIso :
    (derivedQuasicoherentPushforwardOverRingEquivalence f).inverse ⋙
        DCAG.Duality.quasiCoherentDerivedPushforward f
          (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f) ≅
      quasicoherentScalarRestriction f :=
  ((ObjectProperty.fullyFaithfulι _).whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (derivedQuasicoherentPushforwardOverRingEquivalence f).inverse
        (Functor.isoWhiskerLeft (ObjectProperty.ι _)
          (derivedPushforwardOverRingCompRestrictScalarsIso.{u} f)) ≪≫
      id (α := (derivedQuasicoherentPushforwardOverRingEquivalence f).inverse ⋙
          ObjectProperty.ι _ ⋙ derivedPushforwardOverRing.{u} f ⋙
            (scalarRestriction f).mapDerivedCategory ≅
        ((derivedQuasicoherentPushforwardOverRingEquivalence f).inverse ⋙
          (derivedQuasicoherentPushforwardOverRingEquivalence f).functor) ⋙
            ObjectProperty.ι _ ⋙ (scalarRestriction f).mapDerivedCategory) (Iso.refl _) ≪≫
      Functor.isoWhiskerRight (derivedQuasicoherentPushforwardOverRingEquivalence f).counitIso _ ≪≫
      Functor.leftUnitor _)

/-- The adjunction between restriction of scalars `D_QCoh(f₊ 𝒪_Y) ⥤ D_QCoh(𝒪_X)` and `Φ ∘ a`. -/
def quasicoherentScalarRestrictionAdjunction :
    quasicoherentScalarRestriction f ⊣
      twistedInverseImageQcqs f ⋙ (derivedQuasicoherentPushforwardOverRingEquivalence f).functor :=
  ((derivedQuasicoherentPushforwardOverRingEquivalence f).symm.toAdjunction.comp
      (DCAG.Duality.twistedInverseImageAdjunction f
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f))).ofNatIsoLeft
    (inverseCompDerivedPushforwardIso f)

omit [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] in
/-- The components of `inverseCompDerivedPushforwardIso` are those of the isomorphism of `Rf_*` with
`Φ` followed by restriction of scalars, composed with the counit of `Φ`. -/
theorem ι_map_inverseCompDerivedPushforwardIso_hom_app (M : pushforwardRingQCoh f) :
    (ObjectProperty.ι _).map ((inverseCompDerivedPushforwardIso f).hom.app M) =
      (derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.app
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).inverse.obj M).obj ≫
        (scalarRestriction f).mapDerivedCategory.map ((ObjectProperty.ι _).map
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).counitIso.hom.app M)) := by
  have hp : ∀ {F G : pushforwardRingQCoh f ⥤ DCAG.Duality.quasiCoherentDerivedCategory X}
      (τ : F ⋙ ObjectProperty.ι _ ⟶ G ⋙ ObjectProperty.ι _) (M : pushforwardRingQCoh f),
      (ObjectProperty.ι _).map ((((ObjectProperty.fullyFaithfulι _).whiskeringRight
        (pushforwardRingQCoh f)).preimage τ).app M) = τ.app M := fun τ M ↦
    NatTrans.congr_app (((ObjectProperty.fullyFaithfulι _).whiskeringRight
      (pushforwardRingQCoh f)).map_preimage τ) M
  refine (hp _ M).trans ?_
  simp only [Iso.trans_hom, NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp]
  congr 1
  exact (Category.id_comp _).trans (Category.comp_id _)

omit [QuasiSeparatedSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y] in
/-- The unit of `Φ` under `Rf_*`, followed by `inverseCompDerivedPushforwardIso`, is the isomorphism
of `Rf_*` with `Φ` followed by restriction of scalars. -/
theorem ι_map_unit_comp_inverseCompDerivedPushforwardIso_hom_app
    (Z : DCAG.Duality.quasiCoherentDerivedCategory Y) :
    (ObjectProperty.ι _).map ((DCAG.Duality.quasiCoherentDerivedPushforward f
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).unitIso.hom.app Z)) ≫
      (ObjectProperty.ι _).map ((inverseCompDerivedPushforwardIso f).hom.app
        ((derivedQuasicoherentPushforwardOverRingEquivalence f).functor.obj Z)) =
      (derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.app Z.obj := by
  have h : (ObjectProperty.ι _).map ((DCAG.Duality.quasiCoherentDerivedPushforward f
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).unitIso.hom.app Z)) ≫
      (derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.app
        ((derivedQuasicoherentPushforwardOverRingEquivalence f).inverse.obj
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).functor.obj Z)).obj =
      (derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.app Z.obj ≫
        (scalarRestriction f).mapDerivedCategory.map ((derivedPushforwardOverRing.{u} f).map
          ((ObjectProperty.ι _).map
            ((derivedQuasicoherentPushforwardOverRingEquivalence f).unitIso.hom.app Z))) :=
    (derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.naturality
      ((ObjectProperty.ι _).map
        ((derivedQuasicoherentPushforwardOverRingEquivalence f).unitIso.hom.app Z))
  have ht : (derivedPushforwardOverRing.{u} f).map ((ObjectProperty.ι _).map
        ((derivedQuasicoherentPushforwardOverRingEquivalence f).unitIso.hom.app Z)) ≫
      (ObjectProperty.ι _).map
        ((derivedQuasicoherentPushforwardOverRingEquivalence f).counitIso.hom.app
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).functor.obj Z)) = 𝟙 _ :=
    ((ObjectProperty.ι _).map_comp _ _).symm.trans
      ((congrArg (ObjectProperty.ι _).map
        ((derivedQuasicoherentPushforwardOverRingEquivalence f).functor_unit_comp Z)).trans
        ((ObjectProperty.ι _).map_id _))
  rw [ι_map_inverseCompDerivedPushforwardIso_hom_app]
  refine (Category.assoc _ _ _).symm.trans ((eq_whisker h _).trans
    ((Category.assoc _ _ _).trans ?_))
  refine (congrArg ((derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.app Z.obj ≫ ·)
    (((scalarRestriction f).mapDerivedCategory.map_comp _ _).symm.trans
      ((congrArg (scalarRestriction f).mapDerivedCategory.map ht).trans
        ((scalarRestriction f).mapDerivedCategory.map_id _)))).trans (Category.comp_id _)

/-- The counit of `quasicoherentScalarRestrictionAdjunction` is the composite of the inverse of
`inverseCompDerivedPushforwardIso`, the inverse unit of `Φ` under `Rf_*`, and the counit of
`Rf_* ⊣ a`. -/
theorem quasicoherentScalarRestrictionAdjunction_counit_app
    (M : DCAG.Duality.quasiCoherentDerivedCategory X) :
    (quasicoherentScalarRestrictionAdjunction f).counit.app M =
      (inverseCompDerivedPushforwardIso f).inv.app
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).functor.obj
            ((twistedInverseImageQcqs f).obj M)) ≫
        (DCAG.Duality.quasiCoherentDerivedPushforward f
          (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map
            ((derivedQuasicoherentPushforwardOverRingEquivalence f).unitIso.inv.app
              ((twistedInverseImageQcqs f).obj M)) ≫
        (DCAG.Duality.twistedInverseImageAdjunction f
          (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).counit.app M := by
  simp only [quasicoherentScalarRestrictionAdjunction, Adjunction.ofNatIsoLeft_counit,
    NatTrans.comp_app, Functor.whiskerLeft_app, Adjunction.comp_counit_app]
  rfl

/-- The counit of `Rf_* ⊣ a` is the isomorphism of `Rf_*` with `Φ` followed by restriction of
scalars, composed with the counit of `quasicoherentScalarRestrictionAdjunction`. -/
theorem ι_map_twistedInverseImageAdjunction_counit_app
    (M : DCAG.Duality.quasiCoherentDerivedCategory X) :
    (ObjectProperty.ι _).map ((DCAG.Duality.twistedInverseImageAdjunction f
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).counit.app M) =
      (derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.app
          ((twistedInverseImageQcqs f).obj M).obj ≫
        (ObjectProperty.ι _).map ((quasicoherentScalarRestrictionAdjunction f).counit.app M) := by
  have h : (DCAG.Duality.twistedInverseImageAdjunction f
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).counit.app M =
      ((DCAG.Duality.quasiCoherentDerivedPushforward f
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).map
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).unitIso.hom.app
            ((twistedInverseImageQcqs f).obj M)) ≫
        (inverseCompDerivedPushforwardIso f).hom.app
          ((derivedQuasicoherentPushforwardOverRingEquivalence f).functor.obj
            ((twistedInverseImageQcqs f).obj M))) ≫
        (quasicoherentScalarRestrictionAdjunction f).counit.app M := by
    rw [quasicoherentScalarRestrictionAdjunction_counit_app]
    simp [← Functor.map_comp_assoc]
  rw [h, Functor.map_comp, Functor.map_comp,
    ι_map_unit_comp_inverseCompDerivedPushforwardIso_hom_app]
  rfl

end QCoh

/-- The category `D⁺_QCoh(f₊ 𝒪_Y)`, in the locally small model. -/
abbrev pushforwardRingQCohPlus : Type (u + 1) :=
  (DerivedCategoryB.derivedCategoryBPlus
    (SheafOfModules.isQuasicoherent (pushforwardRing f.base Y.ringCatSheaf))).FullSubcategory

/-- Restriction of scalars preserves objects that are bounded below. -/
theorem isBoundedBelow_scalarRestriction_mapDerivedCategory_obj
    (M : DerivedCategory (SheafOfModules.{u} (pushforwardRing f.base Y.ringCatSheaf)))
    (hM : DerivedCategoryB.IsBoundedBelow M) :
    DerivedCategoryB.IsBoundedBelow ((scalarRestriction f).mapDerivedCategory.obj M) := by
  obtain ⟨n₀, hn₀⟩ := hM
  exact ⟨n₀, fun n hn ↦ ((scalarRestriction f).map_isZero (hn₀ n hn)).of_iso
    (((scalarRestriction f).mapDerivedCategoryHomologyIso n).app M)⟩

/-- Restriction of scalars `D⁺_QCoh(f₊ 𝒪_Y) ⥤ D⁺_QCoh(𝒪_X)` along an affine morphism. -/
def quasicoherentPlusScalarRestriction [IsAffineHom f] :
    pushforwardRingQCohPlus f ⥤ DCAG.Duality.quasiCoherentDerivedCategoryPlusOfModel X :=
  ObjectProperty.lift _
    (ObjectProperty.ιOfLE (fun _ h ↦ h.2) ⋙ quasicoherentScalarRestriction f)
    fun M ↦ isBoundedBelow_scalarRestriction_mapDerivedCategory_obj f M.obj M.property.1

section Plus

variable [IsFinite f] [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y]

/-- The functor `Φ ∘ a` carries `D⁺_QCoh(𝒪_X)` into `D⁺_QCoh(f₊ 𝒪_Y)`.  See also
[Stacks, Tag 0A9I]. -/
theorem derivedCategoryBPlus_twistedInverseImageQcqs_obj
    (K : DCAG.Duality.quasiCoherentDerivedCategoryPlusOfModel X) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent (pushforwardRing f.base Y.ringCatSheaf))
      ((derivedQuasicoherentPushforwardOverRingEquivalence f).functor.obj
        ((twistedInverseImageQcqs f).obj K.obj)).obj := by
  refine ⟨?_, ((derivedQuasicoherentPushforwardOverRingEquivalence f).functor.obj
    ((twistedInverseImageQcqs f).obj K.obj)).property⟩
  obtain ⟨n₀, hn₀⟩ := DCAG.Duality.isBoundedBelow_twistedInverseImage_obj f K.obj K.property
  exact ⟨n₀, fun n hn ↦
    (isZero_homologyFunctor_derivedPushforwardOverRing_iff_of_isAffineHom.{u} f _
      ((twistedInverseImageQcqs f).obj K.obj).property n).2 (hn₀ n hn)⟩

/-- The functor `Φ ∘ a : D⁺_QCoh(𝒪_X) ⥤ D⁺_QCoh(f₊ 𝒪_Y)`. -/
def twistedInverseImagePlus :
    DCAG.Duality.quasiCoherentDerivedCategoryPlusOfModel X ⥤ pushforwardRingQCohPlus f :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ twistedInverseImageQcqs f ⋙
      (derivedQuasicoherentPushforwardOverRingEquivalence f).functor ⋙ ObjectProperty.ι _)
    fun K ↦ derivedCategoryBPlus_twistedInverseImageQcqs_obj f K

/-- The adjunction between restriction of scalars `D⁺_QCoh(f₊ 𝒪_Y) ⥤ D⁺_QCoh(𝒪_X)` and `Φ ∘ a`. -/
def twistedInverseImagePlusAdjunction :
    quasicoherentPlusScalarRestriction f ⊣ twistedInverseImagePlus f :=
  (quasicoherentScalarRestrictionAdjunction f).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulιOfLE _) (ObjectProperty.fullyFaithfulι _)
    (Iso.refl _) (Iso.refl _)

end Plus

section HomSheaf

variable [IsFinite f] [PseudoCoherent f]

/-- The equivalence of the standard and the locally small model preserves and reflects membership in
`D⁺_B`. -/
private theorem derivedCategoryBPlus_modelEquiv_functor_obj_iff {C : Type (u + 1)} [Category.{u} C]
    [Abelian C] [IsGrothendieckAbelian.{u} C] (B : ObjectProperty C) [B.IsClosedUnderIsomorphisms]
    (E : @DerivedCategory C _ _ (HasDerivedCategory.standard C)) :
    @DerivedCategoryB.derivedCategoryBPlus C _ _
        (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u} C) B
        ((DCAG.Injectives.grothendieckModelEquiv.{u} C).functor.obj E) ↔
      @DerivedCategoryB.derivedCategoryBPlus C _ _ (HasDerivedCategory.standard C) B E :=
  and_congr (exists_congr fun _ ↦ forall_congr' fun n ↦ imp_congr_right fun _ ↦
      ((DCAG.Duality.homologyFunctorModelIso C n).app E).isZero_iff)
    (forall_congr' fun n ↦
      B.prop_iff_of_iso ((DCAG.Duality.homologyFunctorModelIso C n).app E))

/-- The functor `R ℰom(f₊ 𝒪_Y, -)` on the locally small models carries `D⁺_QCoh(𝒪_X)` into
`D⁺_QCoh(f₊ 𝒪_Y)`.  See also [Stacks, Tag 0AX2]. -/
theorem derivedCategoryBPlus_derivedHomSheafLS_obj
    (K : DCAG.Duality.quasiCoherentDerivedCategoryPlusOfModel X) :
    DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherent (pushforwardRing f.base Y.ringCatSheaf))
      (((structureSheafModelEquiv X).inverse ⋙ derivedHomSheaf f ⋙
        (pushforwardRingModelEquiv f).functor).obj K.obj.obj) := by
  have hK := derivedCategoryBPlus_derivedHomSheaf_obj f
    ((structureSheafModelEquiv X).inverse.obj K.obj.obj)
    ((derivedCategoryBPlus_modelEquiv_functor_obj_iff _ _).1 ⟨K.property, K.obj.property⟩)
  exact (derivedCategoryBPlus_modelEquiv_functor_obj_iff _ _).2 hK

/-- The functor `R ℰom(f₊ 𝒪_Y, -) : D⁺_QCoh(𝒪_X) ⥤ D⁺_QCoh(f₊ 𝒪_Y)` on the locally small models. -/
def derivedHomSheafPlus :
    DCAG.Duality.quasiCoherentDerivedCategoryPlusOfModel X ⥤ pushforwardRingQCohPlus f :=
  ObjectProperty.lift _
    (ObjectProperty.ι _ ⋙ ObjectProperty.ι _ ⋙ (structureSheafModelEquiv X).inverse ⋙
      derivedHomSheaf f ⋙ (pushforwardRingModelEquiv f).functor)
    fun K ↦ derivedCategoryBPlus_derivedHomSheafLS_obj f K

/-- The adjunction between restriction of scalars `D⁺_QCoh(f₊ 𝒪_Y) ⥤ D⁺_QCoh(𝒪_X)` and
`R ℰom(f₊ 𝒪_Y, -)`.  See also [Stacks, Tag 0BV0]. -/
def derivedHomSheafPlusAdjunction :
    quasicoherentPlusScalarRestriction f ⊣ derivedHomSheafPlus f :=
  (scalarRestrictionAdjunctionLS f).restrictFullyFaithful
    (ObjectProperty.fullyFaithfulι _)
    ((ObjectProperty.fullyFaithfulι (fun K : DCAG.Duality.quasiCoherentDerivedCategory X ↦
        DerivedCategoryB.IsBoundedBelow K.obj)).comp
      (ObjectProperty.fullyFaithfulι (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf))))
    (Iso.refl _) (Iso.refl _)

end HomSheaf

section Comparison

variable [IsFinite f] [PseudoCoherent f] [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- **The isomorphism `Φ ∘ a ≅ R ℰom(f₊ 𝒪_Y, -)` on `D⁺_QCoh(𝒪_X)`** for a finite pseudo-coherent
morphism `f : Y ⟶ X`, with `a` the right adjoint of `Rf_*` and `Φ` the equivalence
`D_QCoh(𝒪_Y) ≌ D_QCoh(f₊ 𝒪_Y)`. -/
@[stacks 0AX2 "the commutative triangle"]
def derivedPushforwardOverRingCompTwistedInverseImageIso :
    ObjectProperty.ι (fun K : DCAG.Duality.quasiCoherentDerivedCategory X ↦
        DerivedCategoryB.IsBoundedBelow K.obj) ⋙ twistedInverseImageQcqs f ⋙
        (derivedQuasicoherentPushforwardOverRingEquivalence f).functor ⋙ ObjectProperty.ι _ ≅
      ObjectProperty.ι (fun K : DCAG.Duality.quasiCoherentDerivedCategory X ↦
          DerivedCategoryB.IsBoundedBelow K.obj) ⋙ ObjectProperty.ι _ ⋙
        (structureSheafModelEquiv X).inverse ⋙ derivedHomSheaf f ⋙
          (pushforwardRingModelEquiv f).functor :=
  Functor.isoWhiskerRight ((twistedInverseImagePlusAdjunction f).rightAdjointUniq
    (derivedHomSheafPlusAdjunction f)) (ObjectProperty.ι _)

/-- **The counit of `Rf_* ⊣ a` on `D⁺_QCoh(𝒪_X)` is the counit of the adjunction between restriction
of scalars and `R ℰom(f₊ 𝒪_Y, -)`**, up to the isomorphism of `Rf_*` with `Φ` followed by
restriction of scalars and the isomorphism `Φ ∘ a ≅ R ℰom(f₊ 𝒪_Y, -)`. -/
theorem ι_map_twistedInverseImageAdjunction_counit_app_eq
    (K : DCAG.Duality.quasiCoherentDerivedCategoryPlusOfModel X) :
    (ObjectProperty.ι _).map ((DCAG.Duality.twistedInverseImageAdjunction f
        (DCAG.Duality.isQuasicoherent_homology_derivedPushforward_of_qcqs f)).counit.app K.obj) =
      (derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.app
          ((twistedInverseImageQcqs f).obj K.obj).obj ≫
        (scalarRestriction f).mapDerivedCategory.map
          ((derivedPushforwardOverRingCompTwistedInverseImageIso f).hom.app K) ≫
        (scalarRestrictionAdjunctionLS f).counit.app K.obj.obj := by
  have k1 := (quasicoherentScalarRestrictionAdjunction f).map_restrictFullyFaithful_counit_app
    (L := quasicoherentPlusScalarRestriction f) (R := twistedInverseImagePlus f)
    (ObjectProperty.fullyFaithfulιOfLE _) (ObjectProperty.fullyFaithfulι _) (Iso.refl _)
    (Iso.refl _) K
  have k2 := (scalarRestrictionAdjunctionLS f).map_restrictFullyFaithful_counit_app
    (L := quasicoherentPlusScalarRestriction f) (R := derivedHomSheafPlus f)
    (ObjectProperty.fullyFaithfulι _)
    ((ObjectProperty.fullyFaithfulι (fun K : DCAG.Duality.quasiCoherentDerivedCategory X ↦
        DerivedCategoryB.IsBoundedBelow K.obj)).comp
      (ObjectProperty.fullyFaithfulι (DerivedCategoryB.derivedCategoryB (A := X.Modules)
        (SheafOfModules.isQuasicoherent X.ringCatSheaf))))
    (Iso.refl _) (Iso.refl _) K
  have key := (twistedInverseImagePlusAdjunction f).rightAdjointUniq_hom_app_counit
    (derivedHomSheafPlusAdjunction f) K
  have k1' : (ObjectProperty.ι _).map ((twistedInverseImagePlusAdjunction f).counit.app K) =
      (quasicoherentScalarRestrictionAdjunction f).counit.app K.obj :=
    k1.trans ((Category.id_comp _).trans ((eq_whisker
      ((quasicoherentScalarRestriction f).map_id _) _).trans (Category.id_comp _)))
  have k2' : (ObjectProperty.ι _).map ((ObjectProperty.ι _).map
      ((derivedHomSheafPlusAdjunction f).counit.app K)) =
      (scalarRestrictionAdjunctionLS f).counit.app K.obj.obj :=
    k2.trans ((Category.id_comp _).trans ((eq_whisker
      ((scalarRestriction f).mapDerivedCategory.map_id _) _).trans (Category.id_comp _)))
  rw [ι_map_twistedInverseImageAdjunction_counit_app, ← k1', ← key, ← k2', Functor.map_comp]
  exact congrArg ((derivedPushforwardOverRingCompRestrictScalarsIso.{u} f).hom.app
    ((twistedInverseImageQcqs f).obj K.obj).obj ≫ ·) ((ObjectProperty.ι _).map_comp _ _)

end Comparison

end AlgebraicGeometry
