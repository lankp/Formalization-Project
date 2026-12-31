/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/ProjectionFormulaMonoidal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullbackTensorIso
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQCoh
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ProjectionFormulaLocallySmall
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonExactPairing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonMonoidal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChange
public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapTransport
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackBraided
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.DerivedPullbackMonoidalModels
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses

/-!
# The projection formula map and the monoidal structure of `Lf^*`

For a morphism `f : X ⟶ Y` of schemes, the monoidal structure of `Lf^*` on `D_QCoh` gives a
projection formula map `K ⊗ᴸ Rf_*E ⟶ Rf_*(Lf^*K ⊗ᴸ E)`.  By the symmetry of the tensor product it
corresponds to the map `Rf_*E ⊗ᴸ K ⟶ Rf_*(E ⊗ᴸ Lf^*K)` of `D(𝒪_Y)`, and this map to the one on the
derived categories of the model `HasDerivedCategory.standard`.

## Main definitions

* `DCAG.Duality.ProjectionFormulaMonoidal.tensorComparison`: the map `Lf^*(K ⊗ᴸ L) ⟶ Lf^*K ⊗ᴸ Lf^*L`
  on `D(𝒪_Y)`.
* `DCAG.Duality.ProjectionFormulaMonoidal.swapIso`: the symmetry of the tensor product.
* `DCAG.Duality.ProjectionFormulaMonoidal.tensorModelIso`: the tensor products on the two models
  agree.

## Main results

* `DCAG.Duality.ProjectionFormulaMonoidal.isIso_projectionFormulaMap_iff`: the projection formula
  map on `D_QCoh` is invertible if and only if that on `D(𝒪_Y)` is.
* `DCAG.Duality.derivedPullbackCanonicalMonoidal_δ_model`: the map `Lf^*(K ⊗ᴸ L) ⟶ Lf^*K ⊗ᴸ Lf^*L`
  is compatible with the equivalences of the two models.
* `DCAG.Duality.ProjectionFormulaMonoidal.isIso_adjunctionTensorMap_of_standard`: the projection
  formula map on the locally small models is invertible if that on the standard models is.

## References

* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

namespace ProjectionFormulaMonoidal

/-- The map `Lf^*(K ⊗ᴸ L) ⟶ Lf^*K ⊗ᴸ Lf^*L` on `D(𝒪_Y)`, as a natural transformation of functors on
pairs. -/
def tensorComparison :
    @tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal Y) ⋙ derivedPullback f ⟶
      (derivedPullback f).prod (derivedPullback f) ⋙
        @tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal X) :=
  letI := Scheme.Modules.canonicalDerivedMonoidal X
  letI := Scheme.Modules.canonicalDerivedMonoidal Y
  letI : (derivedPullback f).Monoidal :=
    DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f.toLRSHom.toShHom
  (Functor.Monoidal.μNatIso (derivedPullback f)).inv

/-- The symmetry `P ⊗ᴸ Q ≅ Q ⊗ᴸ P` in `D(𝒪_Z)` for objects of `D_QCoh(𝒪_Z)`, as an isomorphism of
functors on pairs. -/
def swapIso (Z : Scheme.{u}) :
    (ObjectProperty.ι _).prod (ObjectProperty.ι _) ⋙
        @tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal Z) ≅
      quasiCoherentDerivedTensorSwap Z ⋙ ObjectProperty.ι _ :=
  letI := Scheme.Modules.canonicalDerivedMonoidal Z
  letI : SymmetricCategory (DerivedCategory Z.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric Z.sheaf
  NatIso.ofComponents (fun PQ ↦ β_ PQ.1.obj PQ.2.obj) (by
    rintro ⟨P, Q⟩ ⟨P', Q'⟩ ⟨p, q⟩
    have e : (quasiCoherentDerivedTensorSwap Z ⋙ ObjectProperty.ι _).map (p, q) =
        ((derivedTensor Z).map q.hom).app P.obj ≫ ((derivedTensor Z).obj Q'.obj).map p.hom := by
      change (((quasiCoherentDerivedTensor Z).map q).app P ≫
        ((quasiCoherentDerivedTensor Z).obj Q').map p).hom = _
      rw [ObjectProperty.FullSubcategory.comp_hom, quasiCoherentDerivedTensor_map_app_hom,
        quasiCoherentDerivedTensor_obj_map_hom]
      rfl
    rw [e]
    change (p.hom ⊗ₘ q.hom) ≫ (β_ P'.obj Q'.obj).hom = (β_ P.obj Q.obj).hom ≫ _
    exact (BraidedCategory.braiding_naturality p.hom q.hom).trans
      (congrArg ((β_ P.obj Q.obj).hom ≫ ·) (MonoidalCategory.tensorHom_def q.hom p.hom)))

/-- The components of `quasiCoherentDerivedPullbackTensorIso` are those of the monoidal structure of
`Lf^*` on `D(𝒪_Y)`. -/
private lemma quasiCoherentDerivedPullbackTensorIso_hom_app_hom
    (P Q : quasiCoherentDerivedCategory Y) :
    (quasiCoherentDerivedPullbackCompιIso f
          (isQuasicoherent_homology_derivedPullback' f)).symm.hom.app
          ((quasiCoherentDerivedTensorSwap Y).obj (P, Q)) ≫
        (ObjectProperty.ι _).map ((quasiCoherentDerivedPullbackTensorIso f).hom.app (P, Q)) =
      letI := Scheme.Modules.canonicalDerivedMonoidal X
      letI := Scheme.Modules.canonicalDerivedMonoidal Y
      letI : (derivedPullback f).Monoidal :=
        DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f.toLRSHom.toShHom
      Functor.OplaxMonoidal.δ (derivedPullback f) Q.obj P.obj := by
  let := Scheme.Modules.canonicalDerivedMonoidal X
  let := Scheme.Modules.canonicalDerivedMonoidal Y
  let : (derivedPullback f).Monoidal :=
    DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f.toLRSHom.toShHom
  rw [quasiCoherentDerivedPullbackTensorIso_hom_app]
  have ha : (Functor.OplaxMonoidal.δ (quasiCoherentDerivedPullback' f) Q P).hom =
      (derivedPullback f).map (𝟙 _) ≫ Functor.OplaxMonoidal.δ (derivedPullback f) Q.obj P.obj :=
    rfl
  have hb1 : (((quasiCoherentDerivedTensorIsoCurriedTensor Y).hom.app Q).app P).hom = 𝟙 _ := rfl
  have hb2 : (((quasiCoherentDerivedTensorIsoCurriedTensor X).inv.app
      ((quasiCoherentDerivedPullback' f).obj Q)).app
        ((quasiCoherentDerivedPullback' f).obj P)).hom =
        𝟙 _ := rfl
  change 𝟙 _ ≫ ((derivedPullback f).map
      (((quasiCoherentDerivedTensorIsoCurriedTensor Y).hom.app Q).app P).hom ≫
    (Functor.OplaxMonoidal.δ (quasiCoherentDerivedPullback' f) Q P).hom ≫
    (((quasiCoherentDerivedTensorIsoCurriedTensor X).inv.app
      ((quasiCoherentDerivedPullback' f).obj Q)).app
        ((quasiCoherentDerivedPullback' f).obj P)).hom) = _
  rw [ha, hb1, hb2]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  change (derivedPullback f).map (𝟙 (Q.obj ⊗ P.obj)) ≫
    Functor.OplaxMonoidal.δ (derivedPullback f) Q.obj P.obj ≫
      𝟙 ((derivedPullback f).obj Q.obj ⊗ (derivedPullback f).obj P.obj) = _
  simp only [CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The components of `quasiCoherentDerivedPullbackTensorIso` are those of `tensorComparison`, up to
the symmetries of the tensor products. -/
private lemma tensorIso_hom_comm
    (P Q : quasiCoherentDerivedCategory Y) :
    (quasiCoherentDerivedPullbackCompιIso f
          (isQuasicoherent_homology_derivedPullback' f)).symm.hom.app
          ((quasiCoherentDerivedTensorSwap Y).obj (P, Q)) ≫
        (ObjectProperty.ι _).map ((quasiCoherentDerivedPullbackTensorIso f).hom.app (P, Q)) =
      (derivedPullback f).map ((swapIso Y).inv.app (P, Q)) ≫
        (tensorComparison f).app (P.obj, Q.obj) ≫
          (@tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal X)).map
            ((quasiCoherentDerivedPullbackCompιIso f
                (isQuasicoherent_homology_derivedPullback' f)).symm.hom.app P ×ₘ
              (quasiCoherentDerivedPullbackCompιIso f
                (isQuasicoherent_homology_derivedPullback' f)).symm.hom.app Q) ≫
            (swapIso X).hom.app ((quasiCoherentDerivedPullback' f).obj P,
              (quasiCoherentDerivedPullback' f).obj Q) := by
  let := Scheme.Modules.canonicalDerivedMonoidal X
  let := Scheme.Modules.canonicalDerivedMonoidal Y
  let : SymmetricCategory (DerivedCategory X.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric X.sheaf
  let : SymmetricCategory (DerivedCategory Y.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric Y.sheaf
  let : (derivedPullback f).Monoidal :=
    DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal f.toLRSHom.toShHom
  have hb : Functor.OplaxMonoidal.δ (derivedPullback f) P.obj Q.obj ≫
        (β_ ((derivedPullback f).obj P.obj) ((derivedPullback f).obj Q.obj)).hom =
      (derivedPullback f).map (β_ P.obj Q.obj).hom ≫
        Functor.OplaxMonoidal.δ (derivedPullback f) Q.obj P.obj :=
    (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal_δ_braiding
      f.toLRSHom.toShHom P.obj Q.obj).symm
  refine Eq.trans (?_ : _ = Functor.OplaxMonoidal.δ (derivedPullback f) Q.obj P.obj) ?_
  · exact quasiCoherentDerivedPullbackTensorIso_hom_app_hom f P Q
  · change _ = (derivedPullback f).map (β_ P.obj Q.obj).inv ≫
      Functor.OplaxMonoidal.δ (derivedPullback f) P.obj Q.obj ≫ (𝟙 _ ⊗ₘ 𝟙 _) ≫ (β_ _ _).hom
    rw [MonoidalCategory.id_tensorHom_id, Category.id_comp, hb, ← Functor.map_comp_assoc,
      Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp]

/-- **The projection formula map `K ⊗ᴸ Rf_*E ⟶ Rf_*(Lf^*K ⊗ᴸ E)` on `D_QCoh` is invertible if and
only if the map `Rf_*E ⊗ᴸ K ⟶ Rf_*(E ⊗ᴸ Lf^*K)` on `D(𝒪_Y)` is.** -/
theorem isIso_projectionFormulaMap_iff
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y) :
    IsIso (projectionFormulaMap f hpush
        (quasiCoherentDerivedPullbackTensorIso f).hom E K) ↔
      IsIso (adjunctionTensorMap (derivedAdjunction f)
        (@tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal Y))
        (@tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal X)) (tensorComparison f)
        E.obj K.obj) := by
  refine Iff.trans ?_ (isIso_map_adjunctionTensorMap_iff_of_counit_comm
    (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpush)
    (derivedAdjunction f)
    (quasiCoherentDerivedPullbackCompιIso f (isQuasicoherent_homology_derivedPullback' f)).symm
    (DerivedPushforward.quasiCoherentDerivedPushforwardCompιIso f hpush).symm
    (swapIso Y) (swapIso X) (quasiCoherentDerivedPullbackTensorIso f).hom (tensorComparison f)
    (counit_comm_quasiCoherentDerivedAdjunction f _ hpush) (tensorIso_hom_comm f) E K)
  exact ⟨fun h ↦ @Functor.map_isIso _ _ _ _ _ _ _ _ h,
    fun h ↦ @isIso_of_reflects_iso _ _ _ _ _ _ _ (ObjectProperty.ι _) h _⟩

/-! ### The standard models -/

section Standard

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] DCAG.Cohomology.ProjectionFormulaPerfect.hasSheafifyOpens
  DCAG.Cohomology.ProjectionFormulaPerfect.wEqualsLocallyBijectiveOpens
attribute [local instance] DCAG.AssociatedSheaf.abelianModulesRingSheaf

/-- The derived tensor product on the standard model of `D(𝒪_Z)`. -/
abbrev standardTensorBifunctor (Z : Scheme.{u}) :=
  DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor Z.sheaf

/-- The derived tensor product on the standard model of `D(𝒪_Z)`, as a functor on pairs. -/
abbrev standardTensor (Z : Scheme.{u}) := Functor.uncurry.obj (standardTensorBifunctor Z)

/-- The functor `Lf^*` on the standard models. -/
abbrev standardPullback :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback f.toLRSHom.toShHom

/-- The adjunction `Lf^* ⊣ Rf_*` on the standard models. -/
abbrev standardAdjunction :=
  DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedAdjunction f.toLRSHom.toShHom

/-- The map `Lf^*(K ⊗ᴸ L) ⟶ Lf^*K ⊗ᴸ Lf^*L` of [Stacks, Tag 079U] on the standard models. -/
abbrev standardComparison :=
  DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison f.toLRSHom.toShHom

/-- **The projection formula on the standard models**: the map `Rf_*E ⊗ᴸ K ⟶ Rf_*(E ⊗ᴸ Lf^*K)` is
invertible for `f` quasi-compact and quasi-separated and `E`, `K` with quasi-coherent cohomology.
See also [Stacks, Tag 08EU]. -/
theorem isIso_adjunctionTensorMap_standardAdjunction [QuasiCompact f] [QuasiSeparated f]
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)))
    (hE : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing X.toRingedSpace) E)
    (hK : DCAG.DerivedQCoh.IsDQCoh (R := structureSheafRing Y.toRingedSpace) K) :
    IsIso (adjunctionTensorMap (standardAdjunction f) (standardTensor Y) (standardTensor X)
      (standardComparison f) E K) :=
  DCAG.Cohomology.ProjectionFormulaQCoh.isIso_projectionFormulaMap_of_isDQCoh f E K hE hK

end Standard

/-- The equivalence from the standard to the locally small model of `D(𝒪_Z)`. -/
abbrev modelFunctor (Z : Scheme.{u}) := (DCAG.DerivedModel.schemeModulesComparison Z).functor

/-- The derived tensor products on the two models agree, as functors on pairs. -/
def tensorModelIso (Z : Scheme.{u}) :
    (modelFunctor Z).prod (modelFunctor Z) ⋙
        @tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal Z) ≅
      standardTensor Z ⋙ modelFunctor Z :=
  NatIso.ofComponents
    (fun PQ ↦ ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso
      Z.sheaf).app PQ.1).app PQ.2) (by
    rintro ⟨P, Q⟩ ⟨P', Q'⟩ ⟨p, q⟩
    let := Scheme.Modules.canonicalDerivedMonoidal Z
    have h := (Functor.uncurry.map
      (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso Z.sheaf).hom).naturality
        (X := (P, Q)) (Y := (P', Q')) (p, q)
    have hL : (modelFunctor Z).map p ⊗ₘ (modelFunctor Z).map q =
        ((@DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor _ _ _ Z.sheaf _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
            (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf)) _ _ _).map
              ((modelFunctor Z).map p)).app ((modelFunctor Z).obj Q) ≫
          ((@DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor _ _ _ Z.sheaf _ _
          (DCAG.Injectives.hasDerivedCategoryOfIsGrothendieckAbelian.{u}
            (DCAG.DerivedTensor.RingedSite.Modules Z.sheaf)) _ _ _).obj
              ((modelFunctor Z).obj P')).map ((modelFunctor Z).map q) :=
      MonoidalCategory.tensorHom_def _ _
    change ((modelFunctor Z).map p ⊗ₘ (modelFunctor Z).map q) ≫ _ =
      _ ≫ (modelFunctor Z).map (_ ≫ _)
    refine (congrArg (· ≫ _) hL).trans (h.trans ?_)
    exact congrArg (_ ≫ ·) ((modelFunctor Z).map_comp _ _).symm)

/-- If `δ` is `p ≫ g` composed with isomorphisms, then `p ≫ g` is `δ` composed with their
inverses. -/
private lemma comp_eq_of_eq_conj {C D : Type*} [Category C] [Category D] [MonoidalCategory D]
    (L : C ⥤ D) {A B : C} (i : A ≅ B) {M N P₁ P₂ Q₁ Q₂ : D} (p : L.obj B ⟶ M) (g : M ⟶ N)
    (t : P₁ ⊗ Q₁ ≅ N) (u : P₁ ≅ P₂) (v : Q₁ ≅ Q₂) (δ : L.obj A ⟶ P₂ ⊗ Q₂)
    (hδ : δ = L.map i.hom ≫ p ≫ g ≫ t.inv ≫ u.hom ▷ Q₁ ≫ P₂ ◁ v.hom) :
    p ≫ g = L.map i.inv ≫ δ ≫ (u.inv ⊗ₘ v.inv) ≫ t.hom := by
  rw [hδ]
  simp only [Category.assoc]
  rw [← tensorHom_def_assoc]
  simp

end ProjectionFormulaMonoidal

/-- **The map `Lf^*(K ⊗ᴸ L) ⟶ Lf^*K ⊗ᴸ Lf^*L` on the locally small models is that of the standard
models**, up to the isomorphisms that compare `Lf^*` and `⊗ᴸ` on the two models.  See also
[Stacks, Tag 079U]. -/
theorem derivedPullbackCanonicalMonoidal_δ_model
    (K L : @DerivedCategory Y.Modules _ _ (HasDerivedCategory.standard _)) :
    @Functor.OplaxMonoidal.δ _ _ (Scheme.Modules.canonicalDerivedMonoidal Y) _ _
        (Scheme.Modules.canonicalDerivedMonoidal X) (derivedPullback f)
        (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal
          f.toLRSHom.toShHom).toOplaxMonoidal
        ((DCAG.DerivedModel.schemeModulesComparison Y).functor.obj K)
        ((DCAG.DerivedModel.schemeModulesComparison Y).functor.obj L) =
      (derivedPullback f).map
          (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso Y.sheaf).hom.app
            K).app L) ≫
        (DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app _ ≫
        (DCAG.DerivedModel.schemeModulesComparison X).functor.map
          ((DCAG.Cohomology.DerivedProjectionFormula.pullbackTensorComparison
            f.toLRSHom.toShHom).app (K, L)) ≫
        (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso X.sheaf).inv.app
            _).app _) ≫
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).map
          ((DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).hom.app K)).app _ ≫
        ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor X.sheaf).obj _).map
          ((DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).hom.app L) :=
  DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackCanonicalMonoidal_δ_model
    f.toLRSHom.toShHom K L

namespace ProjectionFormulaMonoidal

/-- The projection formula map `Rf_*E ⊗ᴸ K ⟶ Rf_*(E ⊗ᴸ Lf^*K)` on the locally small models is
invertible if that on the standard models is. -/
theorem isIso_adjunctionTensorMap_of_standard
    (E : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard X.Modules))
    (K : @DerivedCategory Y.Modules _ _ (HasDerivedCategory.standard Y.Modules))
    (h : IsIso (adjunctionTensorMap (standardAdjunction f) (standardTensor Y) (standardTensor X)
      (standardComparison f) E K)) :
    IsIso (adjunctionTensorMap (derivedAdjunction f)
        (@tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal Y))
        (@tensor _ _ (Scheme.Modules.canonicalDerivedMonoidal X)) (tensorComparison f)
        ((modelFunctor X).obj E) ((modelFunctor Y).obj K)) := by
  refine (isIso_map_adjunctionTensorMap_iff_of_counit_comm (standardAdjunction f)
    (derivedAdjunction f)
    (DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).symm
    (DCAG.DerivedModel.derivedPushforwardModelIso f.toLRSHom.toShHom).symm
    (tensorModelIso Y) (tensorModelIso X) (standardComparison f) (tensorComparison f)
    (fun Y₀ ↦ (DCAG.DerivedModel.map_derivedPushforwardModelIso_comp_counit
      f.toLRSHom.toShHom Y₀).symm) ?_ E K).1 (Functor.map_isIso _ _)
  intro P Q
  let := Scheme.Modules.canonicalDerivedMonoidal X
  let i := ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso Y.sheaf).app
    P).app Q
  let p := (DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).inv.app
    ((standardTensor Y).obj (P, Q))
  let g := (modelFunctor X).map ((standardComparison f).app (P, Q))
  let t := ((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctorModelIso X.sheaf).app
    ((standardPullback f).obj P)).app ((standardPullback f).obj Q)
  let u : (modelFunctor X).obj ((standardPullback f).obj P) ≅
      (derivedPullback f).obj ((modelFunctor Y).obj P) :=
    (DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).app P
  let v : (modelFunctor X).obj ((standardPullback f).obj Q) ≅
      (derivedPullback f).obj ((modelFunctor Y).obj Q) :=
    (DCAG.DerivedModel.derivedPullbackModelIso f.toLRSHom.toShHom).app Q
  exact comp_eq_of_eq_conj (derivedPullback f) i p g t u v _
    (derivedPullbackCanonicalMonoidal_δ_model f P Q)

end ProjectionFormulaMonoidal

end DCAG.Duality

end
