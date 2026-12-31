/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/SubcomplexEnlargement/DerivedBaseChangeHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

import Mathlib.Tactic.Basify
import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.DerivedCategory.SubcomplexEnlargement.BoundedSubcomplexes
import Preliminaries.MoreOnAlgebra.Resolution.LeftResolution
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleTensor
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
import Preliminaries.MoreOnAlgebra.TorAmplitude.ProjResKFlat

/-!
# Cohomology of derived base change

Let `A → B` be a homomorphism of commutative rings and `P` a projective resolution of `B` over `A`.
Over `A`, the cohomology of `B ⊗ᴸ_A K` is that of `K ⊗_A P`. So it commutes with filtered colimits
of complexes, and its size is bounded by the sizes of `A`, `B` and `K`.

## Main results

* `DCAG.SubcomplexEnlargement.derivedBaseChangeHomology_preservesFilteredColimits_ulift`: the
  functor `K ↦ H^i(B ⊗ᴸ_A K)` preserves filtered colimits.
* `DCAG.SubcomplexEnlargement.mk_derivedBaseChange_homology_le_ulift`: the size of
  `H^i(B ⊗ᴸ_A K)`.

## References

* [Stacks Project, Tag 0GYI](https://stacks.math.columbia.edu/tag/0GYI)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.SubcomplexEnlargement

universe u v w t

attribute [local instance] HasDerivedCategory.standard

open Cardinal

section Core

open DCAG.TorAmplitude CategoryTheory.Functor CategoryTheory.MonoidalCategory

variable {A B : Type u} [CommRing A] [CommRing B]

private instance projResComplex_isStrictlyLE {R : Type u} [CommRing R] (M : ModuleCat.{u} R) :
    (DCAG.TorAmplitude.FaithfullyFlat.projResComplex M).IsStrictlyLE 0 := by
  change CochainComplex.IsStrictlyLE
    ((ProjectiveResolution.of M).complex.extend ComplexShape.embeddingDownNat) 0
  infer_instance

/-- The ring `B` as an `A`-module. -/
private abbrev baseModule (f : A →+* B) : ModuleCat.{u} A :=
  (ModuleCat.restrictScalars f).obj (ModuleCat.of B B)

/-- Extension of scalars followed by restriction is the tensor product with `B`. -/
private def extensionUnderlyingIso (f : A →+* B) :
    ModuleCat.extendScalars.{u, u, u} f ⋙ ModuleCat.restrictScalars f ≅
      tensorLeft (baseModule f) :=
  NatIso.ofComponents (fun M ↦ Iso.refl _) (by intros; rfl)

/-- Extension of scalars of complexes. -/
private abbrev extendComplex (f : A →+* B) :
    CochainComplex (ModuleCat.{u} A) ℤ ⥤ CochainComplex (ModuleCat.{u} B) ℤ :=
  (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Restriction of scalars of complexes. -/
private abbrev restrictComplex (f : A →+* B) :
    CochainComplex (ModuleCat.{u} B) ℤ ⥤ CochainComplex (ModuleCat.{u} A) ℤ :=
  (ModuleCat.restrictScalars.{u} f).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The `A`-module `B` as a complex in degree zero. -/
private abbrev baseSingle (f : A →+* B) : CochainComplex (ModuleCat.{u} A) ℤ :=
  (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.up ℤ) 0).obj (baseModule f)

open TotalTensorComplex.SingleTensor in
/-- The tensor product of `B`, in degree zero, with a complex is that with each term. -/
private def singleTensorNatIso (f : A →+* B) :
    (tensorLeft (baseModule f)).mapHomologicalComplex (ComplexShape.up ℤ) ≅
      tensorLeft (baseSingle f) :=
  NatIso.ofComponents (fun K ↦ (singleTensorIso (baseModule f) K).symm)
    (fun g ↦ (singleTensorIso_naturality (baseModule f) g).symm)

/-- The extension of scalars of a complex `K`, over `A`, is the tensor product of complexes of `B`,
in degree zero, with `K`. -/
private def projectionFormulaIso (f : A →+* B) :
    tensorLeft (baseSingle f) ≅ extendComplex f ⋙ restrictComplex f :=
  (singleTensorNatIso f).symm ≪≫
    (Functor.mapHomologicalComplexCompIso (extensionUnderlyingIso f)
      (ComplexShape.up ℤ)).symm

/-- The symmetry `K ⊗ L ≅ L ⊗ K`, natural in `L`. -/
private def tensorFlipNatIso (K : CochainComplex (ModuleCat.{u} A) ℤ) :
    tensorLeft K ≅ tensorRight K :=
  NatIso.ofComponents (fun L ↦ CochainComplex.DerivedTensor.tensorFlipIso.{u, u} K L)
    (CochainComplex.DerivedTensor.tensorFlipIso_naturality.{u, u} K)

/-- A projective resolution `P` of `B` as an `A`-module. -/
private abbrev baseResolution (f : A →+* B) : CochainComplex (ModuleCat.{u} A) ℤ :=
  DCAG.TorAmplitude.FaithfullyFlat.projResComplex (baseModule f)

/-- The functor `K ↦ H^i(K ⊗_A P)`, for the projective resolution `P` of `B`. -/
private abbrev resolutionHomology (f : A →+* B) (i : ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ ⥤ ModuleCat.{u} A :=
  tensorRight (baseResolution f) ⋙
    HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i

/-- The functor `K ↦ H^i(B ⊗_A K)`, with values in `A`-modules. -/
private abbrev derivedTargetHomology (f : A →+* B) (i : ℤ) :
    CochainComplex (ModuleCat.{u} A) ℤ ⥤ ModuleCat.{u} A :=
  extendComplex f ⋙ DerivedCategory.Q ⋙
    DerivedCategory.homologyFunctor (ModuleCat.{u} B) i ⋙ ModuleCat.restrictScalars f

/-- Cohomology commutes with restriction of scalars. -/
private def restrictHomologyIso (f : A →+* B) (i : ℤ) :
    restrictComplex f ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i ≅
      DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} B) i ⋙
        ModuleCat.restrictScalars f :=
  DCAG.DerivedCategoryHomology.mapHomologicalComplexHomologyIso
      (ModuleCat.restrictScalars.{u} f) (ComplexShape.up ℤ) i ≪≫
    Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors (ModuleCat.{u} B) i).symm
      (ModuleCat.restrictScalars.{u} f) ≪≫
    Functor.associator _ _ _

/-- The isomorphism `H^i(K ⊗_A B) ≅ H^i(B ⊗_A K)` over `A`. -/
private def resolutionComparisonIso (f : A →+* B) (i : ℤ) :
    tensorRight (baseSingle f) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i ≅
      derivedTargetHomology f i :=
  Functor.isoWhiskerRight (tensorFlipNatIso (baseSingle f)).symm
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i) ≪≫
    Functor.isoWhiskerRight (projectionFormulaIso f)
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i) ≪≫
    Functor.associator (extendComplex f) (restrictComplex f)
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i) ≪≫
    Functor.isoWhiskerLeft (extendComplex f) (restrictHomologyIso f i)

/-- The morphism `H^i(K ⊗_A P) ⟶ H^i(B ⊗_A K)` given by the augmentation `P ⟶ B`. -/
private def resolutionComparison (f : A →+* B) (i : ℤ) :
    resolutionHomology f i ⟶ derivedTargetHomology f i :=
  Functor.whiskerRight
      ((curriedTensor (CochainComplex (ModuleCat.{u} A) ℤ)).flip.map
        (X := baseResolution f) (ProjectiveResolution.of (baseModule f)).π')
      (HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i) ≫
    (resolutionComparisonIso f i).hom

/-- The cohomology in degree `i` of an object of the derived category of `B`, over `A`. -/
private abbrev homologyRestrict (f : A →+* B) (i : ℤ) :
    DerivedCategory (ModuleCat.{u} B) ⥤ ModuleCat.{u} A :=
  DerivedCategory.homologyFunctor (ModuleCat.{u} B) i ⋙ ModuleCat.restrictScalars f

/-- The functor `K ↦ H^i(K ⊗_A P)` carries quasi-isomorphisms to isomorphisms. -/
private lemma resolutionHomology_inverts (f : A →+* B) (i : ℤ) :
    (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)).IsInvertedBy
      (resolutionHomology f i) := by
  intro X Y g hg
  have : QuasiIso g := hg
  have : QuasiIso ((tensorRight (baseResolution f)).map g) :=
    quasiIso_tensorRight_map (FaithfullyFlat.projResComplex_kFlat (baseModule f)) g
  exact (quasiIsoAt_iff_isIso_homologyMap ((tensorRight (baseResolution f)).map g) i).1
    inferInstance

/-- The functor `K ↦ H^i(K ⊗_A P)` on the derived category. -/
private def resolutionDerived (f : A →+* B) (i : ℤ) :
    DerivedCategory (ModuleCat.{u} A) ⥤ ModuleCat.{u} A :=
  Localization.lift (resolutionHomology f i) (resolutionHomology_inverts f i) DerivedCategory.Q

/-- `resolutionDerived` extends `resolutionHomology`. -/
private def resolutionDerivedFac (f : A →+* B) (i : ℤ) :
    DerivedCategory.Q ⋙ resolutionDerived f i ≅ resolutionHomology f i :=
  Localization.fac (resolutionHomology f i) (resolutionHomology_inverts f i) DerivedCategory.Q

/-- The morphism `H^i(K ⊗_A P) ⟶ H^i(B ⊗_A K)` from the functor on the derived category. -/
private def resolutionCounit (f : A →+* B) (i : ℤ) :
    DerivedCategory.Q ⋙ resolutionDerived f i ⟶ derivedTargetHomology f i :=
  (resolutionDerivedFac f i).hom ≫ resolutionComparison f i

/-- The morphism `H^i(K ⊗_A P) ⟶ H^i(B ⊗_A K)` is an isomorphism for `K` K-flat. -/
private lemma isIso_resolutionComparison_app (f : A →+* B) (i : ℤ)
    (K : CochainComplex (ModuleCat.{u} A) ℤ) (hK : K.KFlat) :
    IsIso ((resolutionComparison f i).app K) := by
  have : QuasiIso ((tensorLeft K).map (ProjectiveResolution.of (baseModule f)).π') :=
    quasiIso_tensorLeft_map K hK (ProjectiveResolution.of (baseModule f)).π'
  have h1 : IsIso ((HomologicalComplex.homologyFunctor (ModuleCat.{u} A)
      (ComplexShape.up ℤ) i).map ((tensorLeft K).map
        (ProjectiveResolution.of (baseModule f)).π')) :=
    (quasiIsoAt_iff_isIso_homologyMap _ i).1 inferInstance
  dsimp only [resolutionComparison]
  rw [NatTrans.comp_app]
  exact IsIso.comp_isIso' h1 inferInstance

/-- A natural transformation of functors on the derived category that is an isomorphism at K-flat
complexes is an isomorphism at every object. -/
private lemma isIso_app_of_kFlat {C : Type*} [Category* C]
    {F G : DerivedCategory (ModuleCat.{u} A) ⥤ C} (θ : F ⟶ G)
    (h : ∀ K : CochainComplex (ModuleCat.{u} A) ℤ, K.KFlat →
      IsIso (θ.app (DerivedCategory.Q.obj K)))
    (X : DerivedCategory (ModuleCat.{u} A)) : IsIso (θ.app X) := by
  obtain ⟨P, p, hP, _, _, _⟩ :=
    CochainComplex.KFlat.exists_kFlat_resolution.{u, u} (DerivedCategory.Q.objPreimage X)
  have := h P hP
  exact (NatTrans.isIso_app_iff_of_iso θ
    (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X)).mp this

/-- Let `T` be the left derived functor of extension of scalars along `A → B`, and `P` a projective
resolution of `B` over `A`. Then `H^i(T K) ≅ H^i(K ⊗_A P)` over `A`, naturally in `K`. -/
private def derivedBaseChangeHomologyIsoAux (f : A →+* B)
    (T : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    (α : DerivedCategory.Q ⋙ T ⟶
      CochainComplex.extendScalarsLarge.{u, u, u} f ⋙ DerivedCategory.Q)
    (hT : T.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)))
    (i : ℤ) :
    DerivedCategory.Q ⋙ T ⋙ homologyRestrict f i ≅ resolutionHomology f i := by
  haveI := hT
  let W := HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ)
  let H := homologyRestrict f i
  let β : DerivedCategory.Q ⋙ (T ⋙ H) ⟶ derivedTargetHomology f i :=
    (Functor.associator DerivedCategory.Q T H).inv ≫ Functor.whiskerRight α H
  haveI : (T ⋙ H).IsLeftDerivedFunctor β W :=
    CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_extension_postcomp.{u, u, u}
      f T α H
  let θ := (T ⋙ H).leftDerivedLift β W (resolutionDerived f i) (resolutionCounit f i)
  have hflat (K : CochainComplex (ModuleCat.{u} A) ℤ) (hK : K.KFlat) :
      IsIso (θ.app (DerivedCategory.Q.obj K)) := by
    have hfac := (T ⋙ H).leftDerived_fac_app β W (resolutionDerived f i)
      (resolutionCounit f i) K
    have hα : IsIso (α.app K) :=
      CochainComplex.DerivedTensor.KFlatDerived.isIso_extensionCounit_app_of_kFlat.{u, u, u}
        f T α K hK
    have hβ : IsIso (β.app K) := by
      have h : IsIso (H.map (α.app K)) := inferInstance
      change IsIso ((Functor.associator DerivedCategory.Q T H).inv.app K ≫ H.map (α.app K))
      infer_instance
    have hc : IsIso ((resolutionCounit f i).app K) := by
      have h := isIso_resolutionComparison_app f i K hK
      change IsIso ((resolutionDerivedFac f i).hom.app K ≫ (resolutionComparison f i).app K)
      infer_instance
    exact (isIso_comp_right_iff (θ.app (DerivedCategory.Q.obj K)) (β.app K)).mp (hfac ▸ hc)
  have := isIso_app_of_kFlat θ hflat
  exact Functor.isoWhiskerLeft DerivedCategory.Q
      (NatIso.ofComponents (fun X ↦ asIso (θ.app X)) fun g ↦ θ.naturality g).symm ≪≫
    resolutionDerivedFac f i

/-- `derivedBaseChangeHomologyIsoAux` in the terms of Mathlib. -/
private def derivedBaseChangeHomologyIso
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (T : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    (α : DerivedCategory.Q ⋙ T ⟶
      (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
    [T.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))]
    (i : ℤ) :
    DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} B) i ⋙
        ModuleCat.restrictScalars f ≅
      CategoryTheory.MonoidalCategory.tensorRight
          (DCAG.TorAmplitude.FaithfullyFlat.projResComplex ((ModuleCat.restrictScalars f).obj
            (ModuleCat.of B B))) ⋙
        HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i :=
  derivedBaseChangeHomologyIsoAux f T α (by assumption) i

end Core

/-- The tensor product with a fixed complex preserves colimits. -/
private lemma tensorRightComplex_preservesColimitsOfShape
    {R : Type u} [CommRing R] {J : Type u} [SmallCategory J]
    (P : CochainComplex (ModuleCat.{u} R) ℤ) :
    PreservesColimitsOfShape J (CategoryTheory.MonoidalCategory.tensorRight P) := by
  have := CochainComplex.KFlatBifunctor.preservesColimitsOfShape_mapBifunctorObj (J := J)
    (CategoryTheory.MonoidalCategory.curriedTensor (ModuleCat.{u} R)) P fun _ ↦ inferInstance
  have := CochainComplex.KFlatBifunctor.preservesColimitsOfShape_totalFunctor
    (D := ModuleCat.{u} R) (J := J)
  let F := (CategoryTheory.MonoidalCategory.curriedTensor
    (ModuleCat.{u} R)).mapBifunctorHomologicalComplex (.up ℤ) (.up ℤ)
  let Tot := HomologicalComplex₂.totalFunctor (ModuleCat.{u} R) (.up ℤ) (.up ℤ) (.up ℤ)
  let e : F.obj P ⋙ Tot ≅ CategoryTheory.MonoidalCategory.tensorLeft P :=
    NatIso.ofComponents (fun K ↦ Iso.refl _) fun {K L} g ↦ by
      have h : (F.map (𝟙 P)).app K ≫ (F.obj P).map g = (F.obj P).map g := by
        rw [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      exact (Category.comp_id _).trans
        ((congr_arg Tot.map h).symm.trans (Category.id_comp _).symm)
  have := preservesColimitsOfShape_of_natIso (J := J) e
  exact preservesColimitsOfShape_of_natIso (tensorFlipNatIso P)

/-- The functor `K ↦ H^i(B ⊗ᴸ_A K)` preserves filtered colimits, for rings and modules in one
universe. -/
private lemma derivedBaseChangeHomology_preservesFilteredColimits
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (T : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    (α : DerivedCategory.Q ⋙ T ⟶
      (ModuleCat.extendScalars f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
    [T.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))]
    {J : Type u} [SmallCategory J] [IsFiltered J] (i : ℤ) :
    PreservesColimitsOfShape J
      (DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} B) i ⋙
        ModuleCat.restrictScalars f) := by
  let P := DCAG.TorAmplitude.FaithfullyFlat.projResComplex
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B))
  let H := HomologicalComplex.homologyFunctor (ModuleCat.{u} A) (ComplexShape.up ℤ) i
  have : PreservesColimitsOfShape J (CategoryTheory.MonoidalCategory.tensorRight P) :=
    tensorRightComplex_preservesColimitsOfShape P
  have : PreservesColimitsOfShape J H :=
    DCAG.HomologyColimit.preservesColimitsOfShape_homologyFunctor _ i
  have : PreservesColimitsOfShape J
      (CategoryTheory.MonoidalCategory.tensorRight P ⋙ H) := inferInstance
  have : PreservesColimitsOfShape J
      (DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} B) i ⋙
        ModuleCat.restrictScalars f) :=
    preservesColimitsOfShape_of_natIso (derivedBaseChangeHomologyIso f T α i).symm
  infer_instance

section RingEquivTransport

variable {R : Type t} {S : Type w} [CommRing R] [CommRing S] (e : R ≃+* S)

private lemma restrictScalarsComplex_isEquivalence :
    ((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplex
      (ComplexShape.up ℤ)).IsEquivalence :=
  ((ModuleCat.restrictScalars.{v} e.toRingHom).asEquivalence.mapHomologicalComplex
    (ComplexShape.up ℤ)).isEquivalence_functor

private lemma restrictScalarsLocalizer_isLocalizedEquivalence :
    ((ModuleCat.restrictScalars.{v} e.toRingHom).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
      (ComplexShape.up ℤ)).IsLocalizedEquivalence :=
  have : ((ModuleCat.restrictScalars.{v}
      e.toRingHom).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
        (ComplexShape.up ℤ)).functor.IsEquivalence := restrictScalarsComplex_isEquivalence e
  have : ((ModuleCat.restrictScalars.{v}
      e.toRingHom).mapHomologicalComplexUpToQuasiIsoLocalizerMorphism
        (ComplexShape.up ℤ)).IsInduced :=
    ⟨by
      ext K L g
      exact HomologicalComplex.quasiIso_map_iff_of_preservesHomology g
        (ModuleCat.restrictScalars.{v} e.toRingHom)⟩
  LocalizerMorphism.isLocalizedEquivalence_of_isInduced _

end RingEquivTransport

section UliftTransport

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)

/-- Extension of scalars commutes with the change of the universe of the rings. -/
private def extendScalarsUliftIso :
    ModuleCat.restrictScalars.{max u v w}
        (ULift.ringEquiv.symm.toRingHom : A →+* ULift.{max v w} A) ⋙
      ModuleCat.extendScalars.{u, v, max v (max u w)} f ⋙
      ModuleCat.restrictScalars.{max u v w}
        (ULift.ringEquiv.toRingHom : ULift.{max u w} B →+* B) ≅
    ModuleCat.extendScalars.{max u v w, max u v w, max u v w}
      (f.ulift.{max v w, max u w}) := by
  let eA := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (ULift.ringEquiv.symm : A ≃+* ULift.{max v w} A) :
      ModuleCat.{max u v w} (ULift.{max v w} A) ≌ ModuleCat.{max u v w} A)
  let eB := (ModuleCat.restrictScalarsEquivalenceOfRingEquiv
    (ULift.ringEquiv : ULift.{max u w} B ≃+* B) :
      ModuleCat.{max u v w} B ≌ ModuleCat.{max u v w} (ULift.{max u w} B))
  have adj1 := (eA.toAdjunction.comp
    (ModuleCat.extendRestrictScalarsAdj.{max u w, u, v} f)).comp eB.toAdjunction
  have adj2 := ModuleCat.extendRestrictScalarsAdj.{max u v w, max u v w, max u v w}
    (f.ulift.{max v w, max u w})
  let i : eB.inverse ⋙ ModuleCat.restrictScalars f ⋙ eA.inverse ≅
      ModuleCat.restrictScalars (f.ulift.{max v w, max u w}) :=
    NatIso.ofComponents (fun M ↦ Iso.refl _) (fun _ ↦ rfl)
  exact (Functor.associator _ _ _).symm ≪≫
    Adjunction.leftAdjointUniq (adj1.ofNatIsoRight i) adj2

/-- The cohomology of a functor on derived categories composed with exact functors on both sides. -/
private def mapDerivedCategoryCompHomologyIso {C C' D D' E : Type*} [Category* C] [Category* C']
    [Category* D] [Category* D'] [Category* E] [Abelian C] [Abelian C'] [Abelian D] [Abelian D']
    [HasDerivedCategory C] [HasDerivedCategory C'] [HasDerivedCategory D] [HasDerivedCategory D']
    (G : C ⥤ C') [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
    (T : DerivedCategory C' ⥤ DerivedCategory D)
    (L : D ⥤ D') [L.Additive] [PreservesFiniteLimits L] [PreservesFiniteColimits L]
    (U : D' ⥤ E) (i : ℤ) :
    DerivedCategory.Q ⋙ (G.mapDerivedCategory ⋙ T ⋙ L.mapDerivedCategory) ⋙
        DerivedCategory.homologyFunctor D' i ⋙ U ≅
      G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⋙ T ⋙
        DerivedCategory.homologyFunctor D i ⋙ L ⋙ U :=
  Functor.isoWhiskerLeft (DerivedCategory.Q ⋙ G.mapDerivedCategory ⋙ T)
      (Functor.isoWhiskerRight
        (DCAG.DerivedCategoryHomology.mapDerivedCategoryHomologyIso L i) U) ≪≫
    Functor.isoWhiskerRight (Functor.isoWhiskerRight G.mapDerivedCategoryFactors T)
      (DerivedCategory.homologyFunctor D i ⋙ L ⋙ U)

/-- `extendScalarsUliftIso` on complexes, in the derived category. -/
private def extendComplexUliftIso :
    (ModuleCat.restrictScalars.{max u v w}
        (ULift.ringEquiv.symm : A ≃+* ULift.{max v w} A).toRingHom).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙
      ((ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
      (ModuleCat.restrictScalars.{max u v w}
        (ULift.ringEquiv : ULift.{max u w} B ≃+* B).toRingHom).mapDerivedCategory ≅
    (ModuleCat.extendScalars.{max u v w, max u v w, max u v w}
      (f.ulift.{max v w, max u w})).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q :=
  Functor.isoWhiskerLeft _ (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (Functor.mapDerivedCategoryFactors _) ≪≫
      (Functor.associator _ _ _).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ) ≪≫
        Functor.mapHomologicalComplexCompIso (Iso.refl _) (ComplexShape.up ℤ) ≪≫
        NatIso.mapHomologicalComplex (extendScalarsUliftIso.{u, v, w} f) (ComplexShape.up ℤ))
      DerivedCategory.Q

/-- Let `T` be a left derived functor of extension of scalars along `A → B`. Then extension of
scalars for the rings in a larger universe has a left derived functor with the same cohomology. -/
private theorem exists_isLeftDerivedFunctor_ulift
    (T : DerivedCategory (ModuleCat.{max u v w} A) ⥤ DerivedCategory (ModuleCat.{max u v w} B))
    (α : DerivedCategory.Q ⋙ T ⟶
      (ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [T.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ))] (i : ℤ) :
    ∃ (T' : DerivedCategory (ModuleCat.{max u v w} (ULift.{max v w} A)) ⥤
        DerivedCategory (ModuleCat.{max u v w} (ULift.{max u w} B)))
      (α' : DerivedCategory.Q ⋙ T' ⟶
        (ModuleCat.extendScalars.{max u v w, max u v w, max u v w}
          (f.ulift.{max v w, max u w})).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
            DerivedCategory.Q),
      T'.IsLeftDerivedFunctor α'
        (HomologicalComplex.quasiIso (ModuleCat.{max u v w} (ULift.{max v w} A))
          (ComplexShape.up ℤ)) ∧
      Nonempty (DerivedCategory.Q ⋙ T' ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{max u v w} (ULift.{max u w} B)) i ⋙
            ModuleCat.restrictScalars.{max u v w} (f.ulift.{max v w, max u w}) ≅
        (ModuleCat.restrictScalars.{max u v w}
            (ULift.ringEquiv.symm.toRingHom : A →+* ULift.{max v w} A)).mapHomologicalComplex
          (ComplexShape.up ℤ) ⋙ DerivedCategory.Q ⋙ T ⋙
          DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i ⋙
          ModuleCat.restrictScalars.{max u v w}
            (ULift.ringEquiv.toRingHom : ULift.{max u w} B →+* B) ⋙
          ModuleCat.restrictScalars.{max u v w} (f.ulift.{max v w, max u w})) := by
  let eA : ULift.{max v w} A ≃+* A := ULift.ringEquiv
  let uA := ModuleCat.restrictScalars.{max u v w} eA.symm.toRingHom
  let lB := ModuleCat.restrictScalars.{max u v w} (ULift.ringEquiv (R := B)).toRingHom
  have := restrictScalarsLocalizer_isLocalizedEquivalence.{max u v w} eA.symm
  have := DCAG.Injectives.mapDerivedCategory_isEquivalence lB
  let E := (ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
    (ComplexShape.up ℤ)
  let E' := (ModuleCat.extendScalars.{max u v w, max u v w, max u v w}
    (f.ulift.{max v w, max u w})).mapHomologicalComplex (ComplexShape.up ℤ)
  let Φ := uA.mapHomologicalComplexUpToQuasiIsoLocalizerMorphism (ComplexShape.up ℤ)
  have : Φ.functor.IsEquivalence := restrictScalarsComplex_isEquivalence eA.symm
  let T' := uA.mapDerivedCategory ⋙ T ⋙ lB.mapDerivedCategory
  let α₂ : DerivedCategory.Q ⋙ T ⋙ lB.mapDerivedCategory ⟶
      (E ⋙ DerivedCategory.Q) ⋙ lB.mapDerivedCategory :=
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight α lB.mapDerivedCategory
  have h₂ : (T ⋙ lB.mapDerivedCategory).IsLeftDerivedFunctor α₂
      (HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ)) :=
    inferInstance
  let e₁ := extendComplexUliftIso.{u, v, w} f
  let α' : DerivedCategory.Q ⋙ T' ⟶ E' ⋙ DerivedCategory.Q :=
    DerivedCategory.Q.whiskerLeft (Iso.refl T').inv ≫
      (DerivedCategory.Q.associator uA.mapDerivedCategory (T ⋙ lB.mapDerivedCategory)).inv ≫
      Functor.whiskerRight uA.mapDerivedCategoryFactors.symm.inv (T ⋙ lB.mapDerivedCategory) ≫
      (Φ.functor.associator DerivedCategory.Q (T ⋙ lB.mapDerivedCategory)).hom ≫
      Φ.functor.whiskerLeft α₂ ≫ e₁.hom
  exact ⟨T', α', (LocalizerMorphism.isLeftDerivedFunctor_iff_precomp Φ DerivedCategory.Q
      DerivedCategory.Q uA.mapDerivedCategory uA.mapDerivedCategoryFactors.symm α' α₂ e₁
      (Iso.refl T') rfl).1 h₂, ⟨mapDerivedCategoryCompHomologyIso uA T lB _ i⟩⟩

/-- The functor `K ↦ H^i(B ⊗ᴸ_A K)` preserves filtered colimits. -/
lemma derivedBaseChangeHomology_preservesFilteredColimits_ulift
    (T : DerivedCategory (ModuleCat.{max u v w} A) ⥤ DerivedCategory (ModuleCat.{max u v w} B))
    (α : DerivedCategory.Q ⋙ T ⟶
      (ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [T.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ))]
    {J : Type (max u v w)} [SmallCategory J] [IsFiltered J] (i : ℤ) :
    PreservesColimitsOfShape J
      (DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i) := by
  obtain ⟨T', α', hα', ⟨e⟩⟩ := exists_isLeftDerivedFunctor_ulift f T α i
  have hT' := derivedBaseChangeHomology_preservesFilteredColimits
    (f.ulift.{max v w, max u w}) T' α' (J := J) i
  let uA := ModuleCat.restrictScalars.{max u v w}
    (ULift.ringEquiv.symm : A ≃+* ULift.{max v w} A).toRingHom
  let lB := ModuleCat.restrictScalars.{max u v w}
    (ULift.ringEquiv : ULift.{max u w} B ≃+* B).toRingHom
  let U := ModuleCat.restrictScalars.{max u v w} (f.ulift.{max v w, max u w})
  let G := DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i
  have := restrictScalarsComplex_isEquivalence.{max u v w}
    (ULift.ringEquiv.symm : A ≃+* ULift.{max v w} A)
  have h₁ : PreservesColimitsOfShape J
      (uA.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G ⋙ lB ⋙ U) :=
    preservesColimitsOfShape_of_natIso e
  let eq := (uA.mapHomologicalComplex (ComplexShape.up ℤ)).asEquivalence
  have : PreservesColimitsOfShape J eq.inverse := inferInstance
  have : PreservesColimitsOfShape J (eq.inverse ⋙ eq.functor ⋙ G ⋙ lB ⋙ U) := by
    change PreservesColimitsOfShape J
      (eq.inverse ⋙ uA.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ G ⋙ lB ⋙ U)
    infer_instance
  have h₂ : PreservesColimitsOfShape J (G ⋙ lB ⋙ U) :=
    preservesColimitsOfShape_of_natIso
      ((Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight eq.counitIso (G ⋙ lB ⋙ U) ≪≫ Functor.leftUnitor _)
  have : PreservesColimitsOfShape J lB := ⟨fun {_} ↦ inferInstance⟩
  have : PreservesColimitsOfShape J U := ⟨fun {_} ↦ inferInstance⟩
  have : PreservesColimitsOfShape J (lB ⋙ U) := inferInstance
  have : (lB ⋙ U).ReflectsIsomorphisms := inferInstance
  have : ReflectsColimitsOfShape J (lB ⋙ U) := reflectsColimitsOfShape_of_reflectsIsomorphisms
  exact preservesColimitsOfShape_of_reflects_of_preserves G (lB ⋙ U)

end UliftTransport

/-- The free resolution of a module of size at most `κ` over a ring of size at most `κ`, with `κ`
infinite, has terms of size at most `κ`. -/
private lemma mk_freeResolutionComplex_term_le
    {R : Type u} [CommRing R] (M : ModuleCat.{u} R)
    {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hR : #R ≤ κ) (hM : #M ≤ κ) (n : ℕ) :
    #((ModuleCat.freeResolutionComplex R M).X n) ≤ κ := by
  let Λ := ModuleCat.projectiveResolution R
  let ι := (isProjective (ModuleCat.{u} R)).ι
  have hfree (N : ModuleCat.{u} R) (hN : #N ≤ κ) : #(ι.obj (Λ.F.obj N)) ≤ κ := by
    change #(N →₀ R) ≤ κ
    exact mk_finsupp_le_of_le hκ (by simpa using hN) (by simpa using hR)
  have hker {N P : ModuleCat.{u} R} (g : N ⟶ P) : #(kernel g : ModuleCat.{u} R) ≤ #N :=
    mk_le_of_injective ((ModuleCat.mono_iff_injective (kernel.ι g)).mp inferInstance)
  change #(ι.obj ((Λ.chainComplex M).X n)) ≤ κ
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [mk_congr (ι.mapIso (Λ.chainComplexXZeroIso M)).toLinearEquiv.toEquiv]
    exact hfree M hM
  | one =>
    rw [mk_congr (ι.mapIso (Λ.chainComplexXOneIso M)).toLinearEquiv.toEquiv]
    exact hfree _ ((hker _).trans (hfree M hM))
  | more n _ hn =>
    rw [mk_congr (ι.mapIso (Λ.chainComplexXIso M n)).toLinearEquiv.toEquiv]
    exact hfree _ ((hker _).trans hn)

/-- The extension by zero of a complex with terms of size at most an infinite cardinal `κ` has
terms of size at most `κ`. -/
private lemma mk_extend_term_le
    {R : Type u} [Ring R] {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    (K : HomologicalComplex (ModuleCat.{v} R) c) (e : c.Embedding c')
    {κ : Cardinal.{v}} (hκ : ℵ₀ ≤ κ) (hK : ∀ i, #(K.X i) ≤ κ) (i' : ι') :
    #((K.extend e).X i') ≤ κ := by
  classical
  by_cases hi : ∃ i, e.f i = i'
  · obtain ⟨i, hi⟩ := hi
    rw [mk_congr (K.extendXIso e hi).toLinearEquiv.toEquiv]
    exact hK i
  · have := ModuleCat.subsingleton_of_isZero (K.isZero_extend_X e i' (by simpa using hi))
    rw [mk_eq_one]
    exact one_le_aleph0.trans hκ

section ResolutionComparison

open CategoryTheory.MonoidalCategory

private def extendHomotopyEquiv
    {C : Type*} [Category* C] [HasZeroObject C] [Preadditive C]
    {ι ι' : Type*} {c : ComplexShape ι} {c' : ComplexShape ι'}
    {P Q : HomologicalComplex C c} (h : HomotopyEquiv P Q)
    (e : c.Embedding c') [e.IsRelIff] :
    HomotopyEquiv ((e.extendFunctor C).obj P) ((e.extendFunctor C).obj Q) where
  hom := (e.extendFunctor C).map h.hom
  inv := (e.extendFunctor C).map h.inv
  homotopyHomInvId := by
    rw [← (e.extendFunctor C).map_comp, ← (e.extendFunctor C).map_id]
    exact h.homotopyHomInvId.extend e
  homotopyInvHomId := by
    rw [← (e.extendFunctor C).map_comp, ← (e.extendFunctor C).map_id]
    exact h.homotopyInvHomId.extend e

/-- Let `κ` be an infinite cardinal that bounds the ring, a module and a complex `K`. For a
projective resolution `P` of the module, `H^i(K ⊗ P)` has size at most `κ`. -/
private lemma mk_tensor_projectiveResolution_homology_le
    {R : Type u} [CommRing R] (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (M : ModuleCat.{u} R) {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hR : #R ≤ κ)
    (hM : #M ≤ κ) (hK : ∀ j, #(K.X j) ≤ κ) (i : ℤ) :
    #(((CategoryTheory.MonoidalCategory.tensorRight
      (DCAG.TorAmplitude.FaithfullyFlat.projResComplex M)).obj K).homology i) ≤ κ := by
  let P := (ModuleCat.freeResolution R M).complex.extend ComplexShape.embeddingDownNat
  let e : HomotopyEquiv ((CategoryTheory.MonoidalCategory.tensorLeft K).obj
      ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R)).obj
        (ProjectiveResolution.of M).complex))
      ((CategoryTheory.MonoidalCategory.tensorLeft K).obj P) :=
    TotalTensorComplex.tensorHomotopyEquiv (HomotopyEquiv.refl K)
      (extendHomotopyEquiv
        ((ProjectiveResolution.of M).homotopyEquiv (ModuleCat.freeResolution R M))
        ComplexShape.embeddingDownNat)
  change #(((CategoryTheory.MonoidalCategory.tensorLeft K).obj
    ((ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R)).obj
      (ProjectiveResolution.of M).complex)).homology i) ≤ κ
  rw [mk_congr (e.toHomologyIso i).toLinearEquiv.toEquiv]
  apply (mk_homology_le_mk_term _ i).trans
  apply mk_tensorRight_term_le K P hκ hK
  exact mk_extend_term_le _ _ hκ (mk_freeResolutionComplex_term_le M hκ hR hM)

end ResolutionComparison

/-- If `A`, `B` and the terms of `K` have size at most an infinite cardinal `κ`, then `H^i(B ⊗ᴸ_A
K)` has size at most `κ`, for rings and modules in one universe. -/
private lemma mk_derivedBaseChange_homology_le
    {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B)
    (T : DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (ModuleCat.{u} B))
    (α : DerivedCategory.Q ⋙ T ⟶
      (ModuleCat.extendScalars.{u, u, u} f).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        DerivedCategory.Q)
    [T.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{u} A) (ComplexShape.up ℤ))]
    (K : CochainComplex (ModuleCat.{u} A) ℤ) {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hA : #A ≤ κ) (hB : #B ≤ κ)
    (hK : ∀ j, #(K.X j) ≤ κ) (i : ℤ) :
    #((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj
      (T.obj (DerivedCategory.Q.obj K))) ≤ κ := by
  change #((DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{u} B) i ⋙
    ModuleCat.restrictScalars f).obj K) ≤ κ
  rw [mk_congr ((derivedBaseChangeHomologyIso f T α i).app K).toLinearEquiv.toEquiv]
  exact mk_tensor_projectiveResolution_homology_le K
    ((ModuleCat.restrictScalars f).obj (ModuleCat.of B B)) hκ hA hB hK i

/-- If `A`, `B` and the terms of `K` have size at most an infinite cardinal `κ`, then `H^i(B ⊗ᴸ_A
K)` has size at most `κ`. -/
lemma mk_derivedBaseChange_homology_le_ulift
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] (f : A →+* B)
    (T : DerivedCategory (ModuleCat.{max u v w} A) ⥤ DerivedCategory (ModuleCat.{max u v w} B))
    (α : DerivedCategory.Q ⋙ T ⟶
      (ModuleCat.extendScalars.{u, v, max v (max u w)} f).mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    [T.IsLeftDerivedFunctor α
      (HomologicalComplex.quasiIso (ModuleCat.{max u v w} A) (ComplexShape.up ℤ))]
    (K : CochainComplex (ModuleCat.{max u v w} A) ℤ) {κ : Cardinal.{max u v w}}
    (hκ : ℵ₀ ≤ κ) (hA : lift.{max v w} #A ≤ κ) (hB : lift.{max u w} #B ≤ κ)
    (hK : ∀ j, #(K.X j) ≤ κ) (i : ℤ) :
    #((DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i).obj
      (T.obj (DerivedCategory.Q.obj K))) ≤ κ := by
  have := ModuleCat.additive_extendScalars.{u, v, max v (max u w)} f
  obtain ⟨T', α', hα', ⟨e⟩⟩ := exists_isLeftDerivedFunctor_ulift f T α i
  let uA := ModuleCat.restrictScalars.{max u v w}
    (ULift.ringEquiv.symm : A ≃+* ULift.{max v w} A).toRingHom
  let lB := ModuleCat.restrictScalars.{max u v w}
    (ULift.ringEquiv : ULift.{max u w} B ≃+* B).toRingHom
  let U := ModuleCat.restrictScalars.{max u v w} (f.ulift.{max v w, max u w})
  let G := DerivedCategory.Q ⋙ T ⋙ DerivedCategory.homologyFunctor (ModuleCat.{max u v w} B) i
  have := restrictScalarsComplex_isEquivalence.{max u v w}
    (ULift.ringEquiv.symm : A ≃+* ULift.{max v w} A)
  let F := uA.mapHomologicalComplex (ComplexShape.up ℤ)
  let K' := F.objPreimage K
  let eK := F.objObjPreimageIso K
  have hK' (j : ℤ) : #(K'.X j) ≤ κ := by
    change #((F.obj K').X j) ≤ κ
    exact (mk_congr ((HomologicalComplex.eval _ _ j).mapIso eK).toLinearEquiv.toEquiv).le.trans
      (hK j)
  have hT' := mk_derivedBaseChange_homology_le (f.ulift.{max v w, max u w}) T' α'
    K' hκ (by simpa only [mk_uLift] using hA) (by simpa only [mk_uLift] using hB) hK' i
  let eH := e.app K' ≪≫ (G ⋙ lB ⋙ U).mapIso eK
  change #((G ⋙ lB ⋙ U).obj K) ≤ κ
  rw [← mk_congr eH.toLinearEquiv.toEquiv]
  exact hT'

end DCAG.SubcomplexEnlargement
