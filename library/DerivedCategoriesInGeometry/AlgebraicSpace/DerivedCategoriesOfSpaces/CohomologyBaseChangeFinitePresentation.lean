/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/CohomologyBaseChangeFinitePresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentFinitePresentation
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.AffineHomToStructureSheaf
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeAffineReduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeNoetherian
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperSupportSerre
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.Limits.ModuleNoetherianModel
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RelocalizeDerivedPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RelocalizeDerivedPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RelocalizeDerivedTensor

/-!
# Perfectness of `Rf_*(E ⊗^L 𝒢^•)` for a morphism of finite presentation

Let `f : X ⟶ Y` be a morphism of finite presentation of algebraic spaces, `E` a perfect object of
`D(𝒪_X)` and `𝒢^•` a bounded complex of `𝒪_X`-modules of finite presentation, flat over `Y`, with
support proper over `Y`. Then `Rf_*(E ⊗^L 𝒢^•)` is perfect (Stacks 0A1P).

## Main results

* `AlgebraicGeometry.Space.isPerfect_of_isPerfect_smallEtaleDerivedModulePullback_of_iso`
* `AlgebraicGeometry.Space.derivedTensorPushforwardEtaleBaseChangeIso`
* `AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_derivedTensor_of_relocalize`
* `AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_derivedTensor_single`: the case of a
  module in one degree.
* `AlgebraicGeometry.Space.isPerfect_derivedModulePushforward_derivedTensor`: `Rf_*(E ⊗^L 𝒢^•)` is
  perfect.

## References

* [Stacks Project, Tag 0A1P](https://stacks.math.columbia.edu/tag/0A1P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

section Transport

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Perfectness descends along the derived pullback by an isomorphism.** -/
theorem isPerfect_of_isPerfect_smallEtaleDerivedModulePullback_of_iso
    {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (h : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2)
      ((smallEtaleDerivedModulePullback B S hS e.hom).obj K)) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2) K :=
  isPerfect_of_iso B S hS (isPerfect_smallEtaleDerivedModulePullback e.inv _ h)
    ((smallEtaleDerivedModulePullbackCompIso B S hS e.inv e.hom).app K ≪≫
      (smallEtaleDerivedModulePullbackCongr B S hS e.inv_hom_id).app K ≪≫
      (smallEtaleDerivedModulePullbackIdentityIso B S hS Y).app K)

/-- **`Rf_*(E ⊗^L 𝒢^•)` under an étale base change.** For a cartesian square with `g` étale and
representable, `Lg^* Rf_*(E ⊗^L 𝒢^•) ≅ Rf'_*(L(g')^*E ⊗^L (g')^*𝒢^•)`. -/
def derivedTensorPushforwardEtaleBaseChangeIso {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hg : IsEtale B S hS g.hom) (hrep : yoneda.relativelyRepresentable g.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) :
    (smallEtaleDerivedModulePullback B S hS g).obj
        ((derivedModulePushforward B S hS f).obj
          (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))) ≅
      (derivedModulePushforward B S hS f').obj
        (((smallEtaleDerivedTensor B S hS X').obj
          ((smallEtaleDerivedModulePullback B S hS g').obj E)).obj
          (DerivedCategory.Q.obj (((modulePullback B S hS g').mapHomologicalComplex
            (ComplexShape.up ℤ)).obj G))) :=
  haveI := isIso_smallEtaleDerivedBaseChangeMap_of_isEtale B S hS f g f' g' sq hg hrep
    (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))
  asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w
      (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))) ≪≫
    (derivedModulePushforward B S hS f').mapIso
      ((smallEtaleDerivedPullbackTensorIso g').app (E, DerivedCategory.Q.obj G) ≪≫
        ((smallEtaleDerivedTensor B S hS X').obj
          ((smallEtaleDerivedModulePullback B S hS g').obj E)).mapIso
          (smallEtaleDerivedModulePullbackObjQIsoOfIsEtale g'
            (isEtale_of_isPullback B S hS f' g' g f sq.flip hg) G))

/-- **`Rf_*(E ⊗^L ℱ[n])` under an étale base change.** For a cartesian square with `g` étale and
representable, `Lg^* Rf_*(E ⊗^L ℱ[n]) ≅ Rf'_*(L(g')^*E ⊗^L (g')^*ℱ[n])`. -/
def derivedTensorPushforwardSingleEtaleBaseChangeIso {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hg : IsEtale B S hS g.hom) (hrep : yoneda.relativelyRepresentable g.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (F : Modules.{u, u} B S hS X.1 X.2) (n : ℤ) :
    (smallEtaleDerivedModulePullback B S hS g).obj
        ((derivedModulePushforward B S hS f).obj
          (((smallEtaleDerivedTensor B S hS X).obj E).obj
            ((DerivedCategory.singleFunctor _ n).obj F))) ≅
      (derivedModulePushforward B S hS f').obj
        (((smallEtaleDerivedTensor B S hS X').obj
          ((smallEtaleDerivedModulePullback B S hS g').obj E)).obj
          ((DerivedCategory.singleFunctor _ n).obj ((modulePullback B S hS g').obj F))) :=
  haveI := modulePullback_additive g'
  (smallEtaleDerivedModulePullback B S hS g).mapIso ((derivedModulePushforward B S hS f).mapIso
      (((smallEtaleDerivedTensor B S hS X).obj E).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ n).app F))) ≪≫
    derivedTensorPushforwardEtaleBaseChangeIso sq hg hrep E _ ≪≫
    (derivedModulePushforward B S hS f').mapIso
      (((smallEtaleDerivedTensor B S hS X').obj _).mapIso
        (DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
            (modulePullback B S hS g') (ComplexShape.up ℤ) n).app F) ≪≫
          ((DerivedCategory.singleFunctorIsoCompQ _ n).app _).symm))

end Transport

section Relocalize

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS) {X Y : AlgebraicSpaces B T hT} (f : X ⟶ Y)

/-- **Perfectness of a derived direct image descends along the relocalization.** For a morphism
`f : X ⟶ Y` of algebraic spaces over `T` and its lower-shriek extension `Λ f` over `S`,
`Rf_*(E ⊗^L K)` is perfect as soon as `R(Λ f)_*(ρE ⊗^L ρK)` is. -/
theorem isPerfect_derivedModulePushforward_derivedTensor_of_relocalize
    (E K : DerivedCategory (Modules.{u, u} B T hT X.1 X.2))
    (h : RingedSite.IsPerfect (smallEtaleRingedSite B S hS (relocalizeSpace B hT hS g Y).1
        (relocalizeSpace B hT hS g Y).2)
      ((derivedModulePushforward B S hS (relocalizeHom B hT hS g f)).obj
        (((smallEtaleDerivedTensor B S hS (relocalizeSpace B hT hS g X)).obj
          ((relocalizeDerivedFunctor B hT hS g X.1 X.2).obj E)).obj
          ((relocalizeDerivedFunctor B hT hS g X.1 X.2).obj K)))) :
    RingedSite.IsPerfect (smallEtaleRingedSite B T hT Y.1 Y.2)
      ((derivedModulePushforward B T hT f).obj
        (((smallEtaleDerivedTensor B T hT X).obj E).obj K)) := by
  refine (isPerfect_relocalizeDerivedFunctor_obj_iff B hT hS g Y.1 Y.2 _).1 ?_
  refine isPerfect_of_iso B S hS h ?_
  exact ((derivedModulePushforward B S hS (relocalizeHom B hT hS g f)).mapIso
      (relocalizeDerivedTensorObjIso B hT hS g X.1 X.2 E K)).symm ≪≫
    (relocalizeDerivedPushforwardObjIso B hT hS g f _).symm

end Relocalize

section NoetherianModel

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Stacks 0A1K for a module in one degree.** For a cartesian square with `f` quasi-compact and
quasi-separated, `E ∈ D_QCoh(𝒪_X)` and a quasi-coherent `𝒪_X`-module `ℱ` flat over `Y`,
`Lg^*Rf_*(E ⊗^L ℱ[n]) ≅ Rf'_*(L(g')^*E ⊗^L (g')^*ℱ[n])`. -/
theorem nonempty_derivedTensorPushforwardSingleBaseChangeIso {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'} {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E) (F : Modules.{u, u} B S hS X.1 X.2)
    (hF : F.IsQuasicoherentOnSite) (hflat : IsFlatOver B S hS X.2 f.hom F) (n : ℤ) :
    Nonempty ((smallEtaleDerivedModulePullback B S hS g).obj
        ((derivedModulePushforward B S hS f).obj
          (((smallEtaleDerivedTensor B S hS X).obj E).obj
            ((DerivedCategory.singleFunctor _ n).obj F))) ≅
      (derivedModulePushforward B S hS f').obj
        (((smallEtaleDerivedTensor B S hS X').obj
          ((smallEtaleDerivedModulePullback B S hS g').obj E)).obj
          ((DerivedCategory.singleFunctor _ n).obj ((modulePullback B S hS g').obj F)))) := by
  have h := isIso_smallEtaleDerivedBaseChangeComp_derivedTensor sq hfqc hfqs E hE
    ((HomologicalComplex.single (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
      (ComplexShape.up ℤ) n).obj F)
    ⟨n, fun i hi ↦ HomologicalComplex.isZero_single_obj_X _ _ _ _ hi.ne'⟩
    (fun m ↦ HomologicalComplex.prop_single_obj_X _ SheafOfModules.IsQuasicoherentOnSite
      (fun _ ↦ SheafOfModules.IsQuasicoherentOnSite.of_isZero)
      (fun _ _ ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso) hF m n)
    (fun m ↦ HomologicalComplex.prop_single_obj_X _ (fun N ↦ IsFlatOver B S hS X.2 f.hom N)
      (fun _ ↦ isFlatOver_of_isZero B S hS f) (fun _ _ ↦ IsFlatOver.of_iso B S hS X.2) hflat m n)
  have := modulePullback_additive g'
  exact ⟨(smallEtaleDerivedModulePullback B S hS g).mapIso
      ((derivedModulePushforward B S hS f).mapIso
        (((smallEtaleDerivedTensor B S hS X).obj E).mapIso
          ((DerivedCategory.singleFunctorIsoCompQ _ n).app F))) ≪≫
    @asIso _ _ _ _ _ h ≪≫
    (derivedModulePushforward B S hS f').mapIso
      (((smallEtaleDerivedTensor B S hS X').obj _).mapIso
        (DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex
            (modulePullback B S hS g') (ComplexShape.up ℤ) n).app F) ≪≫
          ((DerivedCategory.singleFunctorIsoCompQ _ n).app _).symm))⟩

/-- **The Noetherian case for a module in one degree.** Let `f : X ⟶ Y` be locally of finite type,
quasi-compact and quasi-separated with `Y` Noetherian, `E` perfect and `ℱ` a coherent `𝒪_X`-module,
flat over `Y` with support proper over `Y`. Then `Rf_*(E ⊗^L ℱ[n])` is perfect. -/
theorem isPerfect_derivedModulePushforward_derivedTensor_single_of_isNoetherian
    {X Y : AlgebraicSpaces B S hS}
    (hY : IsNoetherian B S hS Y.1) (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f.hom)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : IsCoherent B S hS X.1 X.2 F)
    (hflat : IsFlatOver B S hS X.2 f.hom F)
    (hsupp : HasProperSupport B S hS X.2 Y.2 f.hom hf ((SheafOfModules.toSheaf _).obj F)) (n : ℤ) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj
          ((DerivedCategory.singleFunctor _ n).obj F))) := by
  have := Fact.mk <| hasEtaleLocalProperty_isLocallyNoetherian_of_isLocallyOfFiniteType B S hS
    X.2 Y.2 f.hom hf hY.2.2
  let G :=
    (HomologicalComplex.single (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
      (ComplexShape.up ℤ) n).obj F
  refine isPerfect_of_iso B S hS (isPerfect_derivedModulePushforward_tensor_of_isNoetherian hY f
    hf hfqc hfqs E hE G ((Set.finite_singleton n).subset fun i hi ↦ Classical.byContradiction
      fun h ↦ hi (HomologicalComplex.isZero_single_obj_X _ _ _ _ h)) ?_ ?_ ?_)
    ((derivedModulePushforward B S hS f).mapIso
      (((smallEtaleDerivedTensor B S hS X).obj E).mapIso
        ((DerivedCategory.singleFunctorIsoCompQ _ n).app F).symm))
  · exact fun m ↦ HomologicalComplex.prop_single_obj_X _ (fun N ↦ IsCoherent B S hS X.1 X.2 N)
      (fun _ ↦ IsCoherent.of_isZero B S hS X.1 X.2) (fun _ _ ↦ isCoherent_of_iso B S hS X.2) hF m n
  · exact fun m ↦ HomologicalComplex.prop_single_obj_X _ (fun N ↦ IsFlatOver B S hS X.2 f.hom N)
      (fun _ ↦ isFlatOver_of_isZero B S hS f) (fun _ _ ↦ IsFlatOver.of_iso B S hS X.2) hflat m n
  · let P : ObjectProperty (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
      fun N ↦ HasProperSupport B S hS X.2 Y.2 f.hom hf ((SheafOfModules.toSheaf _).obj N)
    exact fun m ↦ HomologicalComplex.prop_single_obj_X _ P
      (fun _ ↦ hasProperSupport_of_isZero B S hS _ _ _ _)
      (fun _ _ ↦ hasProperSupport_of_iso Y.2 _ _) hsupp m n

/-- **The Noetherian case carried along a base change.** Let `f₀ : X₀ ⟶ Y₀` be of finite
presentation with `Y₀` affine and Noetherian, `ℱ₀` an `𝒪_{X₀}`-module of finite presentation, flat
over `Y₀` with support proper over `Y₀`, and `X₁ = X₀ ×_{Y₀} Y₁` for an affine `Y₁`. Then
`Rf₁_*(E₁ ⊗^L a^*ℱ₀[n])` is perfect for every perfect `E₁` on `X₁`. -/
theorem isPerfect_derivedModulePushforward_derivedTensor_single_of_noetherianModel
    {X₀ X₁ Y₀ Y₁ : AlgebraicSpaces B S hS}
    (hY₀ : IsNoetherian B S hS Y₀.1) (hY₀a : IsAffineSpace B S hS Y₀.1)
    (hY₁ : IsAffineSpace B S hS Y₁.1) (f₀ : X₀ ⟶ Y₀) (hf₀ : IsFinitePresentation B S hS f₀.hom)
    (F₀ : Modules.{u, u} B S hS X₀.1 X₀.2) (hF₀ : F₀.IsFinitePresentationOnSite)
    (hflat : IsFlatOver B S hS X₀.2 f₀.hom F₀)
    (hsupp : HasProperSupport B S hS X₀.2 Y₀.2 f₀.hom
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf₀.1)
      ((SheafOfModules.toSheaf _).obj F₀))
    (y : Y₁ ⟶ Y₀) (f₁ : X₁ ⟶ Y₁) (a : X₁ ⟶ X₀) (sq : IsPullback a f₁ f₀ y) (n : ℤ)
    (E₁ : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X₁)))
    (hE₁ : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X₁.1 X₁.2) E₁) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y₁.1 Y₁.2)
      ((derivedModulePushforward B S hS f₁).obj
        (((smallEtaleDerivedTensor B S hS X₁).obj E₁).obj
          ((DerivedCategory.singleFunctor _ n).obj ((modulePullback B S hS a).obj F₀)))) := by
  have hft₀ := isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf₀.1
  have hf₁ : IsFinitePresentation B S hS f₁.hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hf₀
  have hX₀qc := isQuasiCompactSpace_of_isQuasiCompact_hom_of_isAffineSpace B S hS f₀ hf₀.2.1 hY₀a
  have hX₀qs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated_hom_of_isAffineSpace B S hS
    f₀ hf₀.2.2 hY₀a
  have hX₁qc := isQuasiCompactSpace_of_isQuasiCompact_hom_of_isAffineSpace B S hS f₁ hf₁.2.1 hY₁
  have hX₁qs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated_hom_of_isAffineSpace B S hS
    f₁ hf₁.2.2 hY₁
  have ha : IsAffineHom B S hS a.hom :=
    IsAffineHom.of_isPullback (AlgebraicSpaces.isPullback_hom _ _ _ sq.flip)
      (isAffineHom_of_isAffineSpace B S hS y.hom hY₁ hY₀a)
  have := Fact.mk <| hasEtaleLocalProperty_isLocallyNoetherian_of_isLocallyOfFiniteType B S hS
    X₀.2 Y₀.2 f₀.hom hft₀ hY₀.2.2
  refine isPerfect_derivedModulePushforward_derivedTensor_of_affineHom f₁ a ha hX₁qc hX₁qs hX₀qc
    hX₀qs _ (fun P₀ hP₀ ↦ ?_) E₁ hE₁
  have hF₀c := (isCoherent_iff_isFinitePresentationOnSite B S hS X₀.1 X₀.2 F₀).2 hF₀
  obtain ⟨e⟩ := nonempty_derivedTensorPushforwardSingleBaseChangeIso sq hf₀.2.1 hf₀.2.2 P₀
    (qcohDerived_of_isPerfect_derivedCategoryB X₀ P₀ hP₀) F₀ hF₀c.toIsQuasicoherentOnSite hflat n
  exact isPerfect_of_iso B S hS (isPerfect_smallEtaleDerivedModulePullback y _
    (isPerfect_derivedModulePushforward_derivedTensor_single_of_isNoetherian hY₀ f₀ hft₀
      hf₀.2.1 hf₀.2.2 P₀ hP₀ F₀ hF₀c hflat hsupp n)) e

end NoetherianModel

section SpecBase

variable {B : BigFppfSite.{u}} {A : Type u} [CommRing A] {hA : B.Contains (Spec (.of A))}

/-- **Stacks 0A1P over the spectrum of a ring, for a module in one degree.** Let `f : X ⟶ Spec A`
be of finite presentation, `E` perfect on `X` and `ℱ` an `𝒪_X`-module of finite presentation,
flat over `Spec A` with support proper over `Spec A`. Then `Rf_*(E ⊗^L ℱ[n])` is perfect. -/
theorem isPerfect_derivedModulePushforward_derivedTensor_single_of_specBase
    {X : AlgebraicSpaces B (Spec (.of A)) hA}
    (f : X ⟶ schemeSpace (Over.mk (𝟙 (B.obj hA))))
    (hf : IsFinitePresentation B (Spec (.of A)) hA f.hom)
    (E : DerivedCategory (Modules.{u, u} B (Spec (.of A)) hA X.1 X.2))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B (Spec (.of A)) hA X.1 X.2) E)
    (F : Modules.{u, u} B (Spec (.of A)) hA X.1 X.2) (hF : F.IsFinitePresentation)
    (hflat : IsFlatOver B (Spec (.of A)) hA X.2 f.hom F)
    (hsupp : HasProperSupport B (Spec (.of A)) hA X.2 (schemeSpace (Over.mk (𝟙 (B.obj hA)))).2
      f.hom (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B _ hA hf.1)
      ((SheafOfModules.toSheaf _).obj F)) (n : ℤ) :
    RingedSite.IsPerfect (smallEtaleRingedSite B (Spec (.of A)) hA
        (schemeSpace (Over.mk (𝟙 (B.obj hA)))).1 (schemeSpace (Over.mk (𝟙 (B.obj hA)))).2)
      ((derivedModulePushforward B (Spec (.of A)) hA f).obj
        (((smallEtaleDerivedTensor B (Spec (.of A)) hA X).obj E).obj
          ((DerivedCategory.singleFunctor _ n).obj F))) := by
  obtain ⟨A₀, _, _, _, hA₀, g, hg, Y₀, y, X₀, f₀, hf₀, F₀, a, hY₀a, -, hY₀N, -, hF₀q, hF₀fp,
    hF₀flat, hF₀supp, hpb, ⟨eF⟩⟩ := exists_noetherianProductModel B X.2 f.hom hf F hF hflat hsupp
  refine isPerfect_derivedModulePushforward_derivedTensor_of_relocalize B hA hA₀ g f E
    ((DerivedCategory.singleFunctor _ n).obj F) ?_
  let bh := relocalizeBaseHom B hA hA₀ g
  let y₁ := bh ≫ schemeSpaceMap y
  have hst : relocalizeHom B hA hA₀ g f ≫ bh =
      ObjectProperty.homMk (OverShriek.viewStructureMap g X.1) :=
    ObjectProperty.hom_ext _ (relocalizeHom_comp_relocalizeBaseHom B hA hA₀ g X.2 f)
  have hsq₀ : IsPullback (𝟙 _) (relocalizeHom B hA hA₀ g f)
      (ObjectProperty.homMk (OverShriek.viewStructureMap g X.1)) bh :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, hst]⟩
  have sq₁ : IsPullback a (relocalizeHom B hA hA₀ g f) f₀ y₁ := by
    simpa only [Category.id_comp] using hsq₀.paste_horiz hpb
  have : IsAffine ((BigFppfOver.toScheme B (Spec (.of A₀)) hA₀).obj (Over.mk g)) :=
    inferInstanceAs (IsAffine (Spec (.of A)))
  have hY₁ : IsAffineSpace B (Spec (.of A₀)) hA₀
      (relocalizeSpace B hA hA₀ g (schemeSpace (Over.mk (𝟙 (B.obj hA))))).1 :=
    (isAffineSpace_yoneda B _ hA₀ (Over.mk g) inferInstance).of_iso
      ((ObjectProperty.ι _).mapIso (asIso bh).symm)
  have hY₀ : IsAffineSpace B (Spec (.of A₀)) hA₀ (schemeSpace Y₀).1 :=
    isAffineSpace_yoneda B _ hA₀ Y₀ hY₀a
  have hP := isPerfect_derivedModulePushforward_derivedTensor_single_of_noetherianModel
    hY₀N hY₀ hY₁ f₀ hf₀ F₀ hF₀fp hF₀flat hF₀supp y₁ (relocalizeHom B hA hA₀ g f)
    a sq₁ n _ (isPerfect_relocalizeDerivedFunctor_obj B hA hA₀ g X.1 X.2 E hE)
  refine isPerfect_of_iso B _ hA₀ hP ((derivedModulePushforward B _ hA₀ _).mapIso
    (((smallEtaleDerivedTensor B _ hA₀ _).obj _).mapIso ?_))
  exact (DerivedCategory.singleFunctor _ n).mapIso eF.symm ≪≫
    ((relocalizeDerivedFunctorSingleIso B hA hA₀ g X.1 X.2 n).app F).symm

end SpecBase

section SchemeBase

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {A : Type u} [CommRing A]
  {hA : B.Contains (Spec (.of A))}

/-- **Stacks 0A1P over the spectrum of a ring of the site, for a module in one degree.** Let
`f : X ⟶ h_{(Spec A, g)}` be of finite presentation, `E` perfect on `X` and `ℱ` an
`𝒪_X`-module of finite presentation, flat over `h_{(Spec A, g)}` with support proper over it.
Then `Rf_*(E ⊗^L ℱ[n])` is perfect. -/
theorem isPerfect_derivedModulePushforward_derivedTensor_single_of_schemeBase
    (g : B.obj hA ⟶ B.obj hS) {X : AlgebraicSpaces B S hS}
    (f : X ⟶ schemeSpace (Over.mk g)) (hf : IsFinitePresentation B S hS f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsFinitePresentation)
    (hflat : IsFlatOver B S hS X.2 f.hom F)
    (hsupp : HasProperSupport B S hS X.2 (schemeSpace (Over.mk g)).2 f.hom
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.1)
      ((SheafOfModules.toSheaf _).obj F)) (n : ℤ) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS (schemeSpace (Over.mk g)).1
        (schemeSpace (Over.mk g)).2)
      ((derivedModulePushforward B S hS f).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj
          ((DerivedCategory.singleFunctor _ n).obj F))) := by
  obtain ⟨XT, e, he⟩ := exists_relocalizeSpace_iso B hA hS g X f
  have hft := isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.1
  have hfT := (isFinitePresentation_iff_of_relocalizeSpace_iso e he).1 hf
  obtain ⟨hFT, hFTflat, hFTsupp⟩ :=
    (coefficientConditions_iff_of_relocalizeSpace_iso e he hft F).1 ⟨hF, hflat, hsupp⟩
  let ρ := relocalizeDerivedEquivalence B hA hS g XT.1 XT.2
  let ET := ρ.inverse.obj ((smallEtaleDerivedModulePullback B S hS e.hom).obj E)
  have hET : RingedSite.IsPerfect (smallEtaleRingedSite B _ hA XT.1 XT.2) ET :=
    (isPerfect_relocalizeDerivedEquivalence_inverse_obj_iff B hA hS g XT.1 XT.2 _).2
      (isPerfect_smallEtaleDerivedModulePullback e.hom E hE)
  have hT := isPerfect_derivedModulePushforward_derivedTensor_single_of_specBase
    (toFinalHom B hA XT) hfT ET hET (relocalizeSpaceModule e F) hFT hFTflat hFTsupp n
  have hρ := isPerfect_relocalizeDerivedFunctor_obj B hA hS g _ _ _ hT
  let bh := relocalizeBaseHom B hA hS g
  have : IsIso bh.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map bh))
  have sq : IsPullback e.hom (relocalizeHom B hA hS g (toFinalHom B hA XT)) f bh :=
    IsPullback.of_horiz_isIso ⟨he⟩
  refine isPerfect_of_isPerfect_smallEtaleDerivedModulePullback_of_iso (asIso bh) _
    (isPerfect_of_iso B S hS hρ ?_)
  exact relocalizeDerivedPushforwardObjIso B hA hS g (toFinalHom B hA XT) _ ≪≫
    (derivedModulePushforward B S hS _).mapIso
      (relocalizeDerivedTensorObjIso B hA hS g XT.1 XT.2 ET _ ≪≫
        ((smallEtaleDerivedTensor B S hS _).mapIso (ρ.counitIso.app _)).app _ ≪≫
        ((smallEtaleDerivedTensor B S hS _).obj _).mapIso
          ((relocalizeDerivedFunctorSingleIso B hA hS g XT.1 XT.2 n).app _ ≪≫
            (DerivedCategory.singleFunctor _ n).mapIso
              ((relocalizeModulesEquivalence B hA hS g XT.1 XT.2).counitIso.app _))) ≪≫
    (derivedTensorPushforwardSingleEtaleBaseChangeIso sq (isEtale_of_isIso B S hS bh.hom)
      (Functor.relativelyRepresentable.of_isIso yoneda bh.hom) E F n).symm

end SchemeBase

section Main

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

variable (V : SmallEtale B S hS Y.1)
  [IsAffine ((SmallEtale.toOver B S hS Y.1).obj V).left.obj]

/-- The spectrum of the ring of global functions of an affine étale chart is in the site. -/
theorem contains_affineChartSpec :
    B.Contains (Spec (.of Γ(((SmallEtale.toOver B S hS Y.1).obj V).left.obj, ⊤))) :=
  lt_of_eq_of_lt (Scheme.size_congr ((SmallEtale.toOver B S hS Y.1).obj V).left.obj.isoSpec).symm
    ((SmallEtale.toOver B S hS Y.1).obj V).left.property

/-- The spectrum of the ring of global functions of an affine étale chart, over `S`. -/
noncomputable def affineChartSpecBase :
    B.obj (contains_affineChartSpec V) ⟶ B.obj hS :=
  (ObjectProperty.isoMk _ ((SmallEtale.toOver B S hS Y.1).obj V).left.obj.isoSpec.symm).hom ≫
    ((SmallEtale.toOver B S hS Y.1).obj V).hom

/-- **An affine étale chart, read over the spectrum of its ring of global functions**: the
algebraic space `h_{(Spec Γ(V), g)}` is isomorphic to the chart. -/
noncomputable def affineChartSpecIso :
    schemeSpace (Over.mk (affineChartSpecBase V)) ≅ chartSpace B S hS Y V :=
  (schemeSpaceFunctor B S hS).mapIso (Over.isoMk
    (ObjectProperty.isoMk _ ((SmallEtale.toOver B S hS Y.1).obj V).left.obj.isoSpec.symm) rfl)

omit [IsAffine ((SmallEtale.toOver B S hS Y.1).obj V).left.obj] in
/-- **Stacks 0A1P, the perfectness, for a module in one degree.** For `f : X ⟶ Y` of finite
presentation, a perfect `E` and an `𝒪_X`-module `ℳ` of finite presentation, flat over `Y`, with
support proper over `Y`, `Rf_*(E ⊗^L ℳ[n])` is perfect. -/
theorem isPerfect_derivedModulePushforward_derivedTensor_single (f : X ⟶ Y)
    (hf : IsFinitePresentation B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (M : Modules.{u, u} B S hS X.1 X.2) (hMfp : M.IsFinitePresentation)
    (hMflat : IsFlatOver B S hS X.2 f.hom M)
    (hMsupp : HasProperSupport B S hS X.2 Y.2 f.hom
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.1)
      ((SheafOfModules.toSheaf _).obj M)) (n : ℤ) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj
          ((DerivedCategory.singleFunctor _ n).obj M))) := by
  have hft := isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.1
  refine isPerfect_of_forall_isAffineChart_smallEtaleDerivedModulePullback _ fun V hV ↦ ?_
  have : IsAffine ((SmallEtale.toOver B S hS Y.1).obj V).left.obj := hV
  let h := affineChartSpecIso V
  let j := h.hom ≫ chartToSpace B S hS Y V
  have hj : IsEtale B S hS j.hom :=
    isEtale_comp B S hS (isEtale_of_isIso B S hS h.hom.hom) (isEtale_chartToSpace B S hS Y V)
  have hjrep : yoneda.relativelyRepresentable j.hom :=
    MorphismProperty.comp_mem _ _ _ (Functor.relativelyRepresentable.of_isIso yoneda h.hom.hom)
      (relativelyRepresentable_chartToSpace B S hS Y V)
  refine isPerfect_of_isPerfect_smallEtaleDerivedModulePullback_of_iso h _ ?_
  have sq := IsPullback.of_hasPullback f j
  have hfp' : IsFinitePresentation B S hS (pullback.snd f j).hom :=
    (isFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback sq hf
  obtain ⟨h₁, h₂, h₃⟩ := modulePullback_coefficient_conditions sq hft M hMfp hMflat hMsupp
  have hP := isPerfect_derivedModulePushforward_derivedTensor_single_of_schemeBase
    (affineChartSpecBase V) (pullback.snd f j) hfp'
    ((smallEtaleDerivedModulePullback B S hS (pullback.fst f j)).obj E)
    (isPerfect_smallEtaleDerivedModulePullback _ E hE) _ h₁ h₂ h₃ n
  exact isPerfect_of_iso B S hS hP
    ((derivedTensorPushforwardSingleEtaleBaseChangeIso sq hj hjrep E M n).symm ≪≫
      ((smallEtaleDerivedModulePullbackCompIso B S hS h.hom (chartToSpace B S hS Y V)).app _).symm)

omit [IsAffine ((SmallEtale.toOver B S hS Y.1).obj V).left.obj] in
/-- **Stacks 0A1P, the perfectness.** For `f : X ⟶ Y` of finite presentation, `E` perfect and `𝒢^•`
a bounded complex of modules of finite presentation, flat over `Y` with support proper over `Y`,
`Rf_*(E ⊗^L 𝒢^•)` is perfect. -/
theorem isPerfect_derivedModulePushforward_derivedTensor (f : X ⟶ Y)
    (hf : IsFinitePresentation B S hS f.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) E)
    (G : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ)
    (hGb : {i : ℤ | ¬ IsZero (G.X i)}.Finite) (hGfp : ∀ n, (G.X n).IsFinitePresentation)
    (hGflat : ∀ n, IsFlatOver B S hS X.2 f.hom (G.X n))
    (hGsupp : ∀ n, HasProperSupport B S hS X.2 Y.2 f.hom
      (isLocallyOfFiniteType_of_isLocallyOfFinitePresentation B S hS hf.1)
      ((SheafOfModules.toSheaf _).obj (G.X n))) :
    RingedSite.IsPerfect (smallEtaleRingedSite B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj
        (((smallEtaleDerivedTensor B S hS X).obj E).obj (DerivedCategory.Q.obj G))) :=
  isPerfect_derivedModulePushforward_derivedTensor_of_single f E G hGb fun n ↦
    isPerfect_derivedModulePushforward_derivedTensor_single f hf E hE (G.X n) (hGfp n) (hGflat n)
      (hGsupp n) n

end Main

end AlgebraicGeometry.Space
