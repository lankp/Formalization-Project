/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CountablyGenerated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentChartSectionsFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FlatAffineCohomologyBaseChangeMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleAffinePushforwardExactness
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.AbsolutelyQuasiSeparatedAffine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardInduction
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineDerivedPushforwardCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteDirectImageChartFiniteness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.NormInvertible.Recognition

/-!
# Direct and inverse images of countably generated modules

The restriction of a countably generated quasi-coherent module along an étale morphism is countably
generated, and so is its direct image along an affine morphism locally of finite type.  The derived
direct image along a morphism locally of finite type of Noetherian algebraic spaces preserves the
complexes with countably generated cohomology.

## Main results

* `AlgebraicGeometry.Space.IsCountablyGenerated.etaleModulePullback`: étale restriction.
* `AlgebraicGeometry.Space.IsCountablyGenerated.modulePushforward`: affine direct image.
* `AlgebraicGeometry.Space.derivedCategoryB_isCountablyGenerated_derivedPushforward`: the derived
  direct image.

## References

* [Lan26c, Lemma A.4]
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08GE, 08GP, 08JK.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- A module isomorphic to a countably generated module is countably generated. -/
theorem IsCountablyGenerated.of_iso {F G : Modules.{u, u} B S hS X.1 X.2}
    (hF : IsCountablyGenerated F) (e : F ≅ G) : IsCountablyGenerated G :=
  have : Epi e.hom := (inferInstance : IsIso e.hom).epi_of_iso
  hF.of_epi e.hom ((SheafOfModules.isQuasicoherentOnSite _).prop_of_iso e hF.isQuasicoherentOnSite)

/-- The restriction of a countably generated module along an étale morphism is countably
generated: its sections over a chart of the source are those over the composite chart. -/
theorem IsCountablyGenerated.etaleModulePullback {F : Modules.{u, u} B S hS Y.1 Y.2}
    (hF : IsCountablyGenerated F) (f : X ⟶ Y) (hf : IsEtale B S hS f.hom) :
    IsCountablyGenerated ((etaleModulePullback B S hS f hf).obj F) where
  isQuasicoherentOnSite :=
    isQuasicoherentOnSite_etaleModulePullback B S hS f hf F hF.isQuasicoherentOnSite
  countablyGenerated V hV :=
    have : IsAffine (chartScheme ((smallEtalePostcomp B S hS f hf).obj V)) := hV
    hF.countablyGenerated ((smallEtalePostcomp B S hS f hf).obj V)

/-- A quasi-coherent module is countably generated if its restrictions to the affine schemes étale
over the space are. -/
theorem IsCountablyGenerated.of_forall_chartToSpace {F : Modules.{u, u} B S hS X.1 X.2}
    (hF : F.IsQuasicoherentOnSite)
    (h : ∀ V : SmallEtale B S hS X.1, IsAffine (chartScheme V) →
      IsCountablyGenerated ((Space.etaleModulePullback B S hS (chartToSpace B S hS X V)
        (isEtale_chartToSpace B S hS X V)).obj F)) : IsCountablyGenerated F where
  isQuasicoherentOnSite := hF
  countablyGenerated V hV :=
    let W : SmallEtale B S hS (chartSpace B S hS X V).1 :=
      idEtaleChart B S hS ((SmallEtale.toOver B S hS X.1).obj V)
    have : IsAffine (chartScheme W) := hV
    (h V hV).countablyGenerated W

/-- For an affine morphism `f : X ⟶ Y` locally of finite type and an affine chart `V` of `Y`, the
functions on `V ×_Y X` are an algebra of finite type over those on `V`. -/
theorem finiteType_smallBaseChangeChartRingHom (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (hft : IsLocallyOfFiniteType B S hS f.hom) (hrep : yoneda.relativelyRepresentable f.hom)
    (V : SmallEtale B S hS Y.1) (hV : IsAffine (chartScheme V)) :
    (smallBaseChangeChartRingHom B S hS f hrep V).FiniteType := by
  let P : AlgebraicSpaces B S hS :=
    ⟨yoneda.obj (hrep.pullback V.1.hom), isAlgebraicSpace_yoneda B S hS _⟩
  let p : P ⟶ chartSpace B S hS Y V := ObjectProperty.homMk (yoneda.map (hrep.snd V.1.hom))
  have sq : IsPullback (ObjectProperty.homMk (hrep.fst V.1.hom) : P ⟶ X) p f
      (chartToSpace B S hS Y V) :=
    IsPullback.of_map_of_faithful (ObjectProperty.ι _) (hrep.isPullback V.1.hom)
  have hft' : IsLocallyOfFiniteType B S hS p.hom :=
    (isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq hft
  have hp : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (hrep.snd V.1.hom)) :=
    locallyOfFiniteType_toScheme_map_of_chart B S hS hft' (𝟙 _)
      (idEtaleChart B S hS (hrep.pullback V.1.hom)).2 (Category.id_comp _).symm
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj V.obj.left) := hV
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (hrep.pullback V.1.hom)) :=
    isAffine_smallBaseChange_obj B S hS f hrep hf V hV
  rw [smallBaseChangeChartRingHom_eq]
  exact (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)).1 hp

/-- **The direct image of a countably generated module along an affine morphism locally of finite
type is countably generated.** -/
theorem IsCountablyGenerated.modulePushforward {F : Modules.{u, u} B S hS X.1 X.2}
    (hF : IsCountablyGenerated F) (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (hft : IsLocallyOfFiniteType B S hS f.hom) :
    IsCountablyGenerated ((modulePushforward B S hS f).obj F) where
  isQuasicoherentOnSite :=
    isQuasicoherentOnSite_modulePushforward_of_isAffineHom B S hS f hf F hF.isQuasicoherentOnSite
  countablyGenerated V hV := by
    have hrep := relativelyRepresentable_of_isAffineHom B S hS f hf
    let V' := (smallBaseChange B S hS f hrep).obj V
    let e := (modulePushforwardChartIso B S hS f hrep).app F
    let : Algebra (chartRing B S hS Y.1 Y.2 V) (chartRing B S hS X.1 X.2 V') :=
      (smallBaseChangeChartRingHom B S hS f hrep V).toAlgebra
    have : Algebra.FiniteType (chartRing B S hS Y.1 Y.2 V) (chartRing B S hS X.1 X.2 V') :=
      finiteType_smallBaseChangeChartRingHom f hf hft hrep V hV
    have : IsAffine (chartScheme V') := isAffine_smallBaseChange_obj B S hS f hrep hf V hV
    let : Module (chartRing B S hS Y.1 Y.2 V) (F.val.obj (op V')) :=
      (((smallBaseChangeModulePushforward.{u, u} B S hS f hrep).obj F).val.obj (op V)).isModule
    have : IsScalarTower (chartRing B S hS Y.1 Y.2 V) (chartRing B S hS X.1 X.2 V')
        (F.val.obj (op V')) := .of_algebraMap_smul fun _ _ ↦ rfl
    have h := Module.CountablyGenerated.of_finiteType (chartRing B S hS Y.1 Y.2 V)
      (chartRing B S hS X.1 X.2 V') (F.val.obj (op V')) (hF.countablyGenerated V')
    exact h.of_surjective (e.inv.val.app (op V)).hom fun x ↦ ⟨e.hom.val.app (op V) x,
      congrArg (fun φ ↦ φ.val.app (op V) x) e.hom_inv_id⟩

/-! ### Complexes with countably generated cohomology -/

/-- Étale restriction preserves the complexes with countably generated cohomology. -/
theorem derivedCategoryB_isCountablyGenerated_etaleModulePullback (f : X ⟶ Y)
    (hf : IsEtale B S hS f.hom) {E : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)}
    (hE : DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS Y.1 Y.2) E) :
    DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS X.1 X.2)
      ((Space.etaleModulePullback B S hS f hf).mapDerivedCategory.obj E) := fun n ↦
  IsCountablyGenerated.of_iso ((hE n).etaleModulePullback f hf)
    ((Functor.mapDerivedCategoryHomologyIso (Space.etaleModulePullback B S hS f hf) n).app E).symm

/-- A complex has countably generated cohomology if its restrictions to the affine schemes étale
over the space do. -/
theorem derivedCategoryB_isCountablyGenerated_of_forall_chartToSpace
    {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (h : ∀ V : SmallEtale B S hS X.1, IsAffine (chartScheme V) →
      DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS _ (chartSpace B S hS X V).2)
        ((Space.etaleModulePullback B S hS (chartToSpace B S hS X V)
          (isEtale_chartToSpace B S hS X V)).mapDerivedCategory.obj E)) :
    DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS X.1 X.2) E := fun n ↦
  have h' (V : SmallEtale B S hS X.1) (hV : IsAffine (chartScheme V)) :=
    IsCountablyGenerated.of_iso (h V hV n) ((Functor.mapDerivedCategoryHomologyIso
      (Space.etaleModulePullback B S hS _ (isEtale_chartToSpace B S hS X V)) n).app E)
  .of_forall_chartToSpace (isQuasicoherentOnSite_of_forall_affine_chart B S hS _ fun V hV ↦
    (h' V hV).isQuasicoherentOnSite) h'

/-- The derived direct image along a morphism `f : X ⟶ Y` locally of finite type, `X` being
quasi-compact and quasi-separated and `Y` affine and Noetherian, preserves the complexes with
countably generated cohomology: by the Mayer–Vietoris triangles, `X` may be assumed affine. -/
theorem derivedCategoryB_isCountablyGenerated_derivedPushforward_of_isAffineSpace
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (hY : IsAffineSpace B S hS Y.1)
    (hYN : HasEtaleLocalProperty B S hS Y.1 fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
    (f : X ⟶ Y) (hf : IsLocallyOfFiniteType B S hS f.hom)
    (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (hE : DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS X.1 X.2) E) :
    DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS Y.1 Y.2) (R.obj E) := by
  have := isWeakSerreClass_isCountablyGenerated (hX := Y.2) hYN
  have := DerivedCategoryB.derivedCategoryB_isClosedUnderIsomorphisms
    (isCountablyGenerated B S hS Y.1 Y.2) (WeakSerre.isWeakSerre_of_isWeakSerreClass _)
  refine prop_derivedPushforward_of_affine B S hS hXqc hXqs f _
    (fun W ↦ DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS W.1 W.2))
    (fun e he _ h ↦ derivedCategoryB_isCountablyGenerated_etaleModulePullback e he h)
    (fun W w hw hW K hK R' α' hR' n ↦ ?_) E hE R α
  have haff := isAffineHom_of_isAffineSpace B S hS (w ≫ f).hom hW hY
  exact ((hK n).modulePushforward (w ≫ f) haff (isLocallyOfFiniteType_comp' B S hS _ _ X.2 Y.2
    (isLocallyOfFiniteType_of_isEtale' B S hS _ hw) hf)).of_iso
      (homologyDerivedModulePushforwardIsoOfIsAffineHom B S hS (w ≫ f) haff R' α' K
        (fun i ↦ (hK i).isQuasicoherentOnSite) n).symm

/-- The restriction of `Rf_*E` along an étale morphism `g` is the derived direct image of the
restriction of `E`, for some derived direct image along the base change of `f`
([Stacks, Tag 08GE]). -/
theorem exists_isRightDerivedFunctor_nonempty_iso {T Y' : AlgebraicSpaces B S hS} {i : T ⟶ X}
    {f' : T ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) (hi : IsEtale B S hS i.hom)
    (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    ∃ (R' : DerivedCategory (Modules.{u, u} B S hS T.1 T.2) ⥤
        DerivedCategory (Modules.{u, u} B S hS Y'.1 Y'.2))
      (α' : (modulePushforward B S hS f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R'),
      R'.IsRightDerivedFunctor α'
        (HomotopyCategory.quasiIso (Modules.{u, u} B S hS T.1 T.2) (ComplexShape.up ℤ)) ∧
      Nonempty (R'.obj ((Space.etaleModulePullback B S hS i hi).mapDerivedCategory.obj E) ≅
        (Space.etaleModulePullback B S hS g hg).mapDerivedCategory.obj (R.obj E)) := by
  have := hasRightDerivedFunctor_mapMayerVietorisFunctor_modules B S hS
    (X := T) (Z := Y') (modulePushforward B S hS f')
  let Rf' := ((modulePushforward B S hS f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
  let αf' := ((modulePushforward B S hS f').mapHomotopyCategory (ComplexShape.up ℤ) ⋙
    DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))
  have := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS Y.1 Y.2) (ComplexShape.up ℤ))
    (Space.etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategory
    (Space.etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategoryFactorsh
  have := Functor.isRightDerivedFunctor_of_inverts
    (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))
    (Space.etaleModulePullback.{u, u} B S hS i hi).mapDerivedCategory
    (Space.etaleModulePullback.{u, u} B S hS i hi).mapDerivedCategoryFactorsh
  let e := derivedModulePushforwardEtaleRestrictIso B S hS sq hg
    (etaleModuleLowerShriekAdjunction B S hS i hi) R Rf'
    (Space.etaleModulePullback.{u, u} B S hS i hi).mapDerivedCategory
    (Space.etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategory α αf'
    (Space.etaleModulePullback.{u, u} B S hS i hi).mapDerivedCategoryFactorsh.inv
    (Space.etaleModulePullback.{u, u} B S hS g hg).mapDerivedCategoryFactorsh.inv
  exact ⟨Rf', αf', inferInstance, ⟨(e.app E).symm⟩⟩

/-- The restriction of `Rf_*E` to a Noetherian affine algebraic space `Y'` étale over `Y` has
countably generated cohomology if `E` has, `f : X ⟶ Y` being locally of finite type and `X ×_Y Y'`
quasi-compact and quasi-separated. -/
theorem derivedCategoryB_isCountablyGenerated_restrict_derivedPushforward
    {T Y' : AlgebraicSpaces B S hS} {i : T ⟶ X} {f' : T ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (sq : IsPullback i f' f g) (hg : IsEtale B S hS g.hom)
    (hT : IsQuasiCompactSpace B S hS T.1) (hT' : IsAbsolutelyQuasiSeparated B S hS T.1)
    (hY' : IsAffineSpace B S hS Y'.1)
    (hN : HasEtaleLocalProperty B S hS Y'.1 fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (hE : DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS X.1 X.2) E) :
    DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS Y'.1 Y'.2)
      ((Space.etaleModulePullback B S hS g hg).mapDerivedCategory.obj (R.obj E)) := by
  have hi : IsEtale B S hS i.hom := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  obtain ⟨R', α', hR', ⟨e⟩⟩ := exists_isRightDerivedFunctor_nonempty_iso sq hg hi R α E
  have h := derivedCategoryB_isCountablyGenerated_derivedPushforward_of_isAffineSpace hT hT' hY'
    hN f' ((isLocallyOfFiniteType_isStableUnderBaseChange B S hS).of_isPullback sq hf) R' α'
    (derivedCategoryB_isCountablyGenerated_etaleModulePullback i hi hE)
  exact fun n ↦ IsCountablyGenerated.of_iso (h n) ((DerivedCategory.homologyFunctor _ n).mapIso e)

/-- **The derived direct image preserves countably generated cohomology.**  Let `f : X ⟶ Y` be a
morphism locally of finite type of Noetherian algebraic spaces.  If the cohomology modules of `E`
are countably generated quasi-coherent modules on `X`, those of `Rf_*E` are countably generated
quasi-coherent modules on `Y`.  This is tested on the affine schemes étale over `Y`, where the
restriction of `Rf_*E` is the derived direct image of a restriction of `E`. -/
theorem derivedCategoryB_isCountablyGenerated_derivedPushforward
    (hX : IsNoetherian B S hS X.1) (hY :
      IsNoetherian B S hS Y.1) (f : X ⟶ Y)
    (hf : IsLocallyOfFiniteType B S hS f.hom)
    (R : DerivedCategory (Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (α : (modulePushforward B S hS f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor α
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))]
    {E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (hE : DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS X.1 X.2) E) :
    DerivedCategoryB.derivedCategoryB (isCountablyGenerated B S hS Y.1 Y.2) (R.obj E) :=
  derivedCategoryB_isCountablyGenerated_of_forall_chartToSpace fun V hV ↦
    have hg := isEtale_chartToSpace B S hS Y V
    derivedCategoryB_isCountablyGenerated_restrict_derivedPushforward
      (AlgebraicSpaces.isPullback_fiberProduct B S hS f (chartToSpace B S hS Y V)) hg
      (isQuasiCompactSpace_pullback B S hS f.hom _ X.2 Y.2 hX.1
        (isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hV) hY.2.1)
      (isAbsolutelyQuasiSeparated_pullback B S hS f.hom _ X.2
        (chartSpace B S hS Y V).2 Y.2
        hX.2.1 (isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS _ hV))
      (isAffineSpace_yoneda B S hS _ hV)
      (isLocallyNoetherian_of_isLocallyOfFiniteType B S hS (chartSpace B S hS Y V).2 Y.2 _
        (isLocallyOfFiniteType_of_isEtale' B S hS _ hg) hY.2.2) hf R α hE

end AlgebraicGeometry.Space
