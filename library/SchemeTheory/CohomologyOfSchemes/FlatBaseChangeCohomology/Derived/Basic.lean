/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Mathlib.CategoryTheory.Limits.Types.ColimitTypeFiltered
public import Preliminaries.CohomologyOfSheaves.CompactSubset.ProperBaseChangeAtAPoint
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianDerivedBaseChangeCriteria
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationComparison
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverTriangle
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.AffineHigherDirectImage.Vanishing
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.AffineDegreeZero.Modules
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BasePasting.DerivedTransport
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.ConnectingMapCompatibility
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection

/-!
# The derived base change morphism of a square of schemes

Let `f ∘ g' = g ∘ f'` be a commutative square of schemes with `g` and `g'` flat.  There is a
morphism `g^* Rf_* ⟶ Rf'_* (g')^*` of functors on the bounded below derived categories.  If the
square is cartesian and `f` is affine, then it is an isomorphism at the quasi-coherent modules.

## Main definitions

* `schemeBaseChange`, `schemeModuleBaseChange`: the morphisms for derived functors and for modules.

## Main results

* `moduleBaseChange_eq`: the morphism for modules is that of the square of schemes.
* `natTransCommShift_schemeBaseChange`: compatibility with the shift.
* `isIso_schemeBaseChange_of_isAffineHom`: the case of an affine morphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02KH, 02N7
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChangeDerived

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso
/-- Sheaves of modules on a ringed space form an abelian category. -/
@[instance_reducible] local instance abelianModules (Z : RingedSpace.{u, u}) :
    Abelian (_root_.SheafOfModules.{u} (structureSheafRing Z)) :=
  _root_.SheafOfModules.instAbelian _

/-- Sheaves of modules on a ringed space have enough injectives. -/
local instance enoughInjectivesModules (Z : RingedSpace.{u, u}) :
    EnoughInjectives (_root_.SheafOfModules.{u} (structureSheafRing Z)) :=
  DCAG.Cohomology.FlatBaseChange.enoughInjectives_ringSheaf Z

/-- A flat morphism of schemes is a flat morphism of ringed spaces. -/
theorem isFlat_toShHom {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    AlgebraicGeometry.IsFlat f.toLRSHom.toShHom :=
  fun x ↦ Flat.stalkMap f x

/-- Pullback along a flat morphism of schemes is exact. -/
theorem preservesFiniteLimits_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f] :
    PreservesFiniteLimits (modulePullback f.toLRSHom.toShHom) :=
  preservesFiniteLimits_modulePullback_of_isFlat _ (isFlat_toShHom f)

/-- The unit of the derived pullback along a flat morphism of schemes is invertible. -/
private theorem isIso_rightDerivedFunctorPlusUnit_modulePullback {A B : Scheme.{u}} (h : A ⟶ B)
    [Flat h] : IsIso (modulePullback h.toLRSHom.toShHom).rightDerivedFunctorPlusUnith :=
  (DCAG.Cohomology.FlatBaseChange.flatPullbackComparison h.toLRSHom.toShHom
    (isFlat_toShHom h)).isIso_hom

section Square

variable {X X' S S' : Scheme.{u}} (f : X ⟶ S) (f' : X' ⟶ S') (g : S' ⟶ S) (g' : X' ⟶ X)
  (w : g' ≫ f = f' ≫ g)

/-- The base change map of [Stacks, Tag 02N7] for a commutative square of schemes with flat
horizontal morphisms: `g^* Rf_* ⟶ Rf'_* (g')^*` on bounded below derived categories of sheaves of
modules. -/
abbrev schemeBaseChange [Flat g] [Flat g'] :
    (modulePushforward f.toLRSHom.toShHom).rightDerivedFunctorPlus ⋙
        (modulePullback g.toLRSHom.toShHom).rightDerivedFunctorPlus ⟶
      (modulePullback g'.toLRSHom.toShHom).rightDerivedFunctorPlus ⋙
        (modulePushforward f'.toLRSHom.toShHom).rightDerivedFunctorPlus :=
  DCAG.Cohomology.FlatBaseChange.baseChangeMap f.toLRSHom.toShHom f'.toLRSHom.toShHom
    g.toLRSHom.toShHom g'.toLRSHom.toShHom (congrArg (fun h ↦ h.toLRSHom.toShHom) w)
    (isFlat_toShHom g) (isFlat_toShHom g')

/-- The base change morphism for modules, on the ringed spaces of the schemes. -/
abbrev schemeModuleBaseChange :
    modulePushforward f.toLRSHom.toShHom ⋙ modulePullback g.toLRSHom.toShHom ⟶
      modulePullback g'.toLRSHom.toShHom ⋙ modulePushforward f'.toLRSHom.toShHom :=
  DCAG.Cohomology.FlatBaseChange.moduleBaseChange f.toLRSHom.toShHom f'.toLRSHom.toShHom
    g.toLRSHom.toShHom g'.toLRSHom.toShHom (congrArg (fun h ↦ h.toLRSHom.toShHom) w)

/-- The isomorphism of the direct images along equal morphisms is the canonical one. -/
theorem eqToIso_eq_pushforwardCongr {A B : Scheme.{u}} {φ ψ : A ⟶ B} (h : φ = ψ) :
    eqToIso (congrArg (fun k : A ⟶ B ↦ modulePushforward k.toLRSHom.toShHom) h) =
      Scheme.Modules.pushforwardCongr h := by
  subst h
  ext M U x
  let M' : A.Modules := M
  have h₁ : ((Scheme.Modules.pushforwardCongr (rfl : φ = φ)).hom.app M').app U.unop =
      𝟙 _ :=
    (Scheme.Modules.pushforwardCongr_hom_app_app (M := M') rfl U.unop).trans
      ((congrArg (fun t ↦ M'.presheaf.map t) (Subsingleton.elim _ (𝟙 _))).trans
        (CategoryTheory.Functor.map_id _ _))
  exact (congrArg (fun t ↦ t.hom x) h₁).symm

/-- The identification of the two composite direct images around the square of ringed spaces is
the one of the square of schemes. -/
theorem squarePushforwardIso_eq :
    DCAG.Cohomology.FlatBaseChange.squarePushforwardIso f.toLRSHom.toShHom
      f'.toLRSHom.toShHom g.toLRSHom.toShHom g'.toLRSHom.toShHom
      (congrArg (fun h ↦ h.toLRSHom.toShHom) w) =
    DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso w := by
  unfold DCAG.Cohomology.FlatBaseChange.squarePushforwardIso
    DCAG.AlgebraicGeometry.AffinePushforward.pushforwardSquareIso
  rw [← eqToIso_eq_pushforwardCongr w]
  rfl

/-- The underived base change map of the square of ringed spaces is the base change morphism
of the square of schemes. -/
theorem moduleBaseChange_eq :
    schemeModuleBaseChange f f' g g' w =
      DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans w := by
  unfold schemeModuleBaseChange DCAG.Cohomology.FlatBaseChange.moduleBaseChange
  rw [DCAG.Cohomology.BaseChange.mate_eq_mateEquiv_symm, squarePushforwardIso_eq,
    DCAG.AlgebraicGeometry.AffinePushforward.baseChangeNatTrans_eq]
  rfl

variable [Flat g] [Flat g']

/-- The base change map is compatible with the shift. -/
theorem natTransCommShift_schemeBaseChange :
    NatTrans.CommShift (schemeBaseChange f f' g g' w) ℤ := by
  have := isIso_rightDerivedFunctorPlusUnit_modulePullback g
  exact DCAG.Cohomology.BaseChange.natTransCommShift_derived _ _ _ _ _ _
    (DCAG.Cohomology.BaseChange.natTransCommShift_onHomotopy _ _ _ _ _ _
      (CategoryTheory.Functor.instCommShiftPlusPlusRightDerivedFunctorPlusUnithInt _)
      (DCAG.Cohomology.BaseChange.natTransCommShift_mapPlus _)
      (DCAG.Cohomology.BaseChange.natTransCommShift_mapHomotopyCategoryPlusCompIso _)
      (DCAG.Cohomology.BaseChange.natTransCommShift_mapHomotopyCategoryPlusCompIso _))

end Square

/-- The unit of the derived pullback along a flat morphism is invertible. -/
theorem isIso_pullbackUnit {A B : Scheme.{u}} (h : A ⟶ B) [Flat h] :
    IsIso (modulePullback h.toLRSHom.toShHom).rightDerivedFunctorPlusUnith :=
  isIso_rightDerivedFunctorPlusUnit_modulePullback h

/-- A complex concentrated in degree zero has a zero term in every nonzero degree. -/
theorem isZero_single_X {C : Type*} [Category* C] [Abelian C] (M : C) {n : ℤ} (hn : n ≠ 0) :
    IsZero (((HomotopyCategory.Plus.singleFunctor C 0).obj M).obj.as.X n) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 M n hn

/-- For `f` affine and `F` quasi-coherent, `f_* F ⟶ Rf_* F` is an isomorphism. -/
theorem isIso_rightDerivedFunctorPlusUnith_app_of_isAffineHom {X S : Scheme.{u}} (f : X ⟶ S)
    [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent] :
    IsIso ((modulePushforward f.toLRSHom.toShHom).rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor _ 0).obj F)) :=
  (Functor.isIso_rightDerivedFunctorPlusUnith_app_iff _ _).2
    (DCAG.AffineHigherDirectImage.rightAcyclic_pushforward f F)

/-- In a cartesian square with `g` flat and `f` affine, the derived base change morphism is an
isomorphism at every quasi-coherent module. -/
theorem isIso_schemeBaseChange_of_isAffineHom {X X' S S' : Scheme.{u}} {f : X ⟶ S}
    {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X} (H : IsPullback g' f' f g) [Flat g] [Flat g']
    [IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent] :
    IsIso ((schemeBaseChange f f' g g' H.w).app
      ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) := by
  have : IsAffineHom f' := MorphismProperty.of_isPullback H inferInstance
  let K := (HomotopyCategory.Plus.singleFunctor
    (_root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) 0).obj F
  refine DCAG.Cohomology.RestrictionCover.isIso_app_of_iso _
    ((Functor.singleFunctorPlusIsoCompQh 0).app F) ?_
  have := isIso_pullbackUnit g'
  have : ((Scheme.Modules.pullback g').obj F).IsQuasicoherent :=
    AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback g' F
  have hF' : IsIso ((modulePushforward f'.toLRSHom.toShHom).rightDerivedFunctorPlusUnith.app
      ((modulePullback g'.toLRSHom.toShHom).mapHomotopyCategoryPlus.obj K)) :=
    DCAG.Cohomology.RestrictionCover.isIso_app_of_iso _
      ((Functor.mapHomotopyCategoryPlusSingleFunctor (modulePullback g'.toLRSHom.toShHom) 0).app F)
      (isIso_rightDerivedFunctorPlusUnith_app_of_isAffineHom f'
        ((Scheme.Modules.pullback g').obj F))
  refine DCAG.Cohomology.BaseChange.isIso_derived_app_Qh_of_acyclic _ _ _ _ _ _ K
    (isIso_rightDerivedFunctorPlusUnith_app_of_isAffineHom f F)
    (NatIso.isIso_app_of_isIso _ K) hF' (fun n ↦ ?_)
  rcases eq_or_ne n 0 with rfl | hn
  · have hτ : IsIso ((schemeModuleBaseChange f f' g g' H.w).app F) := by
      rw [moduleBaseChange_eq]
      exact DCAG.AlgebraicGeometry.FlatBaseChangeCohomology.isIso_baseChangeNatTrans_of_flat H F
    exact DCAG.Cohomology.RestrictionCover.isIso_app_of_iso _
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 F) hτ
  · exact isIso_of_source_target_iso_zero _
      (((modulePullback g.toLRSHom.toShHom).map_isZero
        ((modulePushforward f.toLRSHom.toShHom).map_isZero (isZero_single_X F hn))).isoZero)
      (((modulePushforward f'.toLRSHom.toShHom).map_isZero
        ((modulePullback g'.toLRSHom.toShHom).map_isZero (isZero_single_X F hn))).isoZero)

end DCAG.AlgebraicGeometry.FlatBaseChangeDerived
