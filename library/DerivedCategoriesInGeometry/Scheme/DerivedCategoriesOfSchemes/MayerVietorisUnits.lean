/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/BaseChange/TorIndependence/MayerVietorisUnits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.CategoryTheory.Limits.FunctorCategory.BinaryBiproducts
public import Preliminaries.Categories.Adjunction.MateOfInvertibleCounit
public import Preliminaries.CohomologyOfSheaves.BaseChange.OpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.CompositionAssociativity
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.LocalizationIsomorphisms
public import Preliminaries.CohomologyOfSheaves.MayerVietorisHgroup.Basic
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.UnboundedDerivedPushforward
public import Preliminaries.DerivedCategories.ComponentwiseInvertibility
public import Preliminaries.DerivedCategories.Duality.RightAdjointLemmas.DerivedAdjunction
public import Preliminaries.DerivedCategories.HigherDirectImage.RightDerivedPlus
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.GrothendieckAbelianSmall
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.Basic
public import SchemeTheory.CohomologyOfSchemes.InductionPrinciple.OpenImmersions
public import SchemeTheory.CohomologyOfSchemes.QcohShortExact.MayerVietorisInjective

/-!
# The Mayer–Vietoris triangle of the units of the derived adjunctions

Let `X` be a scheme covered by two opens `U` and `V`, and write `j_W : W ⟶ X` for the inclusion of
an open subscheme.  For `K` in `D(𝒪_X)` there is a distinguished triangle

`K ⟶ Rj_{U*}Lj_U^*K ⊞ Rj_{V*}Lj_V^*K ⟶ Rj_{U∩V*}Lj_{U∩V}^*K ⟶ K⟦1⟧`

whose first map is the pair of units of the derived adjunctions `Lj_U^* ⊣ Rj_{U*}` and
`Lj_V^* ⊣ Rj_{V*}`, and whose second map is the difference of the two transition maps, each of
which carries the unit of the larger open to the unit of the smaller one.

## Main definitions

* `DCAG.Cohomology.DerivedMayerVietoris.restrictPush`: the endofunctor `Rj_* Lj^*` of `D(𝒪_X)`.
* `DCAG.Cohomology.DerivedMayerVietoris.transition`: the transition `Rj_* Lj^* ⟶ Rk_* Lk^*` of a
  factorization `k = i ≫ j` of open immersions.
* `DCAG.Cohomology.DerivedMayerVietoris.mayerVietorisTriangle`: the triangle above, for a connecting
  map.

## Main results

* `DCAG.Cohomology.DerivedMayerVietoris.hom_ext_of_derivedPullback`: a morphism into
  `Rj_* M` is determined by its restriction along `j`.
* `DCAG.Cohomology.DerivedMayerVietoris.exists_distinguished_mayerVietorisTriangle`: the triangle is
  distinguished for some connecting map.

## Implementation notes

`X.Modules` and the modules over `structureSheafRing X.toSheafedSpace` are one category under two
names, for which instances are not found interchangeably.  The declarations with prefix `ringed`
are those of the same name for the second.

## References

* [Stacks Project, Tag 08BS](https://stacks.math.columbia.edu/tag/08BS)
* [Stacks Project, Tag 08BV](https://stacks.math.columbia.edu/tag/08BV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open _root_.AlgebraicGeometry DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Cohomology.DerivedMayerVietoris

attribute [local instance] HasDerivedCategory.standard

section OpenImmersion

variable {U X : RingedSpace.{u, u}} (j : U ⟶ X)

/-- The endofunctor `Rj_* Lj^*` of `D(𝒪_X)` attached to a morphism `j : U ⟶ X`. -/
abbrev restrictPush :
    DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) ⥤
      DerivedCategory (SheafOfModules.{u} (structureSheafRing X)) :=
  derivedPullback j ⋙ derivedPushforward j

/-- The unit `K ⟶ Rj_* Lj^* K` of the derived adjunction. -/
abbrev unit : 𝟭 _ ⟶ restrictPush j := (derivedAdjunction j).unit

/-- A morphism into `Rj_* M` is determined by its restriction along `j`. -/
theorem hom_ext_of_derivedPullback {N : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    {M : DerivedCategory (SheafOfModules.{u} (structureSheafRing U))}
    (x y : N ⟶ (derivedPushforward j).obj M)
    (h : (derivedPullback j).map x = (derivedPullback j).map y) : x = y := by
  apply ((derivedAdjunction j).homEquiv N M).symm.injective
  simp only [Adjunction.homEquiv_counit, h]

variable [SheafedSpace.IsOpenImmersion j]

/-- For an open immersion `j`, restricting the unit `K ⟶ Rj_* Lj^* K` along `j` gives an
isomorphism. -/
theorem isIso_derivedPullback_map_unit
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    IsIso ((derivedPullback j).map ((unit j).app K)) := by
  have := DCAG.Cohomology.DerivedBaseChange.isIso_derivedAdjunction_counit_of_isOpenImmersion j
  have : IsIso ((derivedAdjunction j).counit.app ((derivedPullback j).obj K)) :=
    NatIso.isIso_app_of_isIso _ _
  exact IsIso.of_isIso_fac_right (hh := IsIso.id _)
    ((derivedAdjunction j).left_triangle_components K)

end OpenImmersion

section Factorization

variable {W U X : RingedSpace.{u, u}} (i : W ⟶ U) (j : U ⟶ X) (k : W ⟶ X) (hk : i ≫ j = k)
  [SheafedSpace.IsOpenImmersion i] [SheafedSpace.IsOpenImmersion j]

omit [SheafedSpace.IsOpenImmersion i] in
include hk in
/-- For open immersions `k = i ≫ j`, restricting the unit of `j` along `k` gives an
isomorphism. -/
theorem isIso_derivedPullback_map_unit_of_comp
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    IsIso ((derivedPullback k).map ((unit j).app K)) := by
  subst hk
  have h := ((DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical i j).hom.naturality
    ((unit j).app K))
  have := isIso_derivedPullback_map_unit j K
  have : IsIso ((derivedPullback j ⋙ derivedPullback i).map ((unit j).app K)) :=
    (inferInstance : IsIso ((derivedPullback i).map ((derivedPullback j).map ((unit j).app K))))
  exact IsIso.of_isIso_fac_left h.symm

/-- **The transition `Rj_* Lj^* K ⟶ Rk_* Lk^* K`** for a factorization `k = i ≫ j` of open
immersions: the transpose, under `Lk^* ⊣ Rk_*`, of the inverse of the restriction along `k` of
the unit of `j`. -/
def transitionApp (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (restrictPush j).obj K ⟶ (restrictPush k).obj K :=
  have := isIso_derivedPullback_map_unit_of_comp i j k hk K
  (derivedAdjunction k).homEquiv _ _ (inv ((derivedPullback k).map ((unit j).app K)))

omit [SheafedSpace.IsOpenImmersion i] in
/-- The transition carries the unit of `j` to the unit of `k`. -/
theorem unit_comp_transitionApp
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (unit j).app K ≫ transitionApp i j k hk K = (unit k).app K := by
  have := isIso_derivedPullback_map_unit_of_comp i j k hk K
  rw [transitionApp, ← Adjunction.homEquiv_naturality_left, IsIso.hom_inv_id,
    Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id]
  exact Category.comp_id _

omit [SheafedSpace.IsOpenImmersion i] in
/-- The restriction along `k` of the transition is an isomorphism. -/
theorem isIso_derivedPullback_map_transitionApp [SheafedSpace.IsOpenImmersion k]
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    IsIso ((derivedPullback k).map (transitionApp i j k hk K)) := by
  have := isIso_derivedPullback_map_unit_of_comp i j k hk K
  have := isIso_derivedPullback_map_unit k K
  exact IsIso.of_isIso_fac_left <| by
    rw [← Functor.map_comp, unit_comp_transitionApp i j k hk K]

/-- The transition is natural in the object. -/
def transition [SheafedSpace.IsOpenImmersion k] : restrictPush j ⟶ restrictPush k where
  app K := transitionApp i j k hk K
  naturality K L u := by
    apply hom_ext_of_derivedPullback k
    have hK := isIso_derivedPullback_map_unit_of_comp i j k hk K
    rw [← cancel_epi ((derivedPullback k).map ((unit j).app K)), ← Functor.map_comp,
      ← Functor.map_comp]
    congr 1
    rw [reassoc_of% unit_comp_transitionApp i j k hk K]
    refine ((unit j).naturality_assoc u _).symm.trans ?_
    rw [unit_comp_transitionApp]
    exact (unit k).naturality u

omit [SheafedSpace.IsOpenImmersion i] in
/-- The component of `transition` at `K` is `transitionApp`. -/
@[simp]
theorem transition_app [SheafedSpace.IsOpenImmersion k]
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))) :
    (transition i j k hk).app K = transitionApp i j k hk K := rfl

end Factorization

section Modules

open RingedSpaceModuleAdjunction DCAG.AlgebraicGeometry.RelativeMayerVietoris

variable {X : Scheme.{u}}

/-- The morphism of ringed spaces underlying the inclusion of an open subscheme. -/
abbrev openInclusion (Z : X.Opens) := Z.ι.toLRSHom.toShHom

/-- Restriction of modules to an open subscheme is isomorphic to the pullback along the underlying
morphism of ringed spaces. -/
def restrictIso (Z : X.Opens) :
    Scheme.Modules.restrictFunctor Z.ι ≅ modulePullback (openInclusion Z) :=
  (Scheme.Modules.restrictAdjunction Z.ι).leftAdjointUniq
    (modulePullbackPushforwardAdjunction (openInclusion Z))

/-- The endofunctor `j_* j^*` of `𝒪_X`-modules attached to an open subscheme. -/
abbrev pushPull (Z : X.Opens) : X.Modules ⥤ X.Modules :=
  modulePullback (openInclusion Z) ⋙ modulePushforward (openInclusion Z)


/-- The unit `F ⟶ j_* j^* F`. -/
abbrev pushPullUnit (Z : X.Opens) : 𝟭 X.Modules ⟶ pushPull Z :=
  (modulePullbackPushforwardAdjunction (openInclusion Z)).unit

/-- The isomorphism `j_{Z*}(F|_Z) ≅ j_* j^* F`, natural in `F`. -/
def pushRestrictIso (Z : X.Opens) :
    Scheme.Modules.restrictFunctor Z.ι ⋙ Scheme.Modules.pushforward Z.ι ≅ pushPull Z :=
  Functor.isoWhiskerRight (restrictIso Z) (modulePushforward (openInclusion Z))

/-- Under `pushRestrictIso`, the unit of the restriction adjunction is the unit `F ⟶ j_* j^* F`. -/
theorem restrictAdjunction_unit_comp_pushRestrictIso_hom (Z : X.Opens) (F : X.Modules) :
    (Scheme.Modules.restrictAdjunction Z.ι).unit.app F ≫ (pushRestrictIso Z).hom.app F =
      (pushPullUnit Z).app F :=
  Adjunction.unit_leftAdjointUniq_hom_app _ _ F

/-- The unit of the restriction to `Z` followed by the restriction from `Z` to `Z' ≤ Z` is the
unit of the restriction to `Z'`. -/
@[reassoc]
theorem restrictAdjunction_unit_comp_resPush (F : X.Modules) {Z Z' : X.Opens} (h : Z' ≤ Z) :
    (Scheme.Modules.restrictAdjunction Z.ι).unit.app F ≫ resPush F h =
      (Scheme.Modules.restrictAdjunction Z'.ι).unit.app F := by
  refine Scheme.Modules.hom_ext _ _ fun T ↦ ?_
  simp only [Scheme.Modules.Hom.comp_app, resPush_app,
    Scheme.Modules.restrictAdjunction_unit_app_app]
  dsimp only [Scheme.Modules.pushforward_obj_obj, Scheme.Modules.restrict_obj, Functor.id_obj,
    Functor.comp_obj]
  exact (Functor.map_comp _ _ _).symm.trans (congrArg _ (Subsingleton.elim _ _))

/-- The restriction morphisms `j_{Z*}(F|_Z) ⟶ j_{Z'*}(F|_{Z'})`, natural in the module. -/
def resPushNat {Z Z' : X.Opens} (h : Z' ≤ Z) :
    Scheme.Modules.restrictFunctor Z.ι ⋙ Scheme.Modules.pushforward Z.ι ⟶
      Scheme.Modules.restrictFunctor Z'.ι ⋙ Scheme.Modules.pushforward Z'.ι where
  app F := resPush F h
  naturality F G φ := by
    refine Scheme.Modules.hom_ext _ _ fun T ↦ ?_
    rw [Scheme.Modules.Hom.comp_app, Scheme.Modules.Hom.comp_app, resPush_app, resPush_app]
    exact (φ.mapPresheaf.naturality (Opposite.op (homOfLE (image_preimage_mono h T)))).symm

/-- The restriction `j_{Z*} j_Z^* ⟶ j_{Z'*} j_{Z'}^*` from `Z` to `Z' ≤ Z`. -/
def pushPullTransition {Z Z' : X.Opens} (h : Z' ≤ Z) : pushPull Z ⟶ pushPull Z' :=
  (pushRestrictIso Z).inv ≫ resPushNat h ≫ (pushRestrictIso Z').hom

/-- The transition from `Z` to `Z' ≤ Z` carries the unit of `Z` to the unit of `Z'`. -/
theorem pushPullUnit_comp_pushPullTransition {Z Z' : X.Opens} (h : Z' ≤ Z) (F : X.Modules) :
    (pushPullUnit Z).app F ≫ (pushPullTransition h).app F = (pushPullUnit Z').app F := by
  rw [← restrictAdjunction_unit_comp_pushRestrictIso_hom,
    ← restrictAdjunction_unit_comp_pushRestrictIso_hom]
  simp only [pushPullTransition, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app_assoc]
  exact restrictAdjunction_unit_comp_resPush_assoc F h _

end Modules

section ModuleSequence

open RingedSpaceModuleAdjunction DCAG.AlgebraicGeometry.RelativeMayerVietoris

variable {X : Scheme.{u}} (U V : X.Opens)

/-- The unit of the restriction to `Z = X` is invertible. -/
theorem isIso_restrictAdjunction_unit_app_of_eq_top {Z : X.Opens} (hZ : Z = ⊤) (F : X.Modules) :
    IsIso ((Scheme.Modules.restrictAdjunction Z.ι).unit.app F) := by
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro T
  have hT : Z.ι ''ᵁ (Z.ι ⁻¹ᵁ T) = T := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, hZ, top_inf_eq]
  rw [Scheme.Modules.restrictAdjunction_unit_app_app]
  have h2 : homOfLE (Z.ι.image_preimage_le T) = eqToHom hT := rfl
  rw [h2, eqToHom_op]
  exact CategoryTheory.Functor.map_isIso _ _

/-- **The Mayer–Vietoris short complex of a module**, `F ⟶ j_{U*}j_U^*F ⊞ j_{V*}j_V^*F ⟶
j_{U∩V*}j_{U∩V}^*F`, with the units as first map and the difference of the two transitions as
second map. -/
def mayerVietorisShortComplex (F : X.Modules) : ShortComplex X.Modules :=
  ShortComplex.mk (biprod.lift ((pushPullUnit U).app F) ((pushPullUnit V).app F))
    (biprod.desc ((pushPullTransition (inf_le_left : U ⊓ V ≤ U)).app F)
      (-(pushPullTransition (inf_le_right : U ⊓ V ≤ V)).app F)) (by
    rw [biprod.lift_desc, pushPullUnit_comp_pushPullTransition, Preadditive.comp_neg,
      pushPullUnit_comp_pushPullTransition, add_neg_cancel])

/-- Under the inverse of `pushRestrictIso`, the unit `F ⟶ j_* j^* F` is the unit of the
restriction adjunction. -/
theorem pushPullUnit_comp_pushRestrictIso_inv (Z : X.Opens) (F : X.Modules) :
    (pushPullUnit Z).app F ≫ (pushRestrictIso Z).inv.app F =
      (Scheme.Modules.restrictAdjunction Z.ι).unit.app F := by
  rw [← restrictAdjunction_unit_comp_pushRestrictIso_hom, Category.assoc, Iso.hom_inv_id_app,
    Category.comp_id]

/-- Under the inverse of `pushRestrictIso`, the transition from `Z` to `Z' ≤ Z` is `resPush`. -/
theorem pushPullTransition_comp_pushRestrictIso_inv {Z Z' : X.Opens} (h : Z' ≤ Z)
    (F : X.Modules) :
    (pushPullTransition h).app F ≫ (pushRestrictIso Z').inv.app F =
      (pushRestrictIso Z).inv.app F ≫ resPush F h := by
  simp only [pushPullTransition, NatTrans.comp_app, Category.assoc, Iso.hom_inv_id_app,
    Category.comp_id]
  rfl

/-- The first map of `mayerVietorisShortComplex` agrees with `mvRes` under the identifications of
the terms. -/
theorem mayerVietorisShortComplexIso_comm₁ (F : X.Modules) :
    (Scheme.Modules.restrictAdjunction (U ⊔ V).ι).unit.app F ≫ mvRes F U V =
      biprod.lift ((pushPullUnit U).app F) ((pushPullUnit V).app F) ≫
        biprod.map ((pushRestrictIso U).inv.app F) ((pushRestrictIso V).inv.app F) := by
  rw [biprod.lift_map, mvRes, biprod.comp_lift, pushPullUnit_comp_pushRestrictIso_inv,
    pushPullUnit_comp_pushRestrictIso_inv, restrictAdjunction_unit_comp_resPush,
    restrictAdjunction_unit_comp_resPush]
  rfl

/-- The second map of `mayerVietorisShortComplex` agrees with `mvDiff` under the identifications of
the terms. -/
theorem mayerVietorisShortComplexIso_comm₂ (F : X.Modules) :
    biprod.map ((pushRestrictIso U).inv.app F) ((pushRestrictIso V).inv.app F) ≫ mvDiff F U V =
      biprod.desc ((pushPullTransition (inf_le_left : U ⊓ V ≤ U)).app F)
          (-(pushPullTransition (inf_le_right : U ⊓ V ≤ V)).app F) ≫
        (pushRestrictIso (U ⊓ V)).inv.app F := by
  rw [biprod.desc_comp, mvDiff, biprod.map_desc, Preadditive.neg_comp, Preadditive.comp_neg,
    pushPullTransition_comp_pushRestrictIso_inv, pushPullTransition_comp_pushRestrictIso_inv]

/-- For `U ∪ V = X` the Mayer–Vietoris short complex of a module is isomorphic to the one that
begins with `j_{U∪V*}(F|_{U∪V})`. -/
def mayerVietorisShortComplexIso (hUV : U ⊔ V = ⊤) (F : X.Modules) :
    mayerVietorisShortComplex U V F ≅ ShortComplex.mk (mvRes F U V) (mvDiff F U V)
      (mvRes_comp_mvDiff F U V) :=
  ShortComplex.isoMk
    (@asIso _ _ _ _ ((Scheme.Modules.restrictAdjunction (U ⊔ V).ι).unit.app F)
      (isIso_restrictAdjunction_unit_app_of_eq_top hUV F))
    (biprod.mapIso ((pushRestrictIso U).app F).symm ((pushRestrictIso V).app F).symm)
    ((pushRestrictIso (U ⊓ V)).app F).symm (mayerVietorisShortComplexIso_comm₁ U V F)
      (mayerVietorisShortComplexIso_comm₂ U V F)

/-- **The Mayer–Vietoris short complex of an injective module is short exact.** -/
theorem mayerVietorisShortComplex_shortExact (hUV : U ⊔ V = ⊤) (F : X.Modules)
    (hF : Injective (C := SheafOfModules.{u} X.ringCatSheaf) F) :
    (mayerVietorisShortComplex U V F).ShortExact :=
  ShortComplex.shortExact_of_iso (mayerVietorisShortComplexIso U V hUV F).symm
    (DCAG.AlgebraicGeometry.MayerVietorisInjective.shortExact_mv_of_injective F hF U V)

end ModuleSequence

section ComplexSequence

open RingedSpaceModuleAdjunction

variable {X : Scheme.{u}} (U V : X.Opens)

/-- Sheaves of modules on the ringed space underlying a scheme. -/
abbrev RingedModules (Y : Scheme.{u}) := SheafOfModules.{u} (structureSheafRing Y.toSheafedSpace)

/-- The endofunctor `j_* j^*` of `RingedModules X`. -/
abbrev ringedPushPull (Z : X.Opens) : RingedModules X ⥤ RingedModules X :=
  modulePullback (openInclusion Z) ⋙ modulePushforward (openInclusion Z)


/-- The unit `F ⟶ j_* j^* F`, in `RingedModules X`. -/
abbrev ringedPushPullUnit (Z : X.Opens) : 𝟭 (RingedModules X) ⟶ ringedPushPull Z :=
  (modulePullbackPushforwardAdjunction (openInclusion Z)).unit

/-- The restriction from `Z` to `Z' ≤ Z`, in `RingedModules X`. -/
def ringedPushPullTransition {Z Z' : X.Opens} (h : Z' ≤ Z) : ringedPushPull Z ⟶ ringedPushPull Z' :=
  pushPullTransition h

/-- The transition from `Z` to `Z' ≤ Z` carries the unit of `Z` to the unit of `Z'`, in
`RingedModules X`. -/
theorem ringedPushPullUnit_comp_ringedPushPullTransition {Z Z' : X.Opens} (h : Z' ≤ Z)
    (F : RingedModules X) :
    (ringedPushPullUnit Z).app F ≫ (ringedPushPullTransition h).app F =
      (ringedPushPullUnit Z').app F :=
  pushPullUnit_comp_pushPullTransition h F

/-- The Mayer–Vietoris short complex of a module, in `RingedModules X`. -/
def ringedMayerVietorisShortComplex (F : RingedModules X) : ShortComplex (RingedModules X) :=
  ShortComplex.mk (biprod.lift ((ringedPushPullUnit U).app F) ((ringedPushPullUnit V).app F))
    (biprod.desc ((ringedPushPullTransition (inf_le_left : U ⊓ V ≤ U)).app F)
      (-(ringedPushPullTransition (inf_le_right : U ⊓ V ≤ V)).app F)) (by
    rw [biprod.lift_desc, ringedPushPullUnit_comp_ringedPushPullTransition, Preadditive.comp_neg,
      ringedPushPullUnit_comp_ringedPushPullTransition, add_neg_cancel])

/-- The Mayer–Vietoris short complex of an injective module is short exact, in `RingedModules X`. -/
theorem ringedMayerVietorisShortComplex_shortExact (hUV : U ⊔ V = ⊤) (F : RingedModules X)
    (hF : Injective (C := SheafOfModules.{u} X.ringCatSheaf) F) :
    (ringedMayerVietorisShortComplex U V F).ShortExact :=
  mayerVietorisShortComplex_shortExact U V hUV F hF

/-- The unit `I ⟶ j_* j^* I` of a complex, degreewise. -/
abbrev unitChain (Z : X.Opens) (I : CochainComplex (RingedModules X) ℤ) :
    I ⟶ ((ringedPushPull Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I :=
  (CategoryTheory.Adjunction.mapHomologicalComplexAdjunction
    (modulePullbackPushforwardAdjunction (openInclusion Z)) (ComplexShape.up ℤ)).unit.app I

/-- The restriction `j_{Z*} j_Z^* I ⟶ j_{Z'*} j_{Z'}^* I` of a complex, degreewise. -/
abbrev transitionChain {Z Z' : X.Opens} (h : Z' ≤ Z) (I : CochainComplex (RingedModules X) ℤ) :
    ((ringedPushPull Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I ⟶
      ((ringedPushPull Z').mapHomologicalComplex (ComplexShape.up ℤ)).obj I :=
  ((ringedPushPullTransition h).mapHomologicalComplex (ComplexShape.up ℤ)).app I

/-- The restriction of complexes from `Z` to `Z' ≤ Z` carries the unit of `Z` to the unit of
`Z'`. -/
theorem unitChain_comp_transitionChain {Z Z' : X.Opens} (h : Z' ≤ Z)
    (I : CochainComplex (RingedModules X) ℤ) :
    unitChain Z I ≫ transitionChain h I = unitChain Z' I := by
  ext n : 1
  exact ringedPushPullUnit_comp_ringedPushPullTransition h (I.X n)

/-- **The Mayer–Vietoris short complex of a complex of modules.** -/
def mayerVietorisComplexSequence (I : CochainComplex (RingedModules X) ℤ) :
    ShortComplex (CochainComplex (RingedModules X) ℤ) :=
  ShortComplex.mk (biprod.lift (unitChain U I) (unitChain V I))
    (biprod.desc (transitionChain (inf_le_left : U ⊓ V ≤ U) I)
      (-transitionChain (inf_le_right : U ⊓ V ≤ V) I)) (by
    rw [biprod.lift_desc, unitChain_comp_transitionChain, Preadditive.comp_neg,
      unitChain_comp_transitionChain, add_neg_cancel])

/-- The degree-`n` component of a `biprod.lift` of complexes. -/
theorem biprod_lift_f_comp_biprodXIso {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {I A B : CochainComplex C ℤ} (a : I ⟶ A) (b : I ⟶ B) (n : ℤ) :
    (biprod.lift a b).f n ≫ (HomologicalComplex.biprodXIso A B n).hom =
      biprod.lift (a.f n) (b.f n) := by
  apply biprod.hom_ext
  · rw [Category.assoc, HomologicalComplex.biprodXIso_hom_fst, ← HomologicalComplex.comp_f,
      biprod.lift_fst, biprod.lift_fst]
  · rw [Category.assoc, HomologicalComplex.biprodXIso_hom_snd, ← HomologicalComplex.comp_f,
      biprod.lift_snd, biprod.lift_snd]

/-- The degree-`n` component of a `biprod.desc` of complexes. -/
theorem biprodXIso_inv_comp_biprod_desc_f {C : Type*} [Category* C] [Preadditive C]
    [HasBinaryBiproducts C] {A B D : CochainComplex C ℤ} (a : A ⟶ D) (b : B ⟶ D) (n : ℤ) :
    (HomologicalComplex.biprodXIso A B n).inv ≫ (biprod.desc a b).f n =
      biprod.desc (a.f n) (b.f n) := by
  apply biprod.hom_ext'
  · rw [HomologicalComplex.inl_biprodXIso_inv_assoc, ← HomologicalComplex.comp_f,
      biprod.inl_desc, biprod.inl_desc]
  · rw [HomologicalComplex.inr_biprodXIso_inv_assoc, ← HomologicalComplex.comp_f,
      biprod.inr_desc, biprod.inr_desc]

/-- In each degree the Mayer–Vietoris short complex of a complex is that of its term. -/
def mayerVietorisComplexSequenceEvalIso (I : CochainComplex (RingedModules X) ℤ) (n : ℤ) :
    (mayerVietorisComplexSequence U V I).map (HomologicalComplex.eval _ (ComplexShape.up ℤ) n) ≅
      ringedMayerVietorisShortComplex U V (I.X n) :=
  ShortComplex.isoMk (Iso.refl _) (HomologicalComplex.biprodXIso _ _ n) (Iso.refl _)
    ((Category.id_comp _).trans
      (biprod_lift_f_comp_biprodXIso (unitChain U I) (unitChain V I) n).symm)
    (((Iso.eq_inv_comp _).mp (biprodXIso_inv_comp_biprod_desc_f
      (transitionChain (inf_le_left : U ⊓ V ≤ U) I)
      (-transitionChain (inf_le_right : U ⊓ V ≤ V) I) n).symm).trans
      (Category.comp_id _).symm)

/-- **The Mayer–Vietoris short complex of a complex of injective modules is short exact.** -/
theorem mayerVietorisComplexSequence_shortExact (hUV : U ⊔ V = ⊤)
    (I : CochainComplex (RingedModules X) ℤ)
    (hI : ∀ n, Injective (C := SheafOfModules.{u} X.ringCatSheaf) (I.X n)) :
    (mayerVietorisComplexSequence U V I).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n ↦
    ShortComplex.shortExact_of_iso (mayerVietorisComplexSequenceEvalIso U V I n).symm
      (ringedMayerVietorisShortComplex_shortExact U V hUV (I.X n) (hI n))

end ComplexSequence

section DerivedSequence

open RingedSpaceModuleAdjunction

variable {X : Scheme.{u}}

/-- Restriction to an open subspace is Mathlib's restriction along the inclusion of the open
subscheme. -/
theorem jStar_eq_restrictFunctor (Z : X.Opens) :
    ExtensionByZeroModules.jStar Z X.ringCatSheaf = Scheme.Modules.restrictFunctor Z.ι := by
  refine congrArg SheafOfModules.pushforward (Sheaf.hom_ext (NatTrans.ext (funext fun W ↦ ?_)))
  exact ((congrArg (forget₂ CommRingCat RingCat).map
    (congrArg Iso.inv (Z.ι_appIso W.unop))).trans ((forget₂ CommRingCat RingCat).map_id _)).symm

/-- Extension by zero of modules from an open subscheme. -/
def extensionByZero (Z : X.Opens) :
    SheafOfModules.{u} (structureSheafRing Z.toScheme.toSheafedSpace) ⥤
      SheafOfModules.{u} (structureSheafRing X.toSheafedSpace) :=
  ExtensionByZeroModules.jShriek Z X.ringCatSheaf

/-- Extension by zero is additive. -/
instance extensionByZero_additive (Z : X.Opens) : (extensionByZero Z).Additive :=
  ExtensionByZeroModules.jShriek_additive Z X.ringCatSheaf

/-- Extension by zero preserves finite limits. -/
instance extensionByZero_preservesFiniteLimits (Z : X.Opens) :
    PreservesFiniteLimits (extensionByZero Z) :=
  ExtensionByZeroModules.jShriek_preservesFiniteLimits Z X.ringCatSheaf

/-- Extension by zero preserves finite colimits. -/
instance extensionByZero_preservesFiniteColimits (Z : X.Opens) :
    PreservesFiniteColimits (extensionByZero Z) :=
  inferInstanceAs (PreservesFiniteColimits (ExtensionByZeroModules.jShriek Z X.ringCatSheaf))

/-- Extension by zero is left adjoint to pullback to an open subscheme. -/
def extensionByZeroAdjunction (Z : X.Opens) : extensionByZero Z ⊣ modulePullback
    (openInclusion Z) :=
  (ExtensionByZeroModules.jShriekAdjunction Z X.ringCatSheaf).ofNatIsoRight
    (eqToIso (jStar_eq_restrictFunctor Z) ≪≫ restrictIso Z)

/-- Restriction to an open subscheme carries K-injective complexes to K-injective complexes
([Stacks, Tag 08BS]). -/
theorem isKInjective_pullback (Z : X.Opens)
    (I : CochainComplex (RingedModules X) ℤ)
    [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((modulePullback (openInclusion Z)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact (modulePullback (openInclusion Z))
    (extensionByZero Z) (extensionByZeroAdjunction Z) I

/-- The comparison `j_* M ⟶ Rj_* M` is invertible at the restriction of a K-injective
complex. -/
theorem isIso_derivedPushforwardUnit_app_pullback (Z : X.Opens)
    (I : CochainComplex (RingedModules X) ℤ)
    [I.IsKInjective] :
    IsIso ((derivedPushforwardUnit (openInclusion Z)).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((modulePullback (openInclusion Z)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I))) :=
  isIso_derivedPushforwardUnit_app_of_isKInjective (openInclusion Z) _ (isKInjective_pullback Z I)

/-- The comparison `Lj^* (Qh I) ≅ Qh (j^* I)` for an open immersion. -/
def pullbackComparisonIso (Z : X.Opens)
    (I : CochainComplex (RingedModules X) ℤ) :
    (derivedPullback (openInclusion Z)).obj
        (DerivedCategory.Qh.obj ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj I)) ≅
      (pullbackOnHomotopy (openInclusion Z)).obj ((HomotopyCategory.quotient _
        (ComplexShape.up ℤ)).obj I) :=
  (@asIso _ _ _ _ (derivedPullbackComparison (openInclusion Z))
    (DCAG.Cohomology.DerivedBaseChange.isIso_derivedPullbackComparison_of_isOpenImmersion
      (openInclusion Z))).app _

/-- **`j_* j^* I` computes `Rj_* Lj^* I` for a K-injective complex `I`.** -/
def pushPullDerivedIso (Z : X.Opens)
    (I : CochainComplex (RingedModules X) ℤ)
    [I.IsKInjective] :
    DerivedCategory.Q.obj (((ringedPushPull Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) ≅
      (restrictPush (openInclusion Z)).obj (DerivedCategory.Q.obj I) :=
  ((DerivedCategory.quotientCompQhIso _).app
      (((ringedPushPull Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).symm ≪≫
    @asIso _ _ _ _ ((derivedPushforwardUnit (openInclusion Z)).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
        (((modulePullback (openInclusion Z)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)))
      (isIso_derivedPushforwardUnit_app_pullback Z I) ≪≫
    (derivedPushforward (openInclusion Z)).mapIso (pullbackComparisonIso Z I).symm ≪≫
    (derivedPushforward (openInclusion Z)).mapIso
      ((derivedPullback (openInclusion Z)).mapIso ((DerivedCategory.quotientCompQhIso _).app I))

/-- Given isomorphisms `eI`, `eP`, `r` and three commuting squares, the composite
`u ≫ eP.inv ≫ a ≫ r.inv ≫ rL` equals `η`. -/
private theorem comp_inv_comp_inv_comp_eq {C : Type*} [Category* C] {QI QhI QP QhP RQhI RQI W : C}
    (eI : QhI ≅ QI) (eP : QhP ≅ QP) (u : QI ⟶ QP) (uh : QhI ⟶ QhP) (a : QhP ⟶ W)
    (r : RQhI ≅ W) (rL : RQhI ⟶ RQI)
    (ηh : QhI ⟶ RQhI) (η : QI ⟶ RQI)
    (hQ : uh ≫ eP.hom = eI.hom ≫ u) (hfac : ηh ≫ r.hom = uh ≫ a) (hnat : eI.hom ≫ η = ηh ≫ rL) :
    u ≫ eP.inv ≫ a ≫ r.inv ≫ rL = η := by
  rw [← cancel_epi eI.hom, ← reassoc_of% hQ, eP.hom_inv_id_assoc, ← reassoc_of% hfac,
    r.hom_inv_id_assoc, hnat]

/-- The forward map of `pushPullDerivedIso` as an explicit composite. -/
private theorem pushPullDerivedIso_hom (Z : X.Opens)
    (I : CochainComplex (RingedModules X) ℤ)
    [I.IsKInjective] :
    (pushPullDerivedIso Z I).hom =
      ((DerivedCategory.quotientCompQhIso _).app
        (((ringedPushPull Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)).inv ≫
      (derivedPushforwardUnit (openInclusion Z)).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
          (((modulePullback (openInclusion Z)).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) ≫
      (derivedPushforward (openInclusion Z)).map (pullbackComparisonIso Z I).inv ≫
      (derivedPushforward (openInclusion Z)).map ((derivedPullback (openInclusion Z)).map
        ((DerivedCategory.quotientCompQhIso _).hom.app I)) :=
  rfl

/-- **The unit of a complex computes the derived unit**: through `pushPullDerivedIso`, the class
of `I ⟶ j_* j^* I` is the unit `K ⟶ Rj_* Lj^* K` of the derived adjunction. -/
theorem Q_map_unitChain_comp_pushPullDerivedIso (Z : X.Opens)
    (I : CochainComplex (RingedModules X) ℤ)
    [I.IsKInjective] :
    DerivedCategory.Q.map (unitChain Z I) ≫ (pushPullDerivedIso Z I).hom =
      (unit (openInclusion Z)).app (DerivedCategory.Q.obj I) := by
  rw [pushPullDerivedIso_hom]
  exact comp_inv_comp_inv_comp_eq ((DerivedCategory.quotientCompQhIso _).app I)
    ((DerivedCategory.quotientCompQhIso _).app
      (((ringedPushPull Z).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)) _ _ _
    ((derivedPushforward (openInclusion Z)).mapIso (pullbackComparisonIso Z I)) _ _ _
    (DerivedCategory.quotientCompQhIso_hom_naturality (unitChain Z I))
    (derivedAdjunction_unit_fac (openInclusion Z) ((HomotopyCategory.quotient _
      (ComplexShape.up ℤ)).obj I))
    ((unit (openInclusion Z)).naturality ((DerivedCategory.quotientCompQhIso _).hom.app I))

/-- The inclusion of a smaller open into a larger one, as a morphism of ringed spaces. -/
abbrev openInclusionOfLE {Z Z' : X.Opens} (h : Z' ≤ Z) := (X.homOfLE h).toLRSHom.toShHom

/-- The inclusion of `Z'` into `Z` followed by that of `Z` into `X` is the inclusion of `Z'`. -/
theorem openInclusionOfLE_comp {Z Z' : X.Opens} (h : Z' ≤ Z) : openInclusionOfLE h ≫
    openInclusion Z = openInclusion Z' := by
  have := congrArg (fun k : Z'.toScheme ⟶ X ↦ k.toLRSHom.toShHom) (X.homOfLE_ι h)
  simpa only [Scheme.Hom.comp_toLRSHom, LocallyRingedSpace.comp_toShHom] using this

/-- A morphism `c` whose image under `F` is invertible can be cancelled after applying `F`. -/
private theorem map_eq_of_comp_eq {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D) {A B E : C}
    (c : A ⟶ B) (x y : B ⟶ E) [IsIso (F.map c)] (h : c ≫ x = c ≫ y) : F.map x = F.map y := by
  rw [← cancel_epi (F.map c), ← F.map_comp, ← F.map_comp, h]

/-- The image of `f ≫ g` is invertible when those of `f` and of `g` are. -/
private theorem isIso_map_of_eq_comp {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {A B E : C}
    (c : A ⟶ E) (f : A ⟶ B) (g : B ⟶ E) (h : c = f ≫ g) [IsIso (F.map f)] [IsIso (F.map g)] :
    IsIso (F.map c) := by
  rw [h, F.map_comp]
  infer_instance

/-- If `c ≫ t = u'`, `u' ≫ e' = η'`, `c ≫ e = η` and `η ≫ tr = η'`, then
`c ≫ t ≫ e' = c ≫ e ≫ tr`. -/
theorem comp_comp_eq_comp_comp_of_comp_eq {C : Type*} [Category* C] {A B B' E E' : C} (c : A ⟶ B)
    (t : B ⟶ B') (e' : B' ⟶ E') (u' : A ⟶ B') (e : B ⟶ E) (tr : E ⟶ E') (η : A ⟶ E)
    (η' : A ⟶ E') (h₁ : c ≫ t = u') (h₂ : u' ≫ e' = η') (h₃ : c ≫ e = η) (h₄ : η ≫ tr = η') :
    c ≫ t ≫ e' = c ≫ e ≫ tr := by
  rw [← Category.assoc, h₁, h₂, ← Category.assoc, h₃, h₄]

/-- **The restriction of a complex computes the derived transition.** -/
theorem Q_map_transitionChain_comp_pushPullDerivedIso {Z Z' : X.Opens} (h : Z' ≤ Z)
    (I : CochainComplex (RingedModules X) ℤ)
    [I.IsKInjective] :
    DerivedCategory.Q.map (transitionChain h I) ≫ (pushPullDerivedIso Z' I).hom =
      (pushPullDerivedIso Z I).hom ≫
        (transition (openInclusionOfLE h) (openInclusion Z) (openInclusion Z')
          (openInclusionOfLE_comp h)).app
          (DerivedCategory.Q.obj I) := by
  apply hom_ext_of_derivedPullback (openInclusion Z')
  have hiso := isIso_derivedPullback_map_unit_of_comp (openInclusionOfLE h) (openInclusion Z)
    (openInclusion Z')
    (openInclusionOfLE_comp h) (DerivedCategory.Q.obj I)
  have : IsIso ((derivedPullback (openInclusion Z')).map (DerivedCategory.Q.map (unitChain Z I))) :=
    @isIso_map_of_eq_comp _ _ _ _ (derivedPullback (openInclusion Z')) _ _ _
      (DerivedCategory.Q.map (unitChain Z I)) ((unit (openInclusion Z)).app
        (DerivedCategory.Q.obj I))
      (pushPullDerivedIso Z I).inv
      ((Iso.eq_comp_inv _).2 (Q_map_unitChain_comp_pushPullDerivedIso Z I)) hiso
      ((derivedPullback (openInclusion Z')).mapIso (pushPullDerivedIso Z I).symm).isIso_hom
  exact map_eq_of_comp_eq (derivedPullback (openInclusion Z'))
    (DerivedCategory.Q.map (unitChain Z I)) _ _
    (comp_comp_eq_comp_comp_of_comp_eq _ _ _ _ _ _ _ _
      ((DerivedCategory.Q.map_comp _ _).symm.trans
        (congrArg DerivedCategory.Q.map (unitChain_comp_transitionChain h I)))
      (Q_map_unitChain_comp_pushPullDerivedIso Z' I)
      (Q_map_unitChain_comp_pushPullDerivedIso Z I)
      (unit_comp_transitionApp (openInclusionOfLE h) (openInclusion Z) (openInclusion Z')
        (openInclusionOfLE_comp h) _))

end DerivedSequence

section Triangle

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- For an additive functor `F` and isomorphisms `eA`, `eB` carrying `F.map uA` to `ηA` and
`F.map uB` to `ηB`, the map `biprod.lift ηA ηB` corresponds to `F.map (biprod.lift uA uB)`. -/
private theorem biprod_lift_comp_mapIso_inv {C D : Type*} [Category* C] [Category* D]
    [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : D ⥤ C) [F.Additive]
    {I A B : D} (uA : I ⟶ A) (uB : I ⟶ B) {RA RB : C} (eA : F.obj A ≅ RA) (eB : F.obj B ≅ RB)
    (ηA : F.obj I ⟶ RA) (ηB : F.obj I ⟶ RB) (hA : F.map uA ≫ eA.hom = ηA)
    (hB : F.map uB ≫ eB.hom = ηB) :
    biprod.lift ηA ηB ≫ (biprod.mapIso eA eB).inv ≫ (F.mapBiprod A B).inv =
      F.map (biprod.lift uA uB) := by
  rw [← hA, ← hB, biprod.mapIso_inv, biprod.lift_map_assoc, Functor.mapBiprod_inv,
    biprod.lift_desc]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← F.map_comp, ← F.map_comp, ← F.map_add, ← biprod.lift_eq]

/-- For an additive functor `F` and isomorphisms `eA`, `eB`, `eW` carrying `F.map tA` to `dA`
and `F.map tB` to `dB`, the map `biprod.desc dA (-dB)` corresponds to
`F.map (biprod.desc tA (-tB))`. -/
private theorem biprod_desc_neg_comp_inv {C D : Type*} [Category* C] [Category* D] [Preadditive C]
    [Preadditive D] [HasBinaryBiproducts C] [HasBinaryBiproducts D] (F : D ⥤ C) [F.Additive]
    {A B W : D} (tA : A ⟶ W) (tB : B ⟶ W) {RA RB RW : C} (eA : F.obj A ≅ RA)
    (eB : F.obj B ≅ RB) (eW : F.obj W ≅ RW) (dA : RA ⟶ RW) (dB : RB ⟶ RW)
    (hA : F.map tA ≫ eW.hom = eA.hom ≫ dA) (hB : F.map tB ≫ eW.hom = eB.hom ≫ dB) :
    biprod.desc dA (-dB) ≫ eW.inv =
      ((biprod.mapIso eA eB).inv ≫ (F.mapBiprod A B).inv) ≫ F.map (biprod.desc tA (-tB)) := by
  have key : ∀ {P : D} {RP : C} (e : F.obj P ≅ RP) (t : P ⟶ W) (d : RP ⟶ RW),
      F.map t ≫ eW.hom = e.hom ≫ d → e.inv ≫ F.map t = d ≫ eW.inv := fun e t d h ↦ by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h, Category.assoc, eW.hom_inv_id, Category.comp_id]
  have hA' := key eA tA dA hA
  have hB' := key eB tB dB hB
  apply biprod.hom_ext'
  · rw [biprod.inl_desc_assoc, biprod.mapIso_inv, Category.assoc, biprod.inl_map_assoc,
      Functor.mapBiprod_inv, biprod.inl_desc_assoc, ← F.map_comp, biprod.inl_desc, hA']
  · rw [biprod.inr_desc_assoc, biprod.mapIso_inv, Category.assoc, biprod.inr_map_assoc,
      Functor.mapBiprod_inv, biprod.inr_desc_assoc, ← F.map_comp, biprod.inr_desc, F.map_neg,
      Preadditive.comp_neg, hB', Preadditive.neg_comp]

end Triangle

section DistinguishedTriangle

open RingedSpaceModuleAdjunction

variable {X : Scheme.{u}} (U V : X.Opens)

/-- The transition from `U` to `U ∩ V`. -/
abbrev transitionFst : restrictPush (openInclusion U) ⟶ restrictPush (openInclusion (U ⊓ V)) :=
  transition (openInclusionOfLE (inf_le_left : U ⊓ V ≤ U)) (openInclusion U) (openInclusion (U ⊓ V))
    (openInclusionOfLE_comp _)

/-- The transition from `V` to `U ∩ V`. -/
abbrev transitionSnd : restrictPush (openInclusion V) ⟶ restrictPush (openInclusion (U ⊓ V)) :=
  transition (openInclusionOfLE (inf_le_right : U ⊓ V ≤ V)) (openInclusion V)
    (openInclusion (U ⊓ V)) (openInclusionOfLE_comp _)

/-- **The Mayer–Vietoris triangle of a cover by two opens**, with the units of the derived
adjunctions as the first map and the difference of the two transitions as the second. -/
abbrev mayerVietorisTriangle (K : DerivedCategory (SheafOfModules.{u}
    (structureSheafRing X.toSheafedSpace)))
    (δ : (restrictPush (openInclusion (U ⊓ V))).obj K ⟶ K⟦(1 : ℤ)⟧) :
    Triangle (DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace))) :=
  Triangle.mk (biprod.lift ((unit (openInclusion U)).app K) ((unit (openInclusion V)).app K))
    (biprod.desc ((transitionFst U V).app K) (-(transitionSnd U V).app K)) δ

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts

/-- The binary biproduct of `Rj_{U*}Lj_U^*K` and `Rj_{V*}Lj_V^*K` exists. -/
instance hasBinaryBiproduct_restrictPush
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing X.toSheafedSpace))) :
    HasBinaryBiproduct ((restrictPush (openInclusion U)).obj K)
      ((restrictPush (openInclusion V)).obj K) :=
  inferInstance

/-- The binary biproduct of `j_{U*}j_U^*I` and `j_{V*}j_V^*I` exists. -/
instance hasBinaryBiproduct_pushPull (I : CochainComplex (RingedModules X) ℤ) :
    HasBinaryBiproduct (((ringedPushPull U).mapHomologicalComplex (ComplexShape.up ℤ)).obj I)
      (((ringedPushPull V).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  inferInstance

/-- For a K-injective complex `I` of injective modules, the Mayer–Vietoris triangle of the class
of `I` in the derived category is distinguished for some connecting map. -/
theorem exists_distinguished_mayerVietorisTriangle_Q_obj (hUV : U ⊔ V = ⊤)
    (I : CochainComplex (RingedModules X) ℤ)
    [I.IsKInjective] (hinj : ∀ n, Injective (C := SheafOfModules.{u} X.ringCatSheaf) (I.X n)) :
    ∃ δ, mayerVietorisTriangle U V (DerivedCategory.Q.obj I) δ ∈ distTriang _ := by
  have hS := mayerVietorisComplexSequence_shortExact U V hUV I hinj
  refine ⟨(pushPullDerivedIso (U ⊓ V) I).inv ≫
      DerivedCategory.triangleOfSESδ
        (C := SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)) hS,
    isomorphic_distinguished _ (DerivedCategory.triangleOfSES_distinguished
      (C := SheafOfModules.{u} (structureSheafRing X.toSheafedSpace)) hS) _ ?_⟩
  refine Triangle.isoMk _ _ (Iso.refl _)
    ((biprod.mapIso (pushPullDerivedIso U I) (pushPullDerivedIso V I)).symm ≪≫
      (DerivedCategory.Q.mapBiprod _ _).symm) (pushPullDerivedIso (U ⊓ V) I).symm ?_ ?_ ?_
  · exact (biprod_lift_comp_mapIso_inv DerivedCategory.Q (unitChain U I) (unitChain V I)
      (pushPullDerivedIso U I) (pushPullDerivedIso V I) _ _
      (Q_map_unitChain_comp_pushPullDerivedIso U I)
      (Q_map_unitChain_comp_pushPullDerivedIso V I)).trans (Category.id_comp _).symm
  · exact biprod_desc_neg_comp_inv DerivedCategory.Q _ _ (pushPullDerivedIso U I)
      (pushPullDerivedIso V I) (pushPullDerivedIso (U ⊓ V) I) _ _
      (Q_map_transitionChain_comp_pushPullDerivedIso (inf_le_left : U ⊓ V ≤ U) I)
      (Q_map_transitionChain_comp_pushPullDerivedIso (inf_le_right : U ⊓ V ≤ V) I)
  · exact (Category.assoc _ _ _).trans ((congrArg (fun k ↦ (pushPullDerivedIso (U ⊓ V) I).inv ≫
      DerivedCategory.triangleOfSESδ (C := SheafOfModules.{u} (structureSheafRing X.toSheafedSpace))
        hS ≫ k) (CategoryTheory.Functor.map_id _ _)).trans
      (congrArg (fun k ↦ (pushPullDerivedIso (U ⊓ V) I).inv ≫ k) (Category.comp_id _)))

/-- If the Mayer–Vietoris triangle of `K` is distinguished for some connecting map, then so is that
of an object isomorphic to `K`. -/
private theorem exists_distinguished_mayerVietorisTriangle_of_iso
    {K L : DerivedCategory (RingedModules X)} (e : K ≅ L)
    {δ : (restrictPush (openInclusion (U ⊓ V))).obj K ⟶ K⟦(1 : ℤ)⟧}
    (hδ : mayerVietorisTriangle U V K δ ∈ distTriang _) :
    ∃ δ', mayerVietorisTriangle U V L δ' ∈ distTriang _ := by
  refine ⟨(restrictPush (openInclusion (U ⊓ V))).map e.inv ≫ δ ≫ e.hom⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hδ _ ?_⟩
  refine Triangle.isoMk _ _ e.symm
    (biprod.mapIso ((restrictPush (openInclusion U)).mapIso e.symm)
      ((restrictPush (openInclusion V)).mapIso e.symm))
    ((restrictPush (openInclusion (U ⊓ V))).mapIso e.symm) ?_ ?_ ?_
  · apply biprod.hom_ext
    · simp only [Triangle.mk_mor₁, Iso.symm_hom, biprod.mapIso_hom, Functor.mapIso_hom,
        Category.assoc, biprod.lift_map, biprod.lift_fst]
      exact ((unit (openInclusion U)).naturality e.inv).symm
    · simp only [Triangle.mk_mor₁, Iso.symm_hom, biprod.mapIso_hom, Functor.mapIso_hom,
        Category.assoc, biprod.lift_map, biprod.lift_snd]
      exact ((unit (openInclusion V)).naturality e.inv).symm
  · apply biprod.hom_ext'
    · simp only [Triangle.mk_mor₂, Iso.symm_hom, biprod.mapIso_hom, Functor.mapIso_hom,
        biprod.inl_desc, biprod.inl_map_assoc]
      rw [biprod.inl_desc_assoc]
      exact ((transitionFst U V).naturality e.inv).symm
    · simp only [Triangle.mk_mor₂, Iso.symm_hom, biprod.mapIso_hom, Functor.mapIso_hom,
        biprod.inr_desc, biprod.inr_map_assoc, Preadditive.comp_neg]
      rw [biprod.inr_desc_assoc, Preadditive.neg_comp]
      exact congrArg Neg.neg ((transitionSnd U V).naturality e.inv).symm
  · simp only [Triangle.mk_mor₃, Iso.symm_hom, Functor.mapIso_hom, Category.assoc,
      ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id, Category.comp_id]

/-- **The Mayer–Vietoris triangle of a cover by two opens** ([Stacks, Tag 08BV]): it is
distinguished for some connecting map. -/
theorem exists_distinguished_mayerVietorisTriangle (hUV : U ⊔ V = ⊤)
    (K : DerivedCategory (RingedModules X)) :
    ∃ δ, mayerVietorisTriangle U V K δ ∈ distTriang _ := by
  let M := DerivedCategory.Q.objPreimage K
  let I := (DCAG.Injectives.kInjectiveResolutionFunctor (RingedModules X)).obj M
  have : IsIso (DerivedCategory.Q.map
      ((DCAG.Injectives.kInjectiveResolutionInclusion (RingedModules X)).app M)) := by
    rw [DerivedCategory.isIso_Q_map_iff_quasiIso]
    infer_instance
  let e : DerivedCategory.Q.obj I ≅ K :=
    (asIso (DerivedCategory.Q.map
      ((DCAG.Injectives.kInjectiveResolutionInclusion (RingedModules X)).app M))).symm ≪≫
      DerivedCategory.Q.objObjPreimageIso K
  obtain ⟨δ, hδ⟩ := exists_distinguished_mayerVietorisTriangle_Q_obj U V hUV I
    (fun n ↦ DCAG.Injectives.kInjectiveResolutionFunctor_obj_X_injective _ M n)
  exact exists_distinguished_mayerVietorisTriangle_of_iso U V e hδ

end DistinguishedTriangle

end DCAG.Cohomology.DerivedMayerVietoris

end
