/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitChartTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartOfOpenThetaTransport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleHomEquiv
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import SchemeTheory.CohomologyOfSchemes.Coherent.HomColimit.FirstDisplaySurjectivity
public import SchemeTheory.Schemes.ModulesOverOpenSliceHom

/-!
# Extension of a morphism over an étale chart

Let `ℐ` be a sheaf of ideals on an algebraic space `X`, `U = X ∖ V(ℐ)`, and `𝒢`, `ℱ` modules on `X`.
A morphism `θ : 𝒢|_U ⟶ ℱ|_U` is carried to the scheme of an étale chart `A` of `X`.  There, if the
scheme is Noetherian, it extends to a morphism `Iᵏ · 𝒢|_A ⟶ ℱ|_A` for some `k` ([Stacks, Tag 01YB]).

## Main definitions

* `chartPush`: the restriction of a module to the scheme of a chart, as a direct image.
* `chartSchemeModuleIsoChartPush`: its comparison with `chartSchemeModule`.
* `chartThetaOver`: the morphism on the scheme of the chart given by `θ`.
* `chartPushFactor`: the morphism `(ℐᵏ𝒢)|_A ⟶ Iᵏ · 𝒢|_A`.
* `chartAlpha`: the morphism `(ℐᵏ𝒢)|_A ⟶ ℱ|_A` on the slice at `A` given by one on the scheme.

## Main results

* `exists_homRestrict_eq_chartThetaOver`: the extension on the scheme of the chart.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 03EM, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (M : SheafOfModules.{u} (structureRingSheaf B S hS X))

/-! ### The chart restriction, as a direct image -/

/-- The restriction of an `𝒪_X`-module to the scheme of a chart, as a direct image. -/
abbrev chartPush (A : SmallEtale B S hS X.1) :
    AlgebraicGeometry.Scheme.Modules (chartScheme A) :=
  (SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).obj M

/-- The sections of `chartPush` over an open of the chart's scheme are the sections of the module
over the étale chart of that open. -/
theorem chartPush_obj (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens) :
    (chartPush B S hS X M A).val.obj (op V) =
      (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).obj
        (M.val.obj (op (openChartOfComparison B S hS X A V))) :=
  chartComparisonPushforward_obj_val_obj B S hS X M A V

/-- The equality `chartPush_obj` as a linear equivalence. -/
def chartPushEquiv (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens) :
    (chartPush B S hS X M A).val.obj (op V)
      ≃ₗ[(chartScheme A).ringCatSheaf.obj.obj (op V)]
        (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).obj
          (M.val.obj (op (openChartOfComparison B S hS X A V))) :=
  (eqToIso (chartPush_obj B S hS X M A V)).toLinearEquiv

/-- The equivalence `chartPushEquiv` is the identity on elements. -/
theorem chartPushEquiv_apply (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (x : (chartPush B S hS X M A).val.obj (op V)) :
    chartPushEquiv B S hS X M A V x = x := rfl

/-- The sections identification of `chartPush` is semilinear over `chartSectionsRingHom`. -/
theorem chartPushEquiv_smul (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (r : (chartScheme A).ringCatSheaf.obj.obj (op V))
    (x : (chartPush B S hS X M A).val.obj (op V)) :
    chartPushEquiv B S hS X M A V (r • x) =
      chartSectionsRingHom B S hS X A V r •
        (show M.val.obj (op (openChartOfComparison B S hS X A V)) from
          chartPushEquiv B S hS X M A V x) :=
  (map_smul (chartPushEquiv B S hS X M A V) r x).trans
    (ModuleCat.restrictScalars.smul_def' (chartSectionsRingHom B S hS X A V) r _)

/-! ### Quasi-coherence and coherence of `chartPush` -/

/-- `chartSchemeModuleIsoRestrictModule` as an isomorphism of sheaves of modules over the structure
sheaf of the chart's scheme. -/
def chartSchemeModuleIsoRestrictModuleSheaf (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    (chartSchemeModule B S hS X M hM A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ≅
      ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
            (chartSchemeEtaleModule B S hS X M hM A) :
          SheafOfModules.{u} (chartScheme A).ringCatSheaf) :=
  chartSchemeModuleIsoRestrictModule B S hS X M hM A

/-- The module `chartPush` is the restriction to the scheme of the chart of
`chartSchemeEtaleModule`. -/
theorem restrictModule_chartSchemeEtaleModule_eq_chartPush (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    ((_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
          (chartScheme A) (chartFppfObject B S hS X A).left.property).obj
            (chartSchemeEtaleModule B S hS X M hM A) :
          SheafOfModules.{u} (chartScheme A).ringCatSheaf)
      = chartPush B S hS X M A :=
  restrictModule_chartSchemeEtaleModule_eq_pushforward B S hS X M hM A

/-- For a quasi-coherent `𝒪_X`-module, `chartSchemeModule` and `chartPush` are isomorphic. -/
def chartSchemeModuleIsoChartPush (hM : M.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :
    (chartSchemeModule B S hS X M hM A : SheafOfModules.{u} (chartScheme A).ringCatSheaf) ≅
      chartPush B S hS X M A :=
  chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A ≪≫
    eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X M hM A)

/-- The two factors of `chartSchemeModuleIsoChartPush`. -/
theorem chartSchemeModuleIsoChartPush_eq (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    chartSchemeModuleIsoChartPush B S hS X M hM A =
      chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A ≪≫
        eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X M hM A) := rfl

/-- The two factors of the morphism of `chartSchemeModuleIsoChartPush`. -/
theorem chartSchemeModuleIsoChartPush_hom (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    (chartSchemeModuleIsoChartPush B S hS X M hM A).hom =
      (chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom ≫
        (eqToIso (restrictModule_chartSchemeEtaleModule_eq_chartPush B S hS X M hM A)).hom :=
  (congrArg Iso.hom (chartSchemeModuleIsoChartPush_eq B S hS X M hM A)).trans
    (Iso.trans_hom _ _)

/-- The components of `chartSchemeModuleIsoRestrictModuleSheaf`. -/
theorem chartSchemeModuleIsoRestrictModuleSheaf_hom_val_app (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens) :
    (chartSchemeModuleIsoRestrictModuleSheaf B S hS X M hM A).hom.val.app (op V) =
      (chartSchemeModuleIsoRestrictModule B S hS X M hM A).hom.val.app (op V) := rfl

/-- The restriction `chartPush` of a quasi-coherent `𝒪_X`-module is quasi-coherent. -/
theorem isQuasicoherent_chartPush (hM : M.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) :
    SheafOfModules.IsQuasicoherent (chartPush B S hS X M A) :=
  ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent (chartScheme A).ringCatSheaf)
    (chartSchemeModuleIsoChartPush B S hS X M hM A)
    (isQuasicoherent_chartSchemeModule B S hS X M hM A)

/-- The restriction `chartPush` of a coherent `𝒪_X`-module is of finite type. -/
theorem isFiniteType_chartPush (hM : IsCoherent B S hS X.1 X.2 M)
    (A : SmallEtale B S hS X.1) :
    (chartPush B S hS X M A).IsFiniteType :=
  have _hft0 := isFiniteType_chartSchemeModule_of_isCoherent B S hS X M hM A
  DCAG.SheafOfModules.isFiniteType_of_iso
    (chartSchemeModuleIsoChartPush B S hS X M hM.toIsQuasicoherentOnSite A)

/-- The restriction `chartPush` of a coherent `𝒪_X`-module is coherent if the scheme of the chart is
locally Noetherian. -/
theorem isCoherent_chartPush (hM : IsCoherent B S hS X.1 X.2 M)
    (A : SmallEtale B S hS X.1) (hV : IsLocallyNoetherian (chartScheme A)) :
    SheafOfModules.IsCoherent (chartPush B S hS X M A) :=
  have _hln : IsLocallyNoetherian (chartScheme A) := hV
  have _hqc := isQuasicoherent_chartPush B S hS X M hM.toIsQuasicoherentOnSite A
  have _hft := isFiniteType_chartPush B S hS X M hM A
  DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isQuasicoherent_of_isFiniteType _

/-! ### The transport of `θ` to a chart -/

variable (I : IdealSheaves B S hS X.1 X.2)
  (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
  (G F : Modules.{u, u} B S hS X.1 X.2)
  (θ : (restrictToIdealComplement B S hS X I).obj G ⟶
    (restrictToIdealComplement B S hS X I).obj F)

/-- The component of `θ : 𝒢|_U ⟶ ℱ|_U` over an open of the chart's scheme that misses the support of
the ideal. -/
def chartTheta (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
      (chartScheme A).Opens)) :
    (chartPush B S hS X G A).val.obj (op V) ⟶ (chartPush B S hS X F A).val.obj (op V) :=
  (ModuleCat.restrictScalars (chartSectionsRingHom B S hS X A V)).map
    (homOnChart B S hS X I G F θ
      ((pc_idealComplementChart B S hS X I hIc A V hV).trans
        (openChart_eq_chartLocalization_opensObj B S hS X A V).symm))

/-- The component of `θ` at a chart's open is the transported component of `θ` on the sections over
the étale chart which that open cuts out. -/
theorem chartTheta_apply (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
      (chartScheme A).Opens))
    (x : (chartPush B S hS X G A).val.obj (op V)) :
    (chartTheta B S hS X I hIc G F θ A V hV).hom x =
      (homOnChart B S hS X I G F θ
        ((pc_idealComplementChart B S hS X I hIc A V hV).trans
          (openChart_eq_chartLocalization_opensObj B S hS X A V).symm)).hom x := rfl

/-- The component of `θ` at a chart's open, as a linear map on sections. -/
def chartThetaLinear (A : SmallEtale B S hS X.1) (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
      (chartScheme A).Opens)) :
    Γ(chartPush B S hS X G A, V) →ₗ[Γ(chartScheme A, V)] Γ(chartPush B S hS X F A, V) :=
  (chartTheta B S hS X I hIc G F θ A V hV).hom

/-- The restriction maps of `chartPush`, read on a section. -/
theorem chartPush_presheaf_map_apply (A : SmallEtale B S hS X.1)
    {V' V : (chartScheme A).Opens} (h : V' ≤ V) (x : Γ(chartPush B S hS X M A, V)) :
    (chartPush B S hS X M A).presheaf.map (homOfLE h).op x =
      M.val.map (openChartOfComparisonHom B S hS X A h).op x := rfl

/-- The components of `θ` at the opens of a chart's scheme commute with restriction. -/
theorem chartThetaLinear_naturality (A : SmallEtale B S hS X.1)
    (V V' : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
      (chartScheme A).Opens))
    (hV'V : V' ≤ V) (g : Γ(chartPush B S hS X G A, V)) :
    (chartPush B S hS X F A).presheaf.map (homOfLE hV'V).op
        (chartThetaLinear B S hS X I hIc G F θ A V hV g) =
      chartThetaLinear B S hS X I hIc G F θ A V' (hV'V.trans hV)
        ((chartPush B S hS X G A).presheaf.map (homOfLE hV'V).op g) :=
  (chartPush_presheaf_map_apply B S hS X F A hV'V _).trans
    (complementHomOnChart_naturality_of_eq B S hS X I G F θ hIc A hV'V hV
      (openChart_eq_chartLocalization_opensObj B S hS X A V').symm
      (openChart_eq_chartLocalization_opensObj B S hS X A V).symm
      (openChartOfComparisonHom B S hS X A hV'V) g).symm

/-- The morphism of the restrictions to the chart's scheme, over the complement of the support of
the ideal, given by `θ : 𝒢|_U ⟶ ℱ|_U`. -/
def chartThetaOver (A : SmallEtale B S hS X.1) :
    (chartPush B S hS X G A).over
        ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
          (chartScheme A).Opens) ⟶
      (chartPush B S hS X F A).over
        ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
          (chartScheme A).Opens) :=
  AlgebraicGeometry.Scheme.Modules.overHomOfSections _
    (fun V hV ↦ chartThetaLinear B S hS X I hIc G F θ A V hV)
    (fun V V' hVW hV'V g ↦
      chartThetaLinear_naturality B S hS X I hIc G F θ A V V' hVW hV'V g)

/-- The transport of `θ` to a chart, read on the sections over a Zariski open off the support. -/
theorem overApp_chartThetaOver (A : SmallEtale B S hS X.1) {V : (chartScheme A).Opens}
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl :
      (chartScheme A).Opens))
    (g : Γ(chartPush B S hS X G A, V)) :
    DCAG.AlgebraicGeometry.IdealPowerColimit.overApp
        (chartThetaOver B S hS X I hIc G F θ A) hV g =
      (chartTheta B S hS X I hIc G F θ A V hV).hom g := rfl

/-! ### `ℐᵏ𝒢` on the chart sits inside `Iᵏ` times `𝒢` on the chart -/

/-- The chart restriction of the inclusion `ℐᵏ𝒢 ⟶ 𝒢`. -/
abbrev chartPushι (A : SmallEtale B S hS X.1) (k : ℕ) :
    chartPush B S hS X (idealPowModule I k G) A ⟶ chartPush B S hS X G A :=
  (SheafOfModules.pushforward.{u} (chartComparisonRingMap B S hS X A)).map
    (idealPowModuleι I k G)

/-- The restriction to an affine open of the chart's scheme of a section of the chart restriction of
`ℐᵏ𝒢`, read through the chart sections identification, is a section of `ℐᵏ𝒢` over the étale chart
which that affine open cuts out. -/
theorem chartPushι_app_mem_chartSubmodule (A : SmallEtale B S hS X.1) (k : ℕ)
    {V : (chartScheme A).Opens}
    (x : (chartPush B S hS X (idealPowModule I k G) A).val.obj (op V))
    (W : (chartScheme A).affineOpens) (hW : W.1 ≤ V) :
    (chartPushEquiv B S hS X G A W.1).toAddEquiv
        ((chartPush B S hS X G A).presheaf.map (homOfLE hW).op
          (((chartPushι B S hS X I G A k).val.app (op V)).hom x))
      ∈ chartSubmodule B S hS X.1 X.2 (idealPowSubmodule I k G)
          (openChartOfComparison B S hS X A W.1) := by
  have hnat := PresheafOfModules.naturality_apply (idealPowModuleι I k G).val
    (openChartOfComparisonHom B S hS X A hW).op x
  have hrfl : (chartPushEquiv B S hS X G A W.1).toAddEquiv
        ((chartPush B S hS X G A).presheaf.map (homOfLE hW).op
          (((chartPushι B S hS X I G A k).val.app (op V)).hom x)) =
      (G.val.map (openChartOfComparisonHom B S hS X A hW).op).hom
        (((idealPowModuleι I k G).val.app
          (op (openChartOfComparison B S hS X A V))).hom x) := rfl
  refine Eq.mpr (congrArg (fun y : G.val.obj (op (openChartOfComparison B S hS X A W.1)) ↦
    y ∈ chartSubmodule B S hS X.1 X.2 (idealPowSubmodule I k G)
      (openChartOfComparison B S hS X A W.1)) (hrfl.trans hnat.symm)) ?_
  exact ((idealPowModule I k G).val.map
    (openChartOfComparisonHom B S hS X A hW).op).hom x |>.2

/-- The restriction to a chart of `ℐᵏ𝒢` maps into `Iᵏ` times the restriction of `𝒢`. -/
theorem chartPushι_app_mem (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ)
    (Y : ((chartScheme A).Opens)ᵒᵖ)
    (x : (chartPush B S hS X (idealPowModule I k G) A).val.obj Y) :
    ((chartPushι B S hS X I G A k).val.app Y).hom x ∈
      (DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple
        (idealSheafDataOfChart B S hS X I hIc A) k
          (chartPush B S hS X G A)).toSubmodule.obj Y := by
  obtain ⟨V⟩ := Y
  have _hqc := isQuasicoherent_chartPush B S hS X G hGq A
  refine Eq.mpr (congrArg (fun P : (chartPush B S hS X G A).Submodule ↦
      ((chartPushι B S hS X I G A k).val.app (op V)).hom x ∈ P.toSubmodule.obj (op V))
    (DCAG.AlgebraicGeometry.IdealPowerComparison.idealPowerMultiple_eq_idealPowSmul
      (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A))) ?_
  exact mem_obj_idealPowSmul_of_forall_chart B S hS X.1 X.2 I hIq G hGq k
    (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A)
    (fun W _ ↦ openChartOfComparison B S hS X A W.1)
    (fun W _ ↦ isAffine_chartScheme_openChartOfComparison B S hS X A W.2)
    (fun W _ ↦ chartSectionsRingHom B S hS X A W.1)
    (fun W _ ↦ surjective_chartSectionsRingHom B S hS X A W.1)
    (fun W _ ↦ (chartPushEquiv B S hS X G A W.1).toAddEquiv)
    (fun W _ r y ↦ chartPushEquiv_smul B S hS X G A W.1 r y)
    (fun W _ ↦ map_chartSectionsRingHom_openChartIdeal B S hS X I A W.1)
    (fun W hW ↦ chartPushι_app_mem_chartSubmodule B S hS X I G A k x W hW)

/-- The morphism from the restriction of `ℐᵏ𝒢` to a chart to `Iᵏ` times the restriction of `𝒢`. -/
def chartPushFactor (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ) :
    chartPush B S hS X (idealPowModule I k G) A ⟶
      DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) :=
  SheafOfModules.Submodule.factorThru _ (chartPushι B S hS X I G A k)
    (fun Y x ↦ chartPushι_app_mem B S hS X I hIc G hIq hGq A k Y x)

/-- The morphism `chartPushFactor` followed by the inclusion is the restriction of `ℐᵏ𝒢 ⟶ 𝒢`. -/
theorem chartPushFactor_comp_ι (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) (k : ℕ) :
    chartPushFactor B S hS X I hIc G hIq hGq A k ≫
        DCAG.AlgebraicGeometry.IdealPowerColimit.submoduleι
          (DCAG.AlgebraicGeometry.IdealPower.idealPowerMultiple
            (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A)) =
      chartPushι B S hS X I G A k :=
  SheafOfModules.Submodule.factorThru_ι _ (chartPushι B S hS X I G A k)
    (chartPushι_app_mem B S hS X I hIc G hIq hGq A k)

/-! ### The extension on the scheme of the chart -/

/-- If the scheme of the chart is Noetherian, then for some `k` the morphism `chartThetaOver` is the
restriction of a morphism from `Iᵏ` times the restriction of `𝒢`: this is [Stacks, Tag 01YB]. -/
theorem exists_homRestrict_eq_chartThetaOver (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1)
    (hNo : _root_.AlgebraicGeometry.IsNoetherian (chartScheme A)) :
    ∃ (k : ℕ) (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
          chartPush B S hS X F A),
      DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
          (idealSheafDataOfChart B S hS X I hIc A)
          (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
            (idealSheafDataOfChart B S hS X I hIc A)) φ =
        chartThetaOver B S hS X I hIc G F θ A :=
  have _hno : _root_.AlgebraicGeometry.IsNoetherian (chartScheme A) := hNo
  have _hcoh := isCoherent_chartPush B S hS X G hG A hNo.toIsLocallyNoetherian
  have _hqc := isQuasicoherent_chartPush B S hS X F hFq A
  DCAG.AlgebraicGeometry.IdealPowerColimit.exists_homRestrict_eq
    (idealSheafDataOfChart B S hS X I hIc A) (chartPush B S hS X G A)
    (chartPush B S hS X F A) (chartThetaOver B S hS X I hIc G F θ A)

/-! ### Back to the slice of the small étale site of `X` -/

/-- If `ℐ` is quasi-coherent and `𝒢` is coherent on a Noetherian algebraic space, then `ℐᵏ𝒢` is
quasi-coherent. -/
theorem isQuasicoherentOnSite_idealPowModule
    (hN : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hG : IsCoherent B S hS X.1 X.2 G)
    (k : ℕ) : (idealPowModule I k G).IsQuasicoherentOnSite :=
  have : Fact (HasEtaleLocalProperty B S hS X.1
      (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) := ⟨hN.2.2⟩
  (isCoherent_idealPowModule_of_isQuasicoherentOnSite B S hS X.1 X.2 I k G hG
    hIq).toIsQuasicoherentOnSite

/-- A morphism from `Iᵏ` times the restriction of `𝒢` on the chart's scheme, as a morphism from
`ℐᵏ𝒢` on the slice at the chart. -/
def chartAlpha (hN : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hFq : F.IsQuasicoherentOnSite) (hG : IsCoherent B S hS X.1 X.2 G)
    (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A) :
    (idealPowModule I k G).over A ⟶ F.over A :=
  (chartSchemeModuleHomEquiv B S hS X (idealPowModule I k G) F
      (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) hFq A).symm
    ((chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G)
          (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) A).hom ≫
      chartPushFactor B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k ≫ φ ≫
        (chartSchemeModuleIsoChartPush B S hS X F hFq A).inv)

end AlgebraicGeometry.Space

end
