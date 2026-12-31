/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartProdHomRestrictAgreement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartAlphaBaseCase
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartIdealPowHomEquiv
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsOnSite
public import Preliminaries.CommutativeAlgebra.TensorProduct.SubmoduleFaithfullyFlatDescent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartHomRestrSliceBridge
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartPushTransitionNaturality

/-!
# Agreement of the transported morphisms on the self-product of a chart

Let `ℐ` be a sheaf of ideals on an algebraic space `X` that is cartesian on affine charts, `U` the
complement of its zero locus, `𝒢` coherent, `ℱ` quasi-coherent and `θ : 𝒢|_U ⟶ ℱ|_U`. On an étale
chart `A` a power of `ℐ` gives an extension `α : (ℐᵏ𝒢)|_A ⟶ ℱ|_A` of `θ`. The two restrictions of
`α` to `A × A` agree on the complement of the support of `ℐ`.

## Main results

* `AlgebraicGeometry.Space.surjective_idealPowModuleι_val_app_of_pc_eq`: the inclusion `ℐᵏ𝒢 ⟶ 𝒢` is
  surjective over the charts of `U`.
* `AlgebraicGeometry.Space.homRestrict_eq_of_chartAlphaSheaf_val_eq_homRestr_prod`: the agreement on
  the scheme of `A × A`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe u

namespace DCAG.PresheafOfModules

universe v₁ u₁ t₁

variable {C : Type u₁} [Category.{v₁} C] (O : Cᵒᵖ ⥤ CommRingCat)

/-- The restriction of a morphism to a smaller slice is compatible with a morphism of the source. -/
theorem homRestr_restrFun_map_comp (M M' N : _root_.PresheafOfModules.{t₁} (ringPresheaf O))
    (u : M ⟶ M') {V U : C} (f : V ⟶ U)
    (α : (restrFun O U).obj M' ⟶ (restrFun O U).obj N) :
    homRestr O M N f ((restrFun O U).map u ≫ α) =
      (restrFun O V).map u ≫ homRestr O M' N f α := rfl

/-- Two restrictions of a morphism to a slice agree at a section if the components of the morphism
at the two images of the object do. -/
private theorem homRestr_app_eq_of_app_apply_eq (M N : _root_.PresheafOfModules.{t₁}
    (ringPresheaf O))
    {V U : C} (p q : V ⟶ U) (α : (restrFun O U).obj M ⟶ (restrFun O U).obj N) (Z : (Over V)ᵒᵖ)
    (x : ((restrFun O V).obj M).obj Z)
    (h : (α.app (op (Over.mk (Z.unop.hom ≫ p)))).hom x =
      (α.app (op (Over.mk (Z.unop.hom ≫ q)))).hom x) :
    ((homRestr O M N p α).app Z).hom x = ((homRestr O M N q α).app Z).hom x :=
  (homRestr_app_apply O M N p α Z x).trans
    (h.trans (homRestr_app_apply O M N q α Z x).symm)

end DCAG.PresheafOfModules

namespace DCAG.AlgebraicGeometry.IdealPowerColimit

universe u₂

variable {Y : _root_.AlgebraicGeometry.Scheme.{u₂}}

/-- Two morphisms from `Iⁿ G` have the same restriction to the complement of the support of `I` if
their components over all open subschemes of the complement agree. -/
theorem homRestrict_eq_of_forall_app (I : Y.IdealSheafData) {G F : Y.Modules} {n : ℕ}
    (ψ₁ ψ₂ : idealPowSmul I n G ⟶ F)
    (h : ∀ V : Y.Opens, V ≤ (I.support.compl : Y.Opens) →
      ∀ x : Γ(idealPowSmul I n G, V), ψ₁.app V x = ψ₂.app V x) :
    homRestrict I (disjoint_supportCompl_support I) ψ₁ =
      homRestrict I (disjoint_supportCompl_support I) ψ₂ :=
  DCAG.SheafOfModules.hom_ext_val_app_apply fun Z g ↦
    (val_homRestrict_app I (disjoint_supportCompl_support I) ψ₁ Z g).trans
      ((h Z.unop.left (leOfHom Z.unop.hom) _).trans
        (val_homRestrict_app I (disjoint_supportCompl_support I) ψ₂ Z g).symm)

end DCAG.AlgebraicGeometry.IdealPowerColimit

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

variable (I : IdealSheaves B S hS X.1 X.2)

/-- The inclusion `ℐᵏ𝒢 ⟶ 𝒢` is surjective on the sections over a chart of the complement of the zero
locus of `ℐ`. -/
theorem surjective_idealPowModuleι_val_app_of_pc_eq (G : Modules.{u, u} B S hS X.1 X.2) (k : ℕ)
    {P : SmallEtale B S hS (idealComplement B S hS X I).1} {Q : SmallEtale B S hS X.1}
    (hP : pc B S hS X I P = Q) :
    Function.Surjective ((idealPowModuleι I k G).val.app (op Q)).hom := by
  subst hP
  exact fun z ↦ ⟨⟨z, mem_idealPowSubmodule_pc B S hS X I k G P z⟩, rfl⟩

variable (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
    (G F : Modules.{u, u} B S hS X.1 X.2)

/-- The chart of the complement of the zero locus that an open subscheme off the support defines
maps to the chart of `X` that it defines. -/
private theorem pc_idealComplementChart_eq_openChartOfComparison (A : SmallEtale B S hS X.1)
    (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl : (chartScheme A).Opens)) :
    pc B S hS X I (idealComplementChart B S hS X I hIc A V hV) =
      openChartOfComparison B S hS X A V :=
  (pc_idealComplementChart B S hS X I hIc A V hV).trans
    (openChart_eq_chartLocalization_opensObj B S hS X A V).symm

/-- Over an open subscheme off the support, every section of `Iᵏ` times the restriction of `𝒢` comes
from a section of the restriction of `ℐᵏ𝒢`. -/
private theorem exists_chartPushFactor_val_app_eq
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hGq : G.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (k : ℕ) (V : (chartScheme A).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc A).support.compl : (chartScheme A).Opens))
    (x : Γ(DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A), V)) :
    ∃ y : (chartPush B S hS X (idealPowModule I k G) A).val.obj (op V),
      ((chartPushFactor B S hS X I hIc G hIq hGq A k).val.app (op V)).hom y = x := by
  obtain ⟨w, hw⟩ := surjective_idealPowModuleι_val_app_of_pc_eq B S hS X I G k
    (pc_idealComplementChart_eq_openChartOfComparison B S hS X I hIc A V hV)
    (chartPushEquiv B S hS X G A V x.1)
  obtain ⟨y, hy⟩ := (chartPushEquiv B S hS X (idealPowModule I k G) A V).surjective w
  refine ⟨y, (chartPushFactor_val_app_apply B S hS X I hIc G hIq hGq A k V y).trans
    (Subtype.ext ?_)⟩
  refine (chartPushEquiv B S hS X G A V).injective ?_
  refine (chartPushEquiv_chartPushι_apply B S hS X I G A k V y).trans ?_
  exact (congrArg (fun z : (idealPowModule I k G).val.obj
      (op (openChartOfComparison B S hS X A V)) ↦
    ((idealPowModuleι I k G).val.app (op (openChartOfComparison B S hS X A V))).hom z) hy).trans
    hw

variable (θ : (restrictToIdealComplement B S hS X I).obj G ⟶
    (restrictToIdealComplement B S hS X I).obj F) (hNo : IsNoetherian B S hS X.1)
    (hIq : I.toSheafOfModules.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite)
    (hG : IsCoherent B S hS X.1 X.2 G) (A : SmallEtale B S hS X.1) (k : ℕ)

/-- The components of the extension of `θ` at the two images in `A` of an open subscheme of `A × A`
off the support agree. -/
private theorem chartAlphaSheaf_val_app_over_mk_prod_eq
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A)
    (V : (chartScheme (A ⨯ A : SmallEtale B S hS X.1)).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc (A ⨯ A)).support.compl :
      (chartScheme (A ⨯ A : SmallEtale B S hS X.1)).Opens))
    (x : (idealPowModule I k G).val.obj
      (op (openChartOfComparisonOver B S hS X (A ⨯ A) V).left)) :
    ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val.app
          (op (Over.mk ((openChartOfComparisonOver B S hS X (A ⨯ A) V).hom ≫
            Limits.prod.fst)))).hom x =
      ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val.app
        (op (Over.mk ((openChartOfComparisonOver B S hS X (A ⨯ A) V).hom ≫
          Limits.prod.snd)))).hom x :=
  have hpc : pc B S hS X I (idealComplementChart B S hS X I hIc (A ⨯ A) V hV) =
      (openChartOfComparisonOver B S hS X (A ⨯ A) V).left :=
    pc_idealComplementChart_eq_openChartOfComparison B S hS X I hIc (A ⨯ A) V hV
  (chartAlphaSheaf_val_app_eq_homOnChart_of_homRestrict B S hS X I hIc G F θ hNo hIq hFq hG
        A k φ hφ hpc
        ((openChartOfComparisonOver B S hS X (A ⨯ A) V).hom ≫ Limits.prod.fst) x).trans
    (chartAlphaSheaf_val_app_eq_homOnChart_of_homRestrict B S hS X I hIc G F θ hNo hIq hFq
      hG A k φ hφ hpc
      ((openChartOfComparisonOver B S hS X (A ⨯ A) V).hom ≫ Limits.prod.snd) x).symm

/-- Two morphisms on the scheme of `A × A` whose transports are the two restrictions of the
extension of `θ` have the same transport over an open subscheme off the support. -/
theorem chartAlphaSheaf_val_app_eq_of_val_eq_homRestr_prod
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A)
    (ψ₁ ψ₂ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc (A ⨯ A)) k
        (chartPush B S hS X G (A ⨯ A)) ⟶ chartPush B S hS X F (A ⨯ A))
    (h₁ : (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG (A ⨯ A) k ψ₁).val =
      homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I k G).val F.val
        (Limits.prod.fst : (A ⨯ A : SmallEtale B S hS X.1) ⟶ A)
        (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val)
    (h₂ : (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG (A ⨯ A) k ψ₂).val =
      homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I k G).val F.val
        (Limits.prod.snd : (A ⨯ A : SmallEtale B S hS X.1) ⟶ A)
        (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val)
    (V : (chartScheme (A ⨯ A : SmallEtale B S hS X.1)).Opens)
    (hV : V ≤ ((idealSheafDataOfChart B S hS X I hIc (A ⨯ A)).support.compl :
      (chartScheme (A ⨯ A : SmallEtale B S hS X.1)).Opens))
    (x : ((restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2)
        (A ⨯ A : SmallEtale B S hS X.1)).obj (idealPowModule I k G).val).obj
      (op (openChartOfComparisonOver B S hS X (A ⨯ A) V))) :
    ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG (A ⨯ A) k ψ₁).val.app
          (op (openChartOfComparisonOver B S hS X (A ⨯ A) V))).hom x =
      ((chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG (A ⨯ A) k ψ₂).val.app
        (op (openChartOfComparisonOver B S hS X (A ⨯ A) V))).hom x := by
  refine Eq.trans (congrArg
    (fun m : (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2)
          (A ⨯ A : SmallEtale B S hS X.1)).obj (idealPowModule I k G).val ⟶
        (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2)
          (A ⨯ A : SmallEtale B S hS X.1)).obj F.val ↦
      (m.app (op (openChartOfComparisonOver B S hS X (A ⨯ A) V))).hom x) h₁) ?_
  refine Eq.trans ?_ (congrArg
    (fun m : (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2)
          (A ⨯ A : SmallEtale B S hS X.1)).obj (idealPowModule I k G).val ⟶
        (restrFun (smallEtaleStructurePresheaf B S hS X.1 X.2)
          (A ⨯ A : SmallEtale B S hS X.1)).obj F.val ↦
      (m.app (op (openChartOfComparisonOver B S hS X (A ⨯ A) V))).hom x) h₂.symm)
  exact DCAG.PresheafOfModules.homRestr_app_eq_of_app_apply_eq
    (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I k G).val F.val
    Limits.prod.fst Limits.prod.snd
    (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val
    (op (openChartOfComparisonOver B S hS X (A ⨯ A) V)) x
    (chartAlphaSheaf_val_app_over_mk_prod_eq B S hS X I hIc G F θ hNo hIq hFq hG A k φ hφ
      V hV x)

/-- Two morphisms on the scheme of `A × A` whose transports are the two restrictions of the
extension of `θ` agree on the complement of the support. -/
theorem homRestrict_eq_of_chartAlphaSheaf_val_eq_homRestr_prod
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A)
    (hφ : DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc A)
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc A)) φ =
      chartThetaOver B S hS X I hIc G F θ A)
    (ψ₁ ψ₂ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc (A ⨯ A)) k
        (chartPush B S hS X G (A ⨯ A)) ⟶ chartPush B S hS X F (A ⨯ A))
    (h₁ : (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG (A ⨯ A) k ψ₁).val =
      homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I k G).val F.val
        (Limits.prod.fst : (A ⨯ A : SmallEtale B S hS X.1) ⟶ A)
        (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val)
    (h₂ : (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG (A ⨯ A) k ψ₂).val =
      homRestr (smallEtaleStructurePresheaf B S hS X.1 X.2) (idealPowModule I k G).val F.val
        (Limits.prod.snd : (A ⨯ A : SmallEtale B S hS X.1) ⟶ A)
        (chartAlphaSheaf B S hS X I hIc G F hNo hIq hFq hG A k φ).val) :
    DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc (A ⨯ A))
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc (A ⨯ A))) ψ₁ =
      DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict
        (idealSheafDataOfChart B S hS X I hIc (A ⨯ A))
        (DCAG.AlgebraicGeometry.IdealPowerColimit.disjoint_supportCompl_support
          (idealSheafDataOfChart B S hS X I hIc (A ⨯ A))) ψ₂ := by
  refine DCAG.AlgebraicGeometry.IdealPowerColimit.homRestrict_eq_of_forall_app
    (idealSheafDataOfChart B S hS X I hIc (A ⨯ A)) ψ₁ ψ₂ fun V hV x ↦ ?_
  obtain ⟨y, rfl⟩ := exists_chartPushFactor_val_app_eq B S hS X I hIc G hIq
    hG.toIsQuasicoherentOnSite (A ⨯ A) k V hV x
  refine (chartPushEquiv B S hS X F (A ⨯ A) V).injective ?_
  refine Eq.trans
    (chartAlphaSheaf_val_app_openChartOfComparisonOver_apply B S hS X I hIc G F hNo hIq hFq
      hG (A ⨯ A) k ψ₁ V y).symm ?_
  refine Eq.trans ?_ (chartAlphaSheaf_val_app_openChartOfComparisonOver_apply B S hS X I hIc G F
    hNo hIq hFq hG (A ⨯ A) k ψ₂ V y)
  exact chartAlphaSheaf_val_app_eq_of_val_eq_homRestr_prod B S hS X I hIc G F θ hNo hIq hFq
    hG A k φ hφ ψ₁ ψ₂ h₁ h₂ V hV _

end AlgebraicGeometry.Space
