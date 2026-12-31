/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/ChartBoxSectionLocalTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSections
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.LocalBoxSections

/-!
# Sections `s ⊠ t` over a chart of a fibre product

Let `c` be a chart of `X ×_S Y` with affine opens `U` of `X` and `V` of `Y` over `W` of `S`. The
global sections of the pullback of `ℱ ⊠ 𝒢` to the chart are `Γ(Spec Γ(X, U), ℱ) ⊗ Γ(Spec Γ(Y, V),
𝒢)` over `Γ(S, W)`, and `s ⊠ t` corresponds to `s ⊗ t`.

## Main definitions

* `DCAG.FibreProductAffineChart.Chart.boxSectionLocal`: the pullback of `s ⊠ t` to the chart.

## Main results

* `DCAG.FibreProductAffineChart.Chart.boxSectionsEquiv_boxSectionLocal`: it corresponds to `s ⊗ t`.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct Opposite
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback

namespace DCAG.ExternalTensorPullback

/-- For `f = g`, the isomorphism `f^* ℳ ≅ g^* ℳ` takes the pullback of a section along `f`, as a
global section, to its pullback along `g`. -/
theorem modulesPullbackUnit_pullbackCongr_hom_map_top {Z W : Scheme.{u}} {f g : Z ⟶ W}
    (hf : f = g) (M : W.Modules) (U : W.Opens) (s : Γ(M, U)) (hUf : ⊤ ≤ f ⁻¹ᵁ U)
    (hUg : ⊤ ≤ g ⁻¹ᵁ U) :
    Scheme.Modules.Hom.app ((Scheme.Modules.pullbackCongr hf).hom.app M) ⊤
        (((Scheme.Modules.pullback f).obj M).presheaf.map (homOfLE hUf).op
          (modulesPullbackUnit f M U s))
      = ((Scheme.Modules.pullback g).obj M).presheaf.map (homOfLE hUg).op
          (modulesPullbackUnit g M U s) := by
  subst hf
  rfl

end DCAG.ExternalTensorPullback

namespace DCAG.FibreProductAffineChart

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Chart

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} (c : Chart a b)

attribute [local instance] leftModuleAlg leftModuleBase leftTower
attribute [local instance] rightModuleAlg rightModuleBase rightTower
attribute [local instance] DCAG.TensorProductPushout.rightModule
  DCAG.TensorProductPushout.rightModule_isScalarTower
  DCAG.TensorProductPushout.smulCommClass_right
  DCAG.TensorProductPushout.pushoutModule
  DCAG.TensorProductPushout.pushoutModule_isScalarTower
attribute [local instance] boxModuleAlg boxModuleBase boxTower

variable [Algebra Γ(S, c.base) Γ(X, c.left)] [Algebra Γ(S, c.base) Γ(Y, c.right)]
  (hl : ofHom (algebraMap Γ(S, c.base) Γ(X, c.left)) = c.leftHom)
  (hr : ofHom (algebraMap Γ(S, c.base) Γ(Y, c.right)) = c.rightHom)
  (F : X.Modules) (G : Y.Modules)

/-- If `U'` and `V'` contain the images of the two factors of a chart, then `pr₁⁻¹U' ⊓ pr₂⁻¹V'`
contains the chart. -/
theorem preimage_specIso_inv_ι_inf_eq_top (U' : X.Opens) (V' : Y.Opens)
    (hU : c.fromSpecLeft ⁻¹ᵁ U' = ⊤) (hV : c.fromSpecRight ⁻¹ᵁ V' = ⊤) :
    ((c.specIso hl hr).inv ≫ c.ι) ⁻¹ᵁ
        (pullback.fst a b ⁻¹ᵁ U' ⊓ pullback.snd a b ⁻¹ᵁ V') = ⊤ := by
  rw [c.specIso_inv_ι hl hr]
  exact preimage_affineChart_inf_eq_top a b Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)
    c.fromSpecLeft c.fromSpecRight c.fromSpecBase (c.fromSpecLeft_comp_eq hl).symm
    (c.fromSpecRight_comp_eq hr).symm U' V' hU hV

/-- The pullback of `s ⊠ t` to a global section on the chart, for sections `s` over `U'` and `t`
over `V'`, where `U'` and `V'` contain the images of the two factors. -/
def boxSectionLocal (U' : X.Opens) (V' : Y.Opens) (hU : c.fromSpecLeft ⁻¹ᵁ U' = ⊤)
    (hV : c.fromSpecRight ⁻¹ᵁ V' = ⊤) (s : Γ(F, U')) (t : Γ(G, V')) :
    Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj
        (externalTensorProduct a b F G), ⊤) :=
  ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj
      (externalTensorProduct a b F G)).presheaf.map
    (homOfLE (c.preimage_specIso_inv_ι_inf_eq_top hl hr U' V' hU hV).ge).op
    (modulesPullbackUnit ((c.specIso hl hr).inv ≫ c.ι) (externalTensorProduct a b F G)
      (pullback.fst a b ⁻¹ᵁ U' ⊓ pullback.snd a b ⁻¹ᵁ V')
      (externalTensorSection a b F G s t
        (pullback.fst a b ⁻¹ᵁ U' ⊓ pullback.snd a b ⁻¹ᵁ V') inf_le_left inf_le_right))

/-- The definition of `boxSectionLocal`. -/
theorem boxSectionLocal_eq (U' : X.Opens) (V' : Y.Opens) (hU : c.fromSpecLeft ⁻¹ᵁ U' = ⊤)
    (hV : c.fromSpecRight ⁻¹ᵁ V' = ⊤) (s : Γ(F, U')) (t : Γ(G, V')) :
    c.boxSectionLocal hl hr F G U' V' hU hV s t =
      ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj
          (externalTensorProduct a b F G)).presheaf.map
        (homOfLE (c.preimage_specIso_inv_ι_inf_eq_top hl hr U' V' hU hV).ge).op
        (modulesPullbackUnit ((c.specIso hl hr).inv ≫ c.ι) (externalTensorProduct a b F G)
          (pullback.fst a b ⁻¹ᵁ U' ⊓ pullback.snd a b ⁻¹ᵁ V')
          (externalTensorSection a b F G s t
            (pullback.fst a b ⁻¹ᵁ U' ⊓ pullback.snd a b ⁻¹ᵁ V') inf_le_left inf_le_right)) := rfl

/-- The section `boxSectionLocal` corresponds to `chartBoxSectionLocal` for the affine chart of `c`.
-/
theorem pullbackCongr_hom_boxSectionLocal (U' : X.Opens) (V' : Y.Opens)
    (hU : c.fromSpecLeft ⁻¹ᵁ U' = ⊤) (hV : c.fromSpecRight ⁻¹ᵁ V' = ⊤)
    (s : Γ(F, U')) (t : Γ(G, V')) :
    Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackCongr (c.specIso_inv_ι hl hr)).hom.app
          (externalTensorProduct a b F G)) ⊤
        (c.boxSectionLocal hl hr F G U' V' hU hV s t)
      = chartBoxSectionLocal a b Γ(S, c.base) Γ(X, c.left) Γ(Y, c.right)
          c.fromSpecLeft c.fromSpecRight c.fromSpecBase (c.fromSpecLeft_comp_eq hl).symm
          (c.fromSpecRight_comp_eq hr).symm F G U' V' hU hV s t := by
  rw [c.boxSectionLocal_eq hl hr F G U' V' hU hV s t, chartBoxSectionLocal_eq]
  exact modulesPullbackUnit_pullbackCongr_hom_map_top (c.specIso_inv_ι hl hr)
    (externalTensorProduct a b F G)
    (pullback.fst a b ⁻¹ᵁ U' ⊓ pullback.snd a b ⁻¹ᵁ V')
    (externalTensorSection a b F G s t
      (pullback.fst a b ⁻¹ᵁ U' ⊓ pullback.snd a b ⁻¹ᵁ V') inf_le_left inf_le_right)
    (c.preimage_specIso_inv_ι_inf_eq_top hl hr U' V' hU hV).ge
    (by
      rw [← c.specIso_inv_ι hl hr]
      exact (c.preimage_specIso_inv_ι_inf_eq_top hl hr U' V' hU hV).ge)

variable [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The isomorphism `boxSectionsEquiv` takes `boxSectionLocal` to `s ⊗ t`. -/
theorem boxSectionsEquiv_boxSectionLocal (U' : X.Opens) (V' : Y.Opens)
    (hU : c.fromSpecLeft ⁻¹ᵁ U' = ⊤) (hV : c.fromSpecRight ⁻¹ᵁ V' = ⊤)
    (s : Γ(F, U')) (t : Γ(G, V')) :
    c.boxSectionsEquiv hl hr F G (c.boxSectionLocal hl hr F G U' V' hU hV s t)
      = ((modulesPullbackUnitTop c.fromSpecLeft F U' hU s) ⊗ₜ[Γ(S, c.base)]
          (modulesPullbackUnitTop c.fromSpecRight G V' hV t) :
        Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) ⊗[Γ(S, c.base)]
          Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤)) := by
  have a1 := moduleSpecΓFunctor_mapIso_app_hom_apply
    (Scheme.Modules.pullbackCongr (c.specIso_inv_ι hl hr))
    (externalTensorProduct a b F G) (c.boxSectionLocal hl hr F G U' V' hU hV s t)
  have a2 := c.pullbackCongr_hom_boxSectionLocal hl hr F G U' V' hU hV s t
  have k2 := moduleIsoTrans_apply _ _ (a1.trans a2)
    (chartExternalTensorSectionsIso_hom_chartBoxSectionLocal a b Γ(S, c.base) Γ(X, c.left)
      Γ(Y, c.right) c.fromSpecLeft c.fromSpecRight c.fromSpecBase
      (c.fromSpecLeft_comp_eq hl).symm (c.fromSpecRight_comp_eq hr).symm F G U' V' hU hV s t)
  have hcross := (congrArg (fun e ↦ e.hom (c.boxSectionLocal hl hr F G U' V' hU hV s t))
    (c.boxSectionsIso_eq hl hr F G)).trans k2
  have k3 := moduleIsoTrans_apply (c.boxSectionsIso hl hr F G)
    (MonoidalCategory.tensorIso
      (DCAG.TensorProductPushout.extendScalarsObjIso
        (S := Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
        (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback c.fromSpecLeft).obj F)))
      (DCAG.TensorProductPushout.extendScalarsObjIso
        (S := Γ(X, c.left) ⊗[Γ(S, c.base)] Γ(Y, c.right))
        (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback c.fromSpecRight).obj G)))) hcross
    (moduleTensorIso_hom_tmul _ _
      (DCAG.TensorProductPushout.extendScalarsObjIso_hom_tmul _ _ _)
      (DCAG.TensorProductPushout.extendScalarsObjIso_hom_tmul _ _ _))
  exact (c.boxSectionsEquiv_apply hl hr F G _).trans
    ((congrArg (fun z ↦ DCAG.TensorProductPushout.cancelBaseChangePushout Γ(S, c.base)
        Γ(X, c.left) Γ(Y, c.right) Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤)
        Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤) z) k3).trans
      (DCAG.TensorProductPushout.cancelBaseChangePushout_one_tmul _ _ _ _ _))

end Chart

end DCAG.FibreProductAffineChart
