/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/GlobalBoxSectionChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CechKunneth.BoxSectionsAffine
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.GlobalBoxSections

/-!
# Injectivity on an affine chart

Let `c` be a chart of `X ×_S Y`, and let `ℱ` and `𝒢` be quasi-coherent. A section of `ℱ ⊠ 𝒢` over
the image of the chart comes from exactly one element of the tensor product of the sections over the
two factors.

## Main results

* `DCAG.ExternalTensorPullback.externalTensorSection_restrict_left`,
  `DCAG.ExternalTensorPullback.externalTensorSection_restrict_right`: the section `x ⊠ y` does not
  change if `x` or `y` is restricted.
* `DCAG.FibreProductAffineChart.Chart.boxSectionOfTensor_injective`: the statement on the chart.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback
open DCAG.SheafOfModules.TensorStalkRingedSpace

universe u

namespace DCAG.ExternalTensorPullback

/-- The pullback of the restriction of a section is the restriction of its pullback. -/
private theorem presheaf_map_unit_restrict {Z P : Scheme.{u}} (g : Z ⟶ P) (F : P.Modules)
    {U U' : P.Opens} (hU : U' ≤ U) (x : Γ(F, U)) (W : Z.Opens) (hW : W ≤ g ⁻¹ᵁ U)
    (hW' : W ≤ g ⁻¹ᵁ U') :
    ((Scheme.Modules.pullback g).obj F).presheaf.map (homOfLE hW').op
        (modulesPullbackUnit g F U' (F.presheaf.map (homOfLE hU).op x))
      = ((Scheme.Modules.pullback g).obj F).presheaf.map (homOfLE hW).op
        (modulesPullbackUnit g F U x) := by
  rw [modulesPullbackUnit_map]
  exact presheaf_map_map _ _ _ _ _

/-- The section `x ⊠ y` over `W` does not change if `x` is restricted to an open `U'` with `W ≤
pr₁⁻¹U'`. -/
theorem externalTensorSection_restrict_left {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (F : P.Modules) (G : Q.Modules) {U U' : P.Opens} (hU : U' ≤ U) {V : Q.Opens}
    (x : Γ(F, U)) (y : Γ(G, V)) (W : (pullback p q).Opens)
    (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U) (hW₁' : W ≤ pullback.fst p q ⁻¹ᵁ U')
    (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V) :
    externalTensorSection p q F G (F.presheaf.map (homOfLE hU).op x) y W hW₁' hW₂
      = externalTensorSection p q F G x y W hW₁ hW₂ := by
  unfold externalTensorSection
  rw [presheaf_map_unit_restrict _ F hU _ _ hW₁ hW₁']

/-- The section `x ⊠ y` over `W` does not change if `y` is restricted to an open `V'` with `W ≤
pr₂⁻¹V'`. -/
theorem externalTensorSection_restrict_right {S P Q : Scheme.{u}} (p : P ⟶ S) (q : Q ⟶ S)
    (F : P.Modules) (G : Q.Modules) {U : P.Opens} {V V' : Q.Opens} (hV : V' ≤ V)
    (x : Γ(F, U)) (y : Γ(G, V)) (W : (pullback p q).Opens)
    (hW₁ : W ≤ pullback.fst p q ⁻¹ᵁ U) (hW₂ : W ≤ pullback.snd p q ⁻¹ᵁ V)
    (hW₂' : W ≤ pullback.snd p q ⁻¹ᵁ V') :
    externalTensorSection p q F G x (G.presheaf.map (homOfLE hV).op y) W hW₁ hW₂'
      = externalTensorSection p q F G x y W hW₁ hW₂ := by
  unfold externalTensorSection
  rw [presheaf_map_unit_restrict _ G hV _ _ hW₂ hW₂']

end DCAG.ExternalTensorPullback

namespace DCAG.FibreProductAffineChart

open DCAG.ExternalTensorPullback

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback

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
  (F : X.Modules) (G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- The map `boxSectionOfTensor` is injective. -/
theorem boxSectionOfTensor_injective :
    Function.Injective (c.boxSectionOfTensor hl hr F G) := fun z₁ z₂ h ↦ by
  have key : (c.boxSectionsEquiv hl hr F G).symm z₁ = (c.boxSectionsEquiv hl hr F G).symm z₂ :=
    ((c.restrictFunctorIsoPullback_app_hom_inv hl hr (externalTensorProduct a b F G) _).symm.trans
      (congrArg
        (fun y ↦ Scheme.Modules.Hom.app
          ((Scheme.Modules.restrictFunctorIsoPullback
            ((c.specIso hl hr).inv ≫ c.ι)).app (externalTensorProduct a b F G)).hom ⊤ y)
        h)).trans
      (c.restrictFunctorIsoPullback_app_hom_inv hl hr (externalTensorProduct a b F G) _)
  exact (c.boxSectionsEquiv hl hr F G).symm.injective key

end Chart

end DCAG.FibreProductAffineChart
