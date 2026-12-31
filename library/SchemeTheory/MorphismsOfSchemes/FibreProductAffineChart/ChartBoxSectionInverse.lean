/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/ChartBoxLocalSectionOperator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSections
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionRestriction

/-!
# Sections `s ⊠ t` over the image of a chart

## Main results

* `DCAG.FibreProductAffineChart.Chart.restrictFunctorIsoPullback_inv_boxSectionLocal`: the
  isomorphism of the pullback to a chart with the restriction takes `boxSectionLocal` to `s ⊠ t`.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct TopologicalSpace
open CommRingCat
open DCAG.ExternalTensorPullback

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback

namespace DCAG.FibreProductAffineChart

open _root_.AlgebraicGeometry RingHomClass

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
  (F F' : X.Modules) (G : Y.Modules)
  [F.IsQuasicoherent] [F'.IsQuasicoherent] [G.IsQuasicoherent] (k : ℕ)
  (U' : X.Opens) (V' : Y.Opens) (hU : c.fromSpecLeft ⁻¹ᵁ U' = ⊤)
  (hV : c.fromSpecRight ⁻¹ᵁ V' = ⊤) (s : Γ(F, U')) (t : Γ(G, V'))

/-- If the isomorphism of the restriction to a chart with the pullback takes `x` to `y`, then its
inverse takes `y` to `x`. -/
private theorem restrictFunctorIsoPullback_app_inv_eq (M : (pullback a b).Modules)
    {x : Γ(Scheme.Modules.restrict M ((c.specIso hl hr).inv ≫ c.ι), ⊤)}
    {y : Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤)}
    (h : Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictFunctorIsoPullback
        ((c.specIso hl hr).inv ≫ c.ι)).app M).hom ⊤ x = y) :
    Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictFunctorIsoPullback
        ((c.specIso hl hr).inv ≫ c.ι)).app M).inv ⊤ y = x :=
  h ▸ modulesHomApp_inv_hom _ ⊤ x

omit [F.IsQuasicoherent] [G.IsQuasicoherent] in
include hU hV in
/-- The isomorphism of the pullback to a chart with the restriction takes `boxSectionLocal` to `s ⊠
t`. -/
theorem restrictFunctorIsoPullback_inv_boxSectionLocal
    (h₁ : ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ (⊤ : (Spec (.of (Γ(X, c.left) ⊗[Γ(S, c.base)]
        Γ(Y, c.right)))).Opens) ≤ pullback.fst a b ⁻¹ᵁ U')
    (h₂ : ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ (⊤ : (Spec (.of (Γ(X, c.left) ⊗[Γ(S, c.base)]
        Γ(Y, c.right)))).Opens) ≤ pullback.snd a b ⁻¹ᵁ V') :
    Scheme.Modules.Hom.app
        ((Scheme.Modules.restrictFunctorIsoPullback
          ((c.specIso hl hr).inv ≫ c.ι)).app (externalTensorProduct a b F G)).inv ⊤
        (c.boxSectionLocal hl hr F G U' V' hU hV s t) =
      externalTensorSection a b F G s t (((c.specIso hl hr).inv ≫ c.ι) ''ᵁ ⊤) h₁ h₂ :=
  c.restrictFunctorIsoPullback_app_inv_eq hl hr _
    (c.restrictFunctorIsoPullback_hom_externalTensorSection hl hr F G U' V' hU hV s t h₁ h₂)

end Chart

end DCAG.FibreProductAffineChart
