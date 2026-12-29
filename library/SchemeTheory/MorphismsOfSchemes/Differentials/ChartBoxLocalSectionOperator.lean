/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/ChartBoxLocalSectionOperator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Differentials.ChartBoxProductOperator
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionRestriction

/-!
# Chart base change of a differential operator on the sections of a pair of local sections

Let `a : X ⟶ S` and `b : Y ⟶ S`, let `F`, `F'` be quasi-coherent `𝒪_X`-modules, let `G` be a
quasi-coherent `𝒪_Y`-module, let `D : F ⟶ F'` be a differential operator of order at most `k` on
`X/S` and let `c` be an affine chart of `X ×_S Y`. The chart base change of `D` is characterised by
its values on the pure tensors of `Γ(Spec A, F) ⊗_R Γ(Spec B, G)`. This file turns that
characterisation into one on the sections of `F ⊠ G`: the operator carries the section of `F ⊠ G`
attached to a section `s` of `F` over an open `U'` containing the chart's first factor and a
section `t` of `G` over an open `V'` containing its second factor to the section attached to `D s`
and `t`.

## References

* [Stacks Project, Tag 0G37](https://stacks.math.columbia.edu/tag/0G37)
* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct TopologicalSpace
open CommRingCat
open DCAG.ExternalTensorPullback

universe u

attribute [local instance] DCAG.AlgebraicGeometry.AffineBaseChange.isQuasicoherent_pullback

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



/-- The comparison of the restriction along a chart with the inverse image along it, followed by
its inverse, is the identity on the sections over the chart. -/
theorem restrictFunctorIsoPullback_app_inv_hom (M : (pullback a b).Modules)
    (x : Γ(Scheme.Modules.restrict M ((c.specIso hl hr).inv ≫ c.ι), ⊤)) :
    Scheme.Modules.Hom.app
        ((Scheme.Modules.restrictFunctorIsoPullback
          ((c.specIso hl hr).inv ≫ c.ι)).app M).inv ⊤
        (Scheme.Modules.Hom.app
          ((Scheme.Modules.restrictFunctorIsoPullback
            ((c.specIso hl hr).inv ≫ c.ι)).app M).hom ⊤ x) = x :=
  congrArg
    (fun φ : Scheme.Modules.restrict M ((c.specIso hl hr).inv ≫ c.ι) ⟶
        Scheme.Modules.restrict M ((c.specIso hl hr).inv ≫ c.ι) ↦
      Scheme.Modules.Hom.app φ ⊤ x)
    ((Scheme.Modules.restrictFunctorIsoPullback
      ((c.specIso hl hr).inv ≫ c.ι)).app M).hom_inv_id

/-- If the comparison of the restriction along a chart with the inverse image carries `x` to `y`,
then its inverse carries `y` to `x`. -/
private theorem restrictFunctorIsoPullback_app_inv_eq (M : (pullback a b).Modules)
    {x : Γ(Scheme.Modules.restrict M ((c.specIso hl hr).inv ≫ c.ι), ⊤)}
    {y : Γ((Scheme.Modules.pullback ((c.specIso hl hr).inv ≫ c.ι)).obj M, ⊤)}
    (h : Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictFunctorIsoPullback
        ((c.specIso hl hr).inv ≫ c.ι)).app M).hom ⊤ x = y) :
    Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictFunctorIsoPullback
        ((c.specIso hl hr).inv ≫ c.ι)).app M).inv ⊤ y = x :=
  h ▸ c.restrictFunctorIsoPullback_app_inv_hom hl hr M x

omit [F.IsQuasicoherent] [G.IsQuasicoherent] in
include hU hV in
/-- **The local box section of a chart, back across the comparison.** The inverse of the comparison
of the restriction along the chart with the inverse image along it carries
`DCAG.FibreProductAffineChart.Chart.boxSectionLocal` of `s` and `t` to the chart-independent
section of `F ⊠ G` attached to `s` and `t` over the image of the chart. -/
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

end
