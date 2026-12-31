/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/ChartBoxSectionGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.ChartBoxSectionInverse

/-!
# Generation of the sections of `ℱ ⊠ 𝒢` over a chart

Let `c` be a chart of `X ×_S Y` with affine opens `U` of `X` and `V` of `Y`, and let `ℱ` and `𝒢` be
quasi-coherent. Every section of `ℱ ⊠ 𝒢` over the image of the chart comes from `Γ(Spec Γ(X, U), ℱ)
⊗ Γ(Spec Γ(Y, V), 𝒢)`, and `s ⊗ t` gives `s ⊠ t`.

## Main definitions

* `DCAG.FibreProductAffineChart.Chart.boxSectionOfTensor`: the section of an element of the tensor
  product.

## Main results

* `DCAG.FibreProductAffineChart.Chart.boxSectionOfTensor_tmul`: its value on `s ⊗ t`.
* `DCAG.FibreProductAffineChart.Chart.boxSectionOfTensor_surjective`: every section is of this form.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct TopologicalSpace
open CommRingCat
open DCAG.ExternalTensorPullback

universe u

namespace DCAG.ExternalTensorPullback

open _root_.AlgebraicGeometry

/-- The restriction of a section to an equal open and back is the section. -/
theorem presheaf_map_map_self {X : Scheme.{u}} (M : X.Modules) {U V : X.Opens} (i : V ⟶ U)
    (i' : U ⟶ V) (y : Γ(M, U)) : M.presheaf.map i'.op (M.presheaf.map i.op y) = y :=
  (presheaf_map_map M i i' (CategoryTheory.CategoryStruct.id U) y).trans
    (presheaf_map_self M _ y)

end DCAG.ExternalTensorPullback

attribute [local instance] AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback

namespace DCAG.FibreProductAffineChart

open _root_.AlgebraicGeometry RingHomClass

attribute [local instance] Algebra.TensorProduct.rightAlgebra

namespace Chart

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} (c : Chart a b)

/-! ### Sections over the factors -/

/-- The preimage of `U` in `Spec Γ(X, U)` is everything. -/
theorem preimage_fromSpecLeft_left : c.fromSpecLeft ⁻¹ᵁ c.left = ⊤ :=
  c.isAffineOpen_left.fromSpec_preimage_self

/-- The preimage of `V` in `Spec Γ(Y, V)` is everything. -/
theorem preimage_fromSpecRight_right : c.fromSpecRight ⁻¹ᵁ c.right = ⊤ :=
  c.isAffineOpen_right.fromSpec_preimage_self

/-- The image of `Spec Γ(X, U)` in `X` is `U`. -/
theorem image_fromSpecLeft_top :
    c.fromSpecLeft ''ᵁ (⊤ : (Spec Γ(X, c.left)).Opens) = c.left :=
  have : IsOpenImmersion c.fromSpecLeft := c.isAffineOpen_left.isOpenImmersion_fromSpec
  (Scheme.Hom.image_top_eq_opensRange c.fromSpecLeft).trans
    c.isAffineOpen_left.opensRange_fromSpec

/-- The image of `Spec Γ(Y, V)` in `Y` is `V`. -/
theorem image_fromSpecRight_top :
    c.fromSpecRight ''ᵁ (⊤ : (Spec Γ(Y, c.right)).Opens) = c.right :=
  have : IsOpenImmersion c.fromSpecRight := c.isAffineOpen_right.isOpenImmersion_fromSpec
  (Scheme.Hom.image_top_eq_opensRange c.fromSpecRight).trans
    c.isAffineOpen_right.opensRange_fromSpec

/-- For an open immersion `j` with image `U`, every global section of `j^* ℳ` is the pullback of a
section of `ℳ` over `U`. -/
private theorem surjective_modulesPullbackUnitTop_of_image_top {Z W : Scheme.{u}} (j : Z ⟶ W)
    [IsOpenImmersion j] (M : W.Modules) (U : W.Opens) (hU : j ⁻¹ᵁ U = ⊤)
    (himg : j ''ᵁ (⊤ : Z.Opens) = U) : Function.Surjective (modulesPullbackUnitTop j M U hU) :=
  fun x ↦
    ⟨M.presheaf.map (homOfLE himg.ge).op
        (Scheme.Modules.Hom.app ((Scheme.Modules.restrictFunctorIsoPullback j).app M).inv ⊤ x),
      (modulesPullbackUnitTop_restrictFunctorIsoPullback j M U hU _ himg.le).trans
        ((congrArg (fun z ↦ Scheme.Modules.Hom.app
            ((Scheme.Modules.restrictFunctorIsoPullback j).app M).hom ⊤ z)
            (presheaf_map_map_self M (homOfLE himg.ge) (homOfLE himg.le) _)).trans
          (modulesHomApp_inv_hom ((Scheme.Modules.restrictFunctorIsoPullback j).app M).symm ⊤ x))⟩

/-- Every global section of the pullback of `ℱ` to `Spec Γ(X, U)` comes from a section of `ℱ` over
`U`. -/
theorem surjective_modulesPullbackUnitTop_left (F : X.Modules) :
    Function.Surjective
      (modulesPullbackUnitTop c.fromSpecLeft F c.left c.preimage_fromSpecLeft_left) :=
  have : IsOpenImmersion c.fromSpecLeft := c.isAffineOpen_left.isOpenImmersion_fromSpec
  surjective_modulesPullbackUnitTop_of_image_top _ F _ _ c.image_fromSpecLeft_top

/-- Every global section of the pullback of `𝒢` to `Spec Γ(Y, V)` comes from a section of `𝒢` over
`V`. -/
theorem surjective_modulesPullbackUnitTop_right (G : Y.Modules) :
    Function.Surjective
      (modulesPullbackUnitTop c.fromSpecRight G c.right c.preimage_fromSpecRight_right) :=
  have : IsOpenImmersion c.fromSpecRight := c.isAffineOpen_right.isOpenImmersion_fromSpec
  surjective_modulesPullbackUnitTop_of_image_top _ G _ _ c.image_fromSpecRight_top

/-! ### Sections over the chart -/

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

/-- The section of `ℱ ⊠ 𝒢` over the image of the chart given by an element of `Γ(Spec Γ(X, U), ℱ) ⊗
Γ(Spec Γ(Y, V), 𝒢)`. -/
noncomputable def boxSectionOfTensor
    (z : Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) ⊗[Γ(S, c.base)]
      Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤)) :
    Γ(externalTensorProduct a b F G, ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ ⊤) :=
  Scheme.Modules.Hom.app
    ((Scheme.Modules.restrictFunctorIsoPullback
      ((c.specIso hl hr).inv ≫ c.ι)).app (externalTensorProduct a b F G)).inv ⊤
    ((c.boxSectionsEquiv hl hr F G).symm z)

/-- The map `boxSectionOfTensor` is additive. -/
theorem boxSectionOfTensor_add
    (z₁ z₂ : Γ((Scheme.Modules.pullback c.fromSpecLeft).obj F, ⊤) ⊗[Γ(S, c.base)]
      Γ((Scheme.Modules.pullback c.fromSpecRight).obj G, ⊤)) :
    c.boxSectionOfTensor hl hr F G (z₁ + z₂) =
      c.boxSectionOfTensor hl hr F G z₁ + c.boxSectionOfTensor hl hr F G z₂ :=
  (congrArg
    (fun y ↦ Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictFunctorIsoPullback
        ((c.specIso hl hr).inv ≫ c.ι)).app (externalTensorProduct a b F G)).inv ⊤ y)
    (map_add (c.boxSectionsEquiv hl hr F G).symm z₁ z₂)).trans (map_add _ _ _)

/-- The map `boxSectionOfTensor` takes `s ⊗ t` to `s ⊠ t`. -/
theorem boxSectionOfTensor_tmul
    (h₁ : ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ (⊤ : (Spec (.of (Γ(X, c.left) ⊗[Γ(S, c.base)]
        Γ(Y, c.right)))).Opens) ≤ pullback.fst a b ⁻¹ᵁ c.left)
    (h₂ : ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ (⊤ : (Spec (.of (Γ(X, c.left) ⊗[Γ(S, c.base)]
        Γ(Y, c.right)))).Opens) ≤ pullback.snd a b ⁻¹ᵁ c.right)
    (s : Γ(F, c.left)) (t : Γ(G, c.right)) :
    c.boxSectionOfTensor hl hr F G
        (modulesPullbackUnitTop c.fromSpecLeft F c.left c.preimage_fromSpecLeft_left s
          ⊗ₜ[Γ(S, c.base)]
          modulesPullbackUnitTop c.fromSpecRight G c.right c.preimage_fromSpecRight_right t) =
      externalTensorSection a b F G s t (((c.specIso hl hr).inv ≫ c.ι) ''ᵁ ⊤) h₁ h₂ :=
  (congrArg
    (fun y ↦ Scheme.Modules.Hom.app
      ((Scheme.Modules.restrictFunctorIsoPullback
        ((c.specIso hl hr).inv ≫ c.ι)).app (externalTensorProduct a b F G)).inv ⊤ y)
    ((c.boxSectionsEquiv hl hr F G).symm_apply_eq.2
      (c.boxSectionsEquiv_boxSectionLocal hl hr F G c.left c.right
        c.preimage_fromSpecLeft_left c.preimage_fromSpecRight_right s t).symm)).trans
    (c.restrictFunctorIsoPullback_inv_boxSectionLocal hl hr F G c.left c.right
      c.preimage_fromSpecLeft_left c.preimage_fromSpecRight_right s t h₁ h₂)

/-- The map `boxSectionOfTensor` is surjective. -/
theorem boxSectionOfTensor_surjective :
    Function.Surjective (c.boxSectionOfTensor hl hr F G) := fun w ↦
  ⟨c.boxSectionsEquiv hl hr F G
      (Scheme.Modules.Hom.app
        ((Scheme.Modules.restrictFunctorIsoPullback
          ((c.specIso hl hr).inv ≫ c.ι)).app (externalTensorProduct a b F G)).hom ⊤ w),
    (congrArg
      (fun y ↦ Scheme.Modules.Hom.app
        ((Scheme.Modules.restrictFunctorIsoPullback
          ((c.specIso hl hr).inv ≫ c.ι)).app (externalTensorProduct a b F G)).inv ⊤ y)
      ((c.boxSectionsEquiv hl hr F G).symm_apply_apply _)).trans
      (modulesHomApp_inv_hom ((Scheme.Modules.restrictFunctorIsoPullback
        ((c.specIso hl hr).inv ≫ c.ι)).app (externalTensorProduct a b F G)) ⊤ w)⟩

end Chart

end DCAG.FibreProductAffineChart
