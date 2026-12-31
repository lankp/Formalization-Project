/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/BoxSectionsAffinePair.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseRingAddEquiv
public import SchemeTheory.CohomologyOfSchemes.CechKunneth.BoxSectionsAffine
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxSectionsOpens
public import SchemeTheory.PropertiesOfSchemes.ReconstructionGluedModule

/-!
# Sections of `𝒫 ⊠ 𝒬` over a product of affine opens

Let `X` and `Y` be schemes over a field `k`, and let `𝒫` and `𝒬` be quasi-coherent.

## Main results

* `AlgebraicGeometry.bijective_boxSectionMapOpens_of_isAffineOpen`: for affine opens `U` and `V` the
  map `Γ(U, 𝒫) ⊗ Γ(V, 𝒬) ⟶ Γ(pr₁⁻¹U ⊓ pr₂⁻¹V, 𝒫 ⊠ 𝒬)` is bijective.

## References

* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TensorProduct
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback

universe u

namespace DCAG.ExternalTensorPullback

/-- The pullback of global sections is additive. -/
theorem modulesPullbackUnitTop_add {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules) (U : Y.Opens)
    (hU : g ⁻¹ᵁ U = ⊤) (s t : Γ(F, U)) :
    modulesPullbackUnitTop g F U hU (s + t)
      = modulesPullbackUnitTop g F U hU s + modulesPullbackUnitTop g F U hU t :=
  (congrArg _ (map_add _ s t)).trans (map_add _ _ _)

/-- For an affine open `U`, the pullback of sections over `U` to `Spec Γ(X, U)` is linear over `Γ(X,
U)`. -/
theorem modulesPullbackUnitTop_fromSpec_smul {X : Scheme.{u}} {U : X.Opens}
    (hU : AlgebraicGeometry.IsAffineOpen U) (P : X.Modules) (g : Γ(X, U)) (s : Γ(P, U)) :
    modulesPullbackUnitTop hU.fromSpec P U hU.fromSpec_preimage_self (g • s)
      = (Scheme.ΓSpecIso Γ(X, U)).inv.hom g •
          modulesPullbackUnitTop hU.fromSpec P U hU.fromSpec_preimage_self s := by
  unfold modulesPullbackUnitTop
  rw [modulesPullbackUnit_smul, Scheme.Modules.map_smul]
  refine congrArg (fun r ↦ r • _) ?_
  rw [AlgebraicGeometry.IsAffineOpen.fromSpec_app_self, ConcreteCategory.comp_apply]
  exact AlgebraicGeometry.ringPresheaf_map_map_self _ _ _

/-- If the pullback of global sections is bijective, it is an additive isomorphism. -/
private def modulesPullbackUnitTopAddEquiv {X Y : Scheme.{u}} (g : X ⟶ Y) (F : Y.Modules)
    (U : Y.Opens) (hU : g ⁻¹ᵁ U = ⊤) (h : Function.Bijective (modulesPullbackUnitTop g F U hU)) :
    Γ(F, U) ≃+ Γ((Scheme.Modules.pullback g).obj F, ⊤) :=
  AddEquiv.ofBijective (AddMonoidHom.mk' _ (modulesPullbackUnitTop_add g F U hU)) h

end DCAG.ExternalTensorPullback

attribute [local instance] Algebra.TensorProduct.rightAlgebra
attribute [local instance] AlgebraicGeometry.Scheme.Modules.isQuasicoherent_pullback

namespace DCAG.FibreProductAffineChart.Chart

attribute [local instance] leftModuleAlg leftModuleBase leftTower
attribute [local instance] rightModuleAlg rightModuleBase rightTower
attribute [local instance] DCAG.TensorProductPushout.rightModule
  DCAG.TensorProductPushout.rightModule_isScalarTower
  DCAG.TensorProductPushout.smulCommClass_right
  DCAG.TensorProductPushout.pushoutModule
  DCAG.TensorProductPushout.pushoutModule_isScalarTower
attribute [local instance] boxModuleAlg boxModuleBase boxTower

variable {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} (c : Chart a b)
  [Algebra Γ(S, c.base) Γ(X, c.left)] [Algebra Γ(S, c.base) Γ(Y, c.right)]
  (hl : ofHom (algebraMap Γ(S, c.base) Γ(X, c.left)) = c.leftHom)
  (hr : ofHom (algebraMap Γ(S, c.base) Γ(Y, c.right)) = c.rightHom)
  (F : X.Modules) (G : Y.Modules) [F.IsQuasicoherent] [G.IsQuasicoherent]

/-- For an open `W` equal to the image of a chart, `boxSectionOfTensor` followed by the restriction
to `W` is bijective. -/
theorem bijective_boxSectionOfTensor_restrict {W : (pullback a b).Opens}
    (hWi : W ≤ ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ ⊤)
    (hiW : ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ ⊤ ≤ W) :
    Function.Bijective (fun y ↦ (externalTensorProduct a b F G).presheaf.map (homOfLE hWi).op
      (c.boxSectionOfTensor hl hr F G y)) :=
  have hrestr : Function.Bijective
      (fun y : Γ(externalTensorProduct a b F G, ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ ⊤) ↦
        (externalTensorProduct a b F G).presheaf.map (homOfLE hWi).op y) :=
    ⟨Function.LeftInverse.injective (g := (externalTensorProduct a b F G).presheaf.map
        (homOfLE hiW).op) (presheaf_map_map_self _ (homOfLE hWi) (homOfLE hiW)),
      Function.RightInverse.surjective (g := (externalTensorProduct a b F G).presheaf.map
        (homOfLE hiW).op) (presheaf_map_map_self _ (homOfLE hiW) (homOfLE hWi))⟩
  hrestr.comp ⟨c.boxSectionOfTensor_injective hl hr F G,
    c.boxSectionOfTensor_surjective hl hr F G⟩

/-- For an open `W` in the image of a chart, `boxSectionOfTensor` followed by the restriction to `W`
takes `s ⊗ t` to `s ⊠ t`. -/
theorem presheaf_map_boxSectionOfTensor_tmul {W : (pullback a b).Opens}
    (hWi : W ≤ ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ ⊤)
    (h₁ : ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ (⊤ : (Spec (.of (Γ(X, c.left) ⊗[Γ(S, c.base)]
        Γ(Y, c.right)))).Opens) ≤ pullback.fst a b ⁻¹ᵁ c.left)
    (h₂ : ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ (⊤ : (Spec (.of (Γ(X, c.left) ⊗[Γ(S, c.base)]
        Γ(Y, c.right)))).Opens) ≤ pullback.snd a b ⁻¹ᵁ c.right)
    (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ c.left) (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ c.right)
    (s : Γ(F, c.left)) (t : Γ(G, c.right)) :
    (externalTensorProduct a b F G).presheaf.map (homOfLE hWi).op
        (c.boxSectionOfTensor hl hr F G
          (modulesPullbackUnitTop c.fromSpecLeft F c.left c.preimage_fromSpecLeft_left s
            ⊗ₜ[Γ(S, c.base)]
            modulesPullbackUnitTop c.fromSpecRight G c.right c.preimage_fromSpecRight_right t))
      = externalTensorSection a b F G s t W hW₁ hW₂ :=
  (congrArg (fun y ↦ (externalTensorProduct a b F G).presheaf.map (homOfLE hWi).op y)
      (c.boxSectionOfTensor_tmul hl hr F G h₁ h₂ s t)).trans
    (externalTensorSection_presheaf_map a b F G s t h₁ h₂ hW₁ hW₂ (homOfLE hWi))

end DCAG.FibreProductAffineChart.Chart

namespace AlgebraicGeometry

open DCAG.FibreProductAffineChart

attribute [local instance] Chart.leftModuleAlg Chart.leftModuleBase Chart.leftTower
attribute [local instance] Chart.rightModuleAlg Chart.rightModuleBase Chart.rightTower
attribute [local instance] DCAG.TensorProductPushout.rightModule
  DCAG.TensorProductPushout.rightModule_isScalarTower
  DCAG.TensorProductPushout.smulCommClass_right
  DCAG.TensorProductPushout.pushoutModule
  DCAG.TensorProductPushout.pushoutModule_isScalarTower
attribute [local instance] Chart.boxModuleAlg Chart.boxModuleBase Chart.boxTower

/-- The image of a chart with `U ⊆ X` and `V ⊆ Y` is `pr₁⁻¹U ⊓ pr₂⁻¹V`. -/
private theorem image_specIso_inv_ι {X Y S : Scheme.{u}} {a : X ⟶ S} {b : Y ⟶ S} (c : Chart a b)
    [Algebra Γ(S, c.base) Γ(X, c.left)] [Algebra Γ(S, c.base) Γ(Y, c.right)] (hl) (hr) :
    ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ ⊤ =
      pullback.fst a b ⁻¹ᵁ c.left ⊓ pullback.snd a b ⁻¹ᵁ c.right := by
  rw [Scheme.Hom.image_top_eq_opensRange, Scheme.Hom.opensRange_comp_of_isIso,
    Chart.opensRange_ι]

/-- Two additive maps on a tensor product that agree on the pure tensors are equal. -/
private theorem addMonoidHom_ext_tmul {R M N P : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] [AddCommMonoid P] {f g : M ⊗[R] N →+ P}
    (h : ∀ m n, f (m ⊗ₜ n) = g (m ⊗ₜ n)) : f = g :=
  AddMonoidHom.ext fun z ↦ z.inductionOn h
    fun x y hx hy ↦ (map_add f x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add g x y).symm)

/-- For affine opens `U` of `X` and `V` of `Y`, the map `Γ(U, 𝒫) ⊗ Γ(V, 𝒬) ⟶ Γ(pr₁⁻¹U ⊓ pr₂⁻¹V, 𝒫 ⊠
𝒬)` is bijective. -/
theorem bijective_boxSectionMapOpens_of_isAffineOpen (k : Type u) [Field k] {X Y : Scheme.{u}}
    (a : X ⟶ Spec (.of k)) (b : Y ⟶ Spec (.of k)) (P : X.Modules) (Q : Y.Modules)
    [P.IsQuasicoherent] [Q.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {V : Y.Opens}
    (hV : IsAffineOpen V) {W : (pullback a b).Opens}
    (hW : W = pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
    (hW₁ : W ≤ pullback.fst a b ⁻¹ᵁ U) (hW₂ : W ≤ pullback.snd a b ⁻¹ᵁ V) :
    Function.Bijective (boxSectionMapOpens k a b P Q U V W hW₁ hW₂) := by
  let c : Chart a b := Chart.ofAffineOpens hU hV
  let instL : Algebra ↑Γ(Spec (.of k), c.base) ↑Γ(X, c.left) := (c.leftHom).hom.toAlgebra
  let instR : Algebra ↑Γ(Spec (.of k), c.base) ↑Γ(Y, c.right) := (c.rightHom).hom.toAlgebra
  obtain ⟨hl, hr⟩ : ofHom (algebraMap Γ(Spec (.of k), c.base) Γ(X, c.left)) = c.leftHom ∧
    ofHom (algebraMap Γ(Spec (.of k), c.base) Γ(Y, c.right)) = c.rightHom := ⟨rfl, rfl⟩
  let rho : k ≃+* ↑Γ(Spec (.of k), c.base) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
  let eN : ↑(sectionsOverField k a P U) ≃+ Γ((Scheme.Modules.pullback c.fromSpecLeft).obj P, ⊤) :=
    modulesPullbackUnitTopAddEquiv _ P c.left c.preimage_fromSpecLeft_left
      (c.bijective_modulesPullbackUnitTop_left P)
  let eM : ↑(sectionsOverField k b Q V) ≃+
      Γ((Scheme.Modules.pullback c.fromSpecRight).obj Q, ⊤) :=
    modulesPullbackUnitTopAddEquiv _ Q c.right c.preimage_fromSpecRight_right
      (c.bijective_modulesPullbackUnitTop_right Q)
  let e := TensorProduct.addEquivOfRingEquiv rho eN eM
    (fun r ↦ modulesPullbackUnitTop_fromSpec_smul hU P (sectionsScalars k a U r))
    (fun r ↦ modulesPullbackUnitTop_fromSpec_smul hV Q (sectionsScalars k b V r))
  have himg : ((c.specIso hl hr).inv ≫ c.ι) ''ᵁ (⊤ :
      (Spec (.of (Γ(X, c.left) ⊗[Γ(Spec (.of k), c.base)] Γ(Y, c.right)))).Opens) = W :=
    (image_specIso_inv_ι c hl hr).trans hW.symm
  let gh : (↑(sectionsOverField k a P U) ⊗[k] ↑(sectionsOverField k b Q V)) →+
      Γ(externalTensorProduct a b P Q, W) :=
    AddMonoidHom.mk' (fun z ↦ (externalTensorProduct a b P Q).presheaf.map (homOfLE himg.ge).op
      (c.boxSectionOfTensor hl hr P Q (e z))) fun z z' ↦ by
        rw [map_add e, c.boxSectionOfTensor_add hl hr P Q, map_add]
  have hval : (boxSectionMapOpens k a b P Q U V W hW₁ hW₂).toAddMonoidHom = gh :=
    addMonoidHom_ext_tmul fun s t ↦ (c.presheaf_map_boxSectionOfTensor_tmul hl hr P Q himg.ge
      (himg.le.trans hW₁) (himg.le.trans hW₂) hW₁ hW₂ s t).symm
  rw [← LinearMap.toAddMonoidHom_coe, hval]
  exact (c.bijective_boxSectionOfTensor_restrict hl hr P Q himg.ge himg.le).comp e.bijective

end AlgebraicGeometry
