/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FibreProductAffineChart/LocalBoxSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxProductUnitSections

/-!
# Sections `s ⊠ t` over an affine chart of a fibre product

Let `Spec (A ⊗[R] B) ⟶ X ×_S Y` be the affine chart of morphisms `u : Spec A ⟶ X` and `v : Spec B ⟶
Y` over `Spec R ⟶ S`. The global sections of the pullback of `ℱ ⊠ 𝒢` are `Γ(Spec A, u^* ℱ) ⊗ Γ(Spec
B, v^* 𝒢)` over `R`, and the pullback of `s ⊠ t` corresponds to `u^* s ⊗ v^* t`.

## Main definitions

* `DCAG.FibreProductAffineChart.chartBoxSectionLocal`: the pullback of `s ⊠ t`.

## Main results

* `DCAG.FibreProductAffineChart.chartPullbackExternalTensorIso_hom_externalTensorSection`: the
  isomorphism of the pullback of `ℱ ⊠ 𝒢` with a tensor product on this section.
* `DCAG.FibreProductAffineChart.chartExternalTensorSectionsIso_hom_chartBoxSectionLocal`: the
  isomorphism of global sections on this section.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TensorProduct Opposite
open AlgebraicGeometry CommRingCat RingHomClass
open DCAG.ExternalTensorPullback
open DCAG.SheafOfModules.TensorStalkRingedSpace

namespace DCAG.FibreProductAffineChart

universe u

variable {X Y S : Scheme.{u}} (a : X ⟶ S) (b : Y ⟶ S)
  (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  (u : Spec (.of A) ⟶ X) (v : Spec (.of B) ⟶ Y) (w : Spec (.of R) ⟶ S)
  (hu : Spec.map (ofHom (algebraMap R A)) ≫ w = u ≫ a)
  (hv : Spec.map (ofHom (algebraMap R B)) ≫ w = v ≫ b)
  (F : X.Modules) (G : Y.Modules)

/-- The preimage of `pr₁⁻¹U` in the chart is that of `u⁻¹U` under `Spec (A ⊗[R] B) ⟶ Spec A`. -/
theorem preimage_affineChart_preimage_fst (U : X.Opens) :
    affineChart a b R A B u v w hu hv ⁻¹ᵁ (pullback.fst a b ⁻¹ᵁ U)
      = Spec.map (chartInclLeft R A B) ⁻¹ᵁ (u ⁻¹ᵁ U) := by
  rw [← Scheme.Hom.comp_preimage, affineChart_fst, Scheme.Hom.comp_preimage]

/-- The preimage of `pr₂⁻¹V` in the chart is that of `v⁻¹V` under `Spec (A ⊗[R] B) ⟶ Spec B`. -/
theorem preimage_affineChart_preimage_snd (V : Y.Opens) :
    affineChart a b R A B u v w hu hv ⁻¹ᵁ (pullback.snd a b ⁻¹ᵁ V)
      = Spec.map (chartInclRight R A B) ⁻¹ᵁ (v ⁻¹ᵁ V) := by
  rw [← Scheme.Hom.comp_preimage, affineChart_snd, Scheme.Hom.comp_preimage]

/-- If `u⁻¹U = Spec A` and `v⁻¹V = Spec B`, then the preimage of `pr₁⁻¹U ⊓ pr₂⁻¹V` is the whole
chart. -/
theorem preimage_affineChart_inf_eq_top (U : X.Opens) (V : Y.Opens)
    (hU : u ⁻¹ᵁ U = ⊤) (hV : v ⁻¹ᵁ V = ⊤) :
    affineChart a b R A B u v w hu hv ⁻¹ᵁ
        (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V) = ⊤ := by
  change affineChart a b R A B u v w hu hv ⁻¹ᵁ (pullback.fst a b ⁻¹ᵁ U) ⊓
    affineChart a b R A B u v w hu hv ⁻¹ᵁ (pullback.snd a b ⁻¹ᵁ V) = ⊤
  rw [preimage_affineChart_preimage_fst, preimage_affineChart_preimage_snd, hU, hV]
  exact top_inf_eq _

/-- The isomorphism of the pullback of `ℱ ⊠ 𝒢` to the chart with a tensor product takes the pullback
of `s ⊠ t` to the tensor of the pullbacks of `u^* s` and `v^* t`. -/
theorem chartPullbackExternalTensorIso_hom_externalTensorSection (U : X.Opens) (V : Y.Opens)
    (s : Γ(F, U)) (t : Γ(G, V))
    (hj₁ : affineChart a b R A B u v w hu hv ⁻¹ᵁ
        (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
      ≤ Spec.map (chartInclLeft R A B) ⁻¹ᵁ (u ⁻¹ᵁ U))
    (hj₂ : affineChart a b R A B u v w hu hv ⁻¹ᵁ
        (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
      ≤ Spec.map (chartInclRight R A B) ⁻¹ᵁ (v ⁻¹ᵁ V)) :
    Scheme.Modules.Hom.app (chartPullbackExternalTensorIso a b R A B u v w hu hv F G).hom
        (affineChart a b R A B u v w hu hv ⁻¹ᵁ
          (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V))
        (modulesPullbackUnit (affineChart a b R A B u v w hu hv)
          (externalTensorProduct a b F G)
          (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
          (externalTensorSection a b F G s t
            (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V) inf_le_left inf_le_right))
      = toTensorSheafSection (Spec (CommRingCat.of (A ⊗[R] B))).toRingedSpace
          ((Scheme.Modules.pullback (Spec.map (chartInclLeft R A B))).obj
            ((Scheme.Modules.pullback u).obj F))
          ((Scheme.Modules.pullback (Spec.map (chartInclRight R A B))).obj
            ((Scheme.Modules.pullback v).obj G))
          (op (affineChart a b R A B u v w hu hv ⁻¹ᵁ
            (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)))
          (((Scheme.Modules.pullback (Spec.map (chartInclLeft R A B))).obj
                ((Scheme.Modules.pullback u).obj F)).presheaf.map (homOfLE hj₁).op
              (modulesPullbackUnit (Spec.map (chartInclLeft R A B))
                ((Scheme.Modules.pullback u).obj F) (u ⁻¹ᵁ U)
                (modulesPullbackUnit u F U s)) ⊗ₜ
            ((Scheme.Modules.pullback (Spec.map (chartInclRight R A B))).obj
                ((Scheme.Modules.pullback v).obj G)).presheaf.map (homOfLE hj₂).op
              (modulesPullbackUnit (Spec.map (chartInclRight R A B))
                ((Scheme.Modules.pullback v).obj G) (v ⁻¹ᵁ V)
                (modulesPullbackUnit v G V t))) :=
  tensorSheafMapIso_externalTensorProductPullbackLiftIso_hom_externalTensorSection a b _
    (lift_affineChart a b R A B u v w hu hv) _ _ F G s t _ _ _ hj₁ hj₂

/-- For `s` over `U` with `u⁻¹U = Spec A` and `t` over `V` with `v⁻¹V = Spec B`, the pullback of `s
⊠ t` to a global section on the chart. -/
def chartBoxSectionLocal (U : X.Opens) (V : Y.Opens) (hU : u ⁻¹ᵁ U = ⊤) (hV : v ⁻¹ᵁ V = ⊤)
    (s : Γ(F, U)) (t : Γ(G, V)) :
    Γ((Scheme.Modules.pullback (affineChart a b R A B u v w hu hv)).obj
        (externalTensorProduct a b F G), ⊤) :=
  ((Scheme.Modules.pullback (affineChart a b R A B u v w hu hv)).obj
      (externalTensorProduct a b F G)).presheaf.map
    (homOfLE (preimage_affineChart_inf_eq_top a b R A B u v w hu hv U V hU hV).ge).op
    (modulesPullbackUnit (affineChart a b R A B u v w hu hv) (externalTensorProduct a b F G)
      (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
      (externalTensorSection a b F G s t (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
        inf_le_left inf_le_right))

/-- The definition of `chartBoxSectionLocal`. -/
theorem chartBoxSectionLocal_eq (U : X.Opens) (V : Y.Opens) (hU : u ⁻¹ᵁ U = ⊤)
    (hV : v ⁻¹ᵁ V = ⊤) (s : Γ(F, U)) (t : Γ(G, V)) :
    chartBoxSectionLocal a b R A B u v w hu hv F G U V hU hV s t =
      ((Scheme.Modules.pullback (affineChart a b R A B u v w hu hv)).obj
          (externalTensorProduct a b F G)).presheaf.map
        (homOfLE (preimage_affineChart_inf_eq_top a b R A B u v w hu hv U V hU hV).ge).op
        (modulesPullbackUnit (affineChart a b R A B u v w hu hv) (externalTensorProduct a b F G)
          (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
          (externalTensorSection a b F G s t (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
            inf_le_left inf_le_right)) := rfl

/-- The isomorphism of the pullback of `ℱ ⊠ 𝒢` to the chart with a tensor product takes
`chartBoxSectionLocal` to the tensor of the pullbacks of `u^* s` and `v^* t`. -/
theorem chartPullbackExternalTensorIso_hom_chartBoxSectionLocal (U : X.Opens) (V : Y.Opens)
    (hU : u ⁻¹ᵁ U = ⊤) (hV : v ⁻¹ᵁ V = ⊤) (s : Γ(F, U)) (t : Γ(G, V)) :
    Scheme.Modules.Hom.app
        (chartPullbackExternalTensorIso a b R A B u v w hu hv F G).hom ⊤
        (chartBoxSectionLocal a b R A B u v w hu hv F G U V hU hV s t)
      = toTensorSheafSection (Spec (CommRingCat.of (A ⊗[R] B))).toRingedSpace
          ((Scheme.Modules.pullback (Spec.map (chartInclLeft R A B))).obj
            ((Scheme.Modules.pullback u).obj F))
          ((Scheme.Modules.pullback (Spec.map (chartInclRight R A B))).obj
            ((Scheme.Modules.pullback v).obj G))
          (op ⊤)
          (modulesPullbackUnit (Spec.map (chartInclLeft R A B))
                ((Scheme.Modules.pullback u).obj F) ⊤
              (modulesPullbackUnitTop u F U hU s) ⊗ₜ
            modulesPullbackUnit (Spec.map (chartInclRight R A B))
                ((Scheme.Modules.pullback v).obj G) ⊤
              (modulesPullbackUnitTop v G V hV t)) := by
  have hj₁ : affineChart a b R A B u v w hu hv ⁻¹ᵁ
        (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
      ≤ Spec.map (chartInclLeft R A B) ⁻¹ᵁ (u ⁻¹ᵁ U) := by
    rw [← preimage_affineChart_preimage_fst a b R A B u v w hu hv]
    exact fun _ hz ↦ hz.1
  have hj₂ : affineChart a b R A B u v w hu hv ⁻¹ᵁ
        (pullback.fst a b ⁻¹ᵁ U ⊓ pullback.snd a b ⁻¹ᵁ V)
      ≤ Spec.map (chartInclRight R A B) ⁻¹ᵁ (v ⁻¹ᵁ V) := by
    rw [← preimage_affineChart_preimage_snd a b R A B u v w hu hv]
    exact fun _ hz ↦ hz.2
  have hTop := (preimage_affineChart_inf_eq_top a b R A B u v w hu hv U V hU hV).ge
  rw [chartBoxSectionLocal_eq]
  refine (homApp_presheaf_map_eq_toTensorSheafSection _ (homOfLE hTop)
    (chartPullbackExternalTensorIso_hom_externalTensorSection a b R A B u v w hu hv F G U V s t
      hj₁ hj₂)).trans (congrArg₂ (fun z w ↦ toTensorSheafSection _ _ _ _ (z ⊗ₜ w)) ?_ ?_)
  · exact (presheaf_map_map _ _ _ (homOfLE (hTop.trans hj₁)) _).trans
      (modulesPullbackUnit_map (Spec.map (chartInclLeft R A B)) _ hU.ge _).symm
  · exact (presheaf_map_map _ _ _ (homOfLE (hTop.trans hj₂)) _).trans
      (modulesPullbackUnit_map (Spec.map (chartInclRight R A B)) _ hV.ge _).symm

attribute [local instance] Algebra.TensorProduct.rightAlgebra

open scoped ChangeOfRings in
/-- The isomorphism of the global sections of the pullback of `ℱ ⊠ 𝒢` with a tensor product of
modules takes `chartBoxSectionLocal` to `u^* s ⊗ v^* t`. -/
theorem chartExternalTensorSectionsIso_hom_chartBoxSectionLocal [F.IsQuasicoherent]
    [G.IsQuasicoherent] (U : X.Opens) (V : Y.Opens) (hU : u ⁻¹ᵁ U = ⊤) (hV : v ⁻¹ᵁ V = ⊤)
    (s : Γ(F, U)) (t : Γ(G, V)) :
    (chartExternalTensorSectionsIso a b R A B u v w hu hv F G).hom
        (chartBoxSectionLocal a b R A B u v w hu hv F G U V hU hV s t)
      = ((((1 : A ⊗[R] B) ⊗ₜ[A, algebraMap A (A ⊗[R] B)] modulesPullbackUnitTop u F U hU s)
            ⊗ₜ[CommRingCat.of (A ⊗[R] B)]
            ((1 : A ⊗[R] B) ⊗ₜ[B, algebraMap B (A ⊗[R] B)] modulesPullbackUnitTop v G V hV t)) :
          ↑(MonoidalCategory.tensorObj
            ((ModuleCat.extendScalars (chartInclLeft R A B).hom).obj
              (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback u).obj F)))
            ((ModuleCat.extendScalars (chartInclRight R A B).hom).obj
              (moduleSpecΓFunctor.obj ((Scheme.Modules.pullback v).obj G))))) :=
  moduleIsoTrans_apply _ _
    ((moduleSpecΓFunctor_mapIso_hom_apply
        (chartPullbackExternalTensorIso a b R A B u v w hu hv F G)
        (chartBoxSectionLocal a b R A B u v w hu hv F G U V hU hV s t)).trans
      (chartPullbackExternalTensorIso_hom_chartBoxSectionLocal a b R A B u v w hu hv F G U V
        hU hV s t))
    (tensorPullbackSectionsIso_hom_toTensorSheafSection (chartInclLeft R A B)
      (chartInclRight R A B) ((Scheme.Modules.pullback u).obj F)
      ((Scheme.Modules.pullback v).obj G) (modulesPullbackUnitTop u F U hU s)
      (modulesPullbackUnitTop v G V hV t))

end DCAG.FibreProductAffineChart
