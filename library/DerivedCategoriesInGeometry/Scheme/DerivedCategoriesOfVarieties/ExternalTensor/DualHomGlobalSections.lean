/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/DualHomGlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.NumericalIntersection
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.DualHomInterchange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.DualHomPullback
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.FibreProductAffineChart.BoxSectionsGlobalBijective
public import SchemeTheory.Varieties.NumericalIntersections.Positivity

/-!
# The duality bijection on global sections

A morphism out of the structure sheaf is a global section. Under this identification the bijection
`Hom(ℰ ⊠ 𝒢, ℰ' ⊠ 𝒢') ≃ Γ((ℰ' ⊗ ℰ^∨) ⊠ (𝒢' ⊗ 𝒢^∨))` carries a pure map `a ⊠ b` to the external
tensor section of the sections of `a` and of `b`.

## Main results

* `AlgebraicGeometry.app_leftUnitorInv_tensorHom_one`: the monoidal product of two morphisms out of
  the structure sheaf is, on global sections, the pure tensor of the two global sections.
* `AlgebraicGeometry.app_pullback_of_unitHom`: the global section of `h^*P` attached to the pullback
  of a morphism out of the structure sheaf is the pullback of its global section.
* `AlgebraicGeometry.app_box_of_unitHom`: the global section of `P ⊠ Q` attached to the monoidal
  product of two pulled-back sections is their external tensor section.
* `AlgebraicGeometry.app_externalTensorDualTensorHomEquiv_externalTensorProductMap`: the value of
  the duality bijection at `a ⊠ b`, on global sections.

## References

* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0G45](https://stacks.math.columbia.edu/tag/0G45)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.FiniteLocallyFree
open DCAG.SheafOfModules.OnSpace
open DCAG.SheafOfModules.TensorStalkRingedSpace
open DCAG.ExternalTensorPullback

universe u

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.ReflexiveModules AlgebraicGeometry.VectorBundleKZero

attribute [local instance] onSpaceModulesMonoidal

/-! ### Scheme-level section formulas for the sheafified tensor product -/

/-- The monoidal product of two morphisms, on a local pure tensor. -/
theorem tensorHom_app_tmul {W : Scheme.{u}} {A A' B B' : W.Modules} (φ : A ⟶ A') (ψ : B ⟶ B')
    (U : W.Opens) (x : Γ(A, U)) (y : Γ(B, U)) :
    Scheme.Modules.Hom.app (MonoidalCategory.tensorHom φ ψ) U
        (tensorObjTmul W.toRingedSpace A B (op U) x y)
      = tensorObjTmul W.toRingedSpace A' B' (op U)
        (Scheme.Modules.Hom.app φ U x) (Scheme.Modules.Hom.app ψ U y) :=
  tensorHom_tmul W.toRingedSpace φ ψ (op U) x y

/-- The isomorphism of tensor product sheaves induced by a pair of isomorphisms is their
monoidal product. -/
theorem tensorSheafMapIso_hom_eq_tensorHom {W : Scheme.{u}} {A A' B B' : W.Modules}
    (e : A ≅ A') (e' : B ≅ B') :
    (tensorSheafMapIso W.toRingedSpace e e').hom = MonoidalCategory.tensorHom e.hom e'.hom :=
  (tensorHom_eq_tensorSheafMap W.toRingedSpace e.hom e'.hom).symm

/-! ### Global sections of a morphism out of the structure sheaf -/

/-- The inverse left unitor of the unit object carries the unit section to `1 ⊗ 1`. -/
theorem app_leftUnitorInv_one (W : Scheme.{u}) :
    Scheme.Modules.Hom.app (λ_ (𝟙_ W.Modules)).inv ⊤ (1 : Γ(W, ⊤))
      = tensorObjTmul W.toRingedSpace (𝟙_ W.Modules) (𝟙_ W.Modules) (op ⊤)
          (1 : Γ(W, ⊤)) (1 : Γ(W, ⊤)) := by
  have h2 : Scheme.Modules.Hom.app (λ_ (𝟙_ W.Modules)).hom ⊤
      (tensorObjTmul W.toRingedSpace (𝟙_ W.Modules) (𝟙_ W.Modules) (op ⊤)
        (1 : Γ(W, ⊤)) (1 : Γ(W, ⊤))) = (1 : Γ(W, ⊤)) :=
    (leftUnitor_tmul W.toRingedSpace (𝟙_ W.Modules) (op ⊤) (1 : Γ(W, ⊤))
      (1 : Γ(W, ⊤))).trans (one_smul (W.presheaf.obj (op ⊤)) _)
  refine Eq.trans (congrArg (Scheme.Modules.Hom.app (λ_ (𝟙_ W.Modules)).inv ⊤) h2.symm) ?_
  exact modulesHomApp_inv_hom (λ_ (𝟙_ W.Modules)) ⊤ _

/-- The global section of a sum of two morphisms out of the structure sheaf is the sum of their
global sections. -/
theorem app_one_add {W : Scheme.{u}} {M : W.Modules} (α β : 𝟙_ W.Modules ⟶ M) :
    Scheme.Modules.Hom.app (α + β) ⊤ (1 : Γ(W, ⊤))
      = Scheme.Modules.Hom.app α ⊤ (1 : Γ(W, ⊤))
        + Scheme.Modules.Hom.app β ⊤ (1 : Γ(W, ⊤)) := rfl

/-- The global section of the negative of a morphism out of the structure sheaf is the
negative of its global section. -/
theorem app_one_neg {W : Scheme.{u}} {M : W.Modules} (α : 𝟙_ W.Modules ⟶ M) :
    Scheme.Modules.Hom.app (-α) ⊤ (1 : Γ(W, ⊤))
      = -Scheme.Modules.Hom.app α ⊤ (1 : Γ(W, ⊤)) := rfl

/-- The zero morphism out of the structure sheaf has the zero global section. -/
theorem app_one_zero {W : Scheme.{u}} {M : W.Modules} :
    Scheme.Modules.Hom.app (0 : 𝟙_ W.Modules ⟶ M) ⊤ (1 : Γ(W, ⊤)) = 0 := rfl

/-- A morphism out of the structure sheaf is determined by its global section. -/
theorem injective_app_one (W : Scheme.{u}) (M : W.Modules) :
    Function.Injective (fun φ : 𝟙_ W.Modules ⟶ M ↦
      Scheme.Modules.Hom.app φ ⊤ (1 : Γ(W, ⊤))) :=
  (Scheme.Modules.unitHomEquivTop M).symm.injective

/-- The monoidal product of two morphisms out of the structure sheaf is, on global sections,
the pure tensor of their global sections. -/
theorem app_leftUnitorInv_tensorHom_one {W : Scheme.{u}} {A B : W.Modules}
    (ca : 𝟙_ W.Modules ⟶ A) (cb : 𝟙_ W.Modules ⟶ B) :
    Scheme.Modules.Hom.app ((λ_ (𝟙_ W.Modules)).inv ≫ MonoidalCategory.tensorHom ca cb) ⊤
        (1 : Γ(W, ⊤))
      = tensorObjTmul W.toRingedSpace A B (op ⊤)
        (Scheme.Modules.Hom.app ca ⊤ (1 : Γ(W, ⊤)))
        (Scheme.Modules.Hom.app cb ⊤ (1 : Γ(W, ⊤))) := by
  exact (congrArg (Scheme.Modules.Hom.app (MonoidalCategory.tensorHom ca cb) ⊤)
    (app_leftUnitorInv_one W)).trans (tensorHom_app_tmul ca cb ⊤ (1 : Γ(W, ⊤)) (1 : Γ(W, ⊤)))

/-- `AlgebraicGeometry.app_leftUnitorInv_tensorHom_one` followed by a further morphism. -/
theorem app_leftUnitorInv_tensorHom_comp_one {W : Scheme.{u}} {A B N : W.Modules}
    (ca : 𝟙_ W.Modules ⟶ A) (cb : 𝟙_ W.Modules ⟶ B) (T : A ⊗ B ⟶ N) :
    Scheme.Modules.Hom.app ((λ_ (𝟙_ W.Modules)).inv ≫
        (MonoidalCategory.tensorHom ca cb ≫ T)) ⊤ (1 : Γ(W, ⊤))
      = Scheme.Modules.Hom.app T ⊤
        (tensorObjTmul W.toRingedSpace A B (op ⊤)
          (Scheme.Modules.Hom.app ca ⊤ (1 : Γ(W, ⊤)))
          (Scheme.Modules.Hom.app cb ⊤ (1 : Γ(W, ⊤)))) := by
  exact congrArg (Scheme.Modules.Hom.app T ⊤) (app_leftUnitorInv_tensorHom_one ca cb)

/-- The global section attached to the pullback of a morphism out of the structure sheaf is the
pullback of its global section. -/
theorem app_pullback_of_unitHom {A B : Scheme.{u}} (h : A ⟶ B) (P : B.Modules)
    (δ : 𝟙_ B.Modules ⟶ P) :
    Scheme.Modules.Hom.app (M := 𝟙_ A.Modules)
        ((Scheme.Modules.pullbackUnitIso h).inv ≫
          (Scheme.Modules.pullback h).map δ) ⊤ (1 : Γ(A, ⊤))
      = ((Scheme.Modules.pullback h).obj P).presheaf.map
          (homOfLE (show (⊤ : A.Opens) ≤ h ⁻¹ᵁ ⊤ by simp)).op
          (modulesPullbackUnit h P ⊤ (Scheme.Modules.Hom.app δ ⊤ (1 : Γ(B, ⊤)))) := by
  have key := Scheme.Modules.pullbackUnitIso_sections_naturality h P
    ((Scheme.Modules.pullback h).obj P) (𝟙 _)
    (Scheme.Modules.Hom.app δ ⊤ (1 : Γ(B, ⊤)))
  rw [Category.comp_id, show Scheme.Modules.unitHomEquivTop P
      (Scheme.Modules.Hom.app δ ⊤ (1 : Γ(B, ⊤))) = δ from
    (Scheme.Modules.unitHomEquivTop P).apply_symm_apply δ] at key
  have hunit : (Scheme.Modules.pullbackPushforwardAdjunction h).homEquiv P
      ((Scheme.Modules.pullback h).obj P) (𝟙 _)
      = (Scheme.Modules.pullbackPushforwardAdjunction h).unit.app P := by
    rw [Adjunction.homEquiv_unit,
      CategoryTheory.Functor.map_id (Scheme.Modules.pushforward h)]
    exact Category.comp_id _
  rw [hunit] at key
  have key2 : Scheme.Modules.unitHomEquivTop ((Scheme.Modules.pullback h).obj P)
      (((Scheme.Modules.pullback h).obj P).presheaf.map
        (eqToHom (show (⊤ : A.Opens) = h ⁻¹ᵁ ⊤ by simp)).op
        (Scheme.Modules.Hom.app
          ((Scheme.Modules.pullbackPushforwardAdjunction h).unit.app P) ⊤
          (Scheme.Modules.Hom.app δ ⊤ (1 : Γ(B, ⊤)))))
      = (Scheme.Modules.pullbackUnitIso h).inv ≫ (Scheme.Modules.pullback h).map δ := by
    rw [← key, Iso.inv_hom_id_assoc]
  refine Eq.trans (congrArg
    (fun φ : 𝟙_ A.Modules ⟶ (Scheme.Modules.pullback h).obj P ↦
      Scheme.Modules.Hom.app φ ⊤ (1 : Γ(A, ⊤))) key2.symm) ?_
  refine Eq.trans ((Scheme.Modules.unitHomEquivTop
    ((Scheme.Modules.pullback h).obj P)).symm_apply_apply _) ?_
  exact congrArg (fun z ↦ ((Scheme.Modules.pullback h).obj P).presheaf.map z
    (modulesPullbackUnit h P ⊤ (Scheme.Modules.Hom.app δ ⊤ (1 : Γ(B, ⊤)))))
    (Subsingleton.elim _ _)

/-- The global section of `P ⊠ Q` attached to the monoidal product of the two pulled-back
morphisms out of the structure sheaves is the external tensor section of the two global
sections. -/
theorem app_box_of_unitHom {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (P : X.Modules) (Q : Y.Modules)
    (σ : 𝟙_ X.Modules ⟶ P) (τ : 𝟙_ Y.Modules ⟶ Q) :
    Scheme.Modules.Hom.app ((λ_ (𝟙_ (Limits.pullback f g).Modules)).inv ≫
          MonoidalCategory.tensorHom
            ((Scheme.Modules.pullbackUnitIso (Limits.pullback.fst f g)).inv ≫
              (Scheme.Modules.pullback (Limits.pullback.fst f g)).map σ)
            ((Scheme.Modules.pullbackUnitIso (Limits.pullback.snd f g)).inv ≫
              (Scheme.Modules.pullback (Limits.pullback.snd f g)).map τ)) ⊤
        (1 : Γ(Limits.pullback f g, ⊤))
      = externalTensorSection f g P Q
          (Scheme.Modules.Hom.app σ ⊤ (1 : Γ(X, ⊤)))
          (Scheme.Modules.Hom.app τ ⊤ (1 : Γ(Y, ⊤))) ⊤
          (Scheme.Hom.preimage_top (Limits.pullback.fst f g)).ge
          (Scheme.Hom.preimage_top (Limits.pullback.snd f g)).ge := by
  refine Eq.trans (app_leftUnitorInv_tensorHom_one _ _) ?_
  refine Eq.trans (congrArg₂ (tensorObjTmul (Limits.pullback f g).toRingedSpace _ _ (op ⊤))
    (app_pullback_of_unitHom (Limits.pullback.fst f g) P σ)
    (app_pullback_of_unitHom (Limits.pullback.snd f g) Q τ)) ?_
  rfl

/-! ### The value of the duality bijection at a pure map, on global sections -/

section DualPure

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The value of the duality bijection at a pure map `a ⊠ b` is the monoidal product of the
pullbacks of the sections of `a` and of `b`, up to the comparison of a pullback with a tensor
product. -/
private theorem externalTensorDualTensorHomEquiv_externalTensorProductMap_pullback
    (E E₂ : X.Modules) (G G₂ : Y.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G)
    (a : E ⟶ E₂) (b : G ⟶ G₂) :
    externalTensorDualTensorHomEquiv f g E G (externalTensorProduct f g E₂ G₂) hE hG
          (externalTensorProductMap f g a b) ≫
        (externalTensorProductTensorIso f g E₂ (dualSheaf E) G₂ (dualSheaf G)).hom =
      (λ_ (𝟙_ (Limits.pullback f g).Modules)).inv ≫
        MonoidalCategory.tensorHom
          ((DCAG.PullbackAlgebra.pullbackUnitIso (Limits.pullback.fst f g).toLRSHom.toShHom).inv ≫
            (Scheme.Modules.pullback (Limits.pullback.fst f g)).map
              (dualTensorHomEquiv X E E₂ hE a) ≫
            (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
              (Limits.pullback.fst f g) E₂ (dualSheaf E)).hom)
          ((DCAG.PullbackAlgebra.pullbackUnitIso (Limits.pullback.snd f g).toLRSHom.toShHom).inv ≫
            (Scheme.Modules.pullback (Limits.pullback.snd f g)).map
              (dualTensorHomEquiv Y G G₂ hG b) ≫
            (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
              (Limits.pullback.snd f g) G₂ (dualSheaf G)).hom) ≫
        MonoidalCategory.tensorHom
          (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
            (Limits.pullback.fst f g) E₂ (dualSheaf E)).inv
          (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
            (Limits.pullback.snd f g) G₂ (dualSheaf G)).inv := by
  have h := externalTensorDualTensorHomEquiv_externalTensorProductMap_tensorIso
    f g E E₂ G G₂ hE hG a b
  rw [externalTensorProductFirstPairing_dualSection_eq_pullback f g E E₂ hE a,
    externalTensorProductSecondPairing_dualSection_eq_pullback f g G G₂ hG b] at h
  exact h.trans (congrArg (fun φ ↦ _ ≫ _ ≫ φ) (tensorSheafMapIso_hom_eq_tensorHom _ _))

/-- The value of the duality bijection at a pure map `a ⊠ b`, on global sections: the global
section of `(ℰ' ⊗ ℰ^∨) ⊠ (𝒢' ⊗ 𝒢^∨)` attached to `a ⊠ b` is the pure tensor of the pullbacks of the
sections attached to `a` and to `b`. -/
theorem app_externalTensorDualTensorHomEquiv_externalTensorProductMap
    (E E₂ : X.Modules) (G G₂ : Y.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G)
    (a : E ⟶ E₂) (b : G ⟶ G₂) :
    Scheme.Modules.Hom.app
        (externalTensorDualTensorHomEquiv f g E G (externalTensorProduct f g E₂ G₂) hE hG
            (externalTensorProductMap f g a b) ≫
          (externalTensorProductTensorIso f g E₂ (dualSheaf E) G₂ (dualSheaf G)).hom) ⊤
        (1 : Γ(Limits.pullback f g, ⊤))
      = Scheme.Modules.Hom.app ((λ_ (𝟙_ (Limits.pullback f g).Modules)).inv ≫
          MonoidalCategory.tensorHom
            ((Scheme.Modules.pullbackUnitIso (Limits.pullback.fst f g)).inv ≫
              (Scheme.Modules.pullback (Limits.pullback.fst f g)).map
                (dualTensorHomEquiv X E E₂ hE a))
            ((Scheme.Modules.pullbackUnitIso (Limits.pullback.snd f g)).inv ≫
              (Scheme.Modules.pullback (Limits.pullback.snd f g)).map
                (dualTensorHomEquiv Y G G₂ hG b))) ⊤
        (1 : Γ(Limits.pullback f g, ⊤)) := by
  refine Eq.trans (congrArg
    (fun φ : 𝟙_ (Limits.pullback f g).Modules ⟶
        externalTensorProduct f g (E₂ ⊗ dualSheaf E) (G₂ ⊗ dualSheaf G) ↦
      Scheme.Modules.Hom.app φ ⊤ (1 : Γ(Limits.pullback f g, ⊤)))
    (externalTensorDualTensorHomEquiv_externalTensorProductMap_pullback f g E E₂ G G₂ hE hG a b)) ?_
  refine Eq.trans (app_leftUnitorInv_tensorHom_comp_one _ _ _) ?_
  refine Eq.trans (tensorHom_app_tmul _ _ ⊤ _ _) ?_
  refine Eq.trans ?_ (app_leftUnitorInv_tensorHom_one _ _).symm
  exact congrArg₂ (tensorObjTmul (Limits.pullback f g).toRingedSpace _ _ (op ⊤))
    (modulesHomApp_inv_hom (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
        (Limits.pullback.fst f g) E₂ (dualSheaf E)) ⊤
      (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackUnitIso (Limits.pullback.fst f g)).inv ≫
          (Scheme.Modules.pullback (Limits.pullback.fst f g)).map
            (dualTensorHomEquiv X E E₂ hE a)) ⊤ (1 : Γ(Limits.pullback f g, ⊤))))
    (modulesHomApp_inv_hom (DCAG.AlgebraicGeometry.ModuleLimits.pullbackTensorIso
        (Limits.pullback.snd f g) G₂ (dualSheaf G)) ⊤
      (Scheme.Modules.Hom.app
        ((Scheme.Modules.pullbackUnitIso (Limits.pullback.snd f g)).inv ≫
          (Scheme.Modules.pullback (Limits.pullback.snd f g)).map
            (dualTensorHomEquiv Y G G₂ hG b)) ⊤ (1 : Γ(Limits.pullback f g, ⊤))))

end DualPure

end AlgebraicGeometry
