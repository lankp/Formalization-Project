/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/DualHomPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.DualHomPure
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorCanonical
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafBraidingSections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackAlgebraIso
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import SchemeTheory.CohomologyOfSchemes.FundamentalGroup.DualSectionsInfinitesimal
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.SheafMapIsIso
public import SchemeTheory.Divisors.Existence
public import SchemeTheory.Divisors.TwistDegreeOne

/-!
# The duality sections of a pullback are pullbacks

Let `q : W ⟶ X` be a morphism of schemes and `ℰ` a finite locally free `𝒪_X`-module. The
coevaluation of `q^*(ℰ^∨)` as a left dual of `q^*ℰ` is the pullback of the coevaluation of `ℰ`.
Hence for `a : ℰ ⟶ ℰ₂` the duality section of `q^*a` is the pullback of the duality section of `a`.
The cases `q = pr₁` and `q = pr₂` give the two factors of the duality section of `a ⊠ b`.

## Main results

* `CategoryTheory.coevaluation_eq_of_trace_eq_id`: a section of `A ⊗ A'` whose trace against the
  evaluation of an exact pairing is the identity of `A` is the coevaluation.
* `DCAG.SheafOfModules.OnSpace.trace_apply_of_sum`: that trace on a local section.
* `AlgebraicGeometry.hom_ext_of_pullbackUnit_locally`: two morphisms out of `q^*ℰ` which agree on
  the canonical images of the local sections of `ℰ` are equal.
* `AlgebraicGeometry.pullbackDualSheafIso_coevaluation_eq_pullback`: the coevaluations.
* `AlgebraicGeometry.pullbackDualSheafIso_dualSection_eq_pullback`: the duality sections.

## References

* [Stacks Project, Tag 0GMX](https://stacks.math.columbia.edu/tag/0GMX)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
* [Stacks Project, Tag 0G0A](https://stacks.math.columbia.edu/tag/0G0A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite
open DCAG.FiniteLocallyFree DCAG.SheafOfModules.TensorStalkRingedSpace
open scoped AlgebraicGeometry

universe v u

namespace CategoryTheory

/-- A section `s : 𝟙_ C ⟶ A ⊗ A'` whose trace
`A ≅ 𝟙_ ⊗ A ⟶ (A ⊗ A') ⊗ A ≅ A ⊗ (A' ⊗ A) ⟶ A ⊗ 𝟙_ ≅ A` against the evaluation of an exact pairing
`p` is the identity is the coevaluation of `p`. -/
theorem coevaluation_eq_of_trace_eq_id {C : Type u} [Category.{v} C] [MonoidalCategory C]
    {A A' : C} (p : ExactPairing A A') (s : 𝟙_ C ⟶ A ⊗ A')
    (h : (λ_ A).inv ≫ s ▷ A ≫ (α_ A A' A).hom ≫
        A ◁ @ExactPairing.evaluation _ _ _ A A' p ≫ (ρ_ A).hom = 𝟙 A) :
    s = @ExactPairing.coevaluation _ _ _ A A' p := by
  refine (@tensorRightHomEquiv C _ _ (𝟙_ C) A A' A p).symm.injective ?_
  have h2 := @tensorRightHomEquiv_symm_coevaluation_comp_whiskerRight C _ _ A A' A p (𝟙 A)
  rw [MonoidalCategory.id_whiskerRight, Category.comp_id, Category.comp_id] at h2
  refine Eq.trans ?_ h2.symm
  exact ((λ_ A).inv_comp_eq).mp h |>.trans (Category.comp_id _)

/-- Reassociation of the composite that the comparison of a pullback of a duality section comes
out as: a first factor which splits as `m₁ ≫ m₂` and a square `m₂ ≫ c₂ = c₁ ≫ w`.  Stated in an
abstract category because that is where `CategoryTheory.Category.assoc` can be rewritten
with. -/
private theorem assoc_comp_eq_of_factor {C : Type u} [Category.{v} C] {A B D F G H : C}
    (k : A ⟶ B) (m₁ : B ⟶ D) (m₂ : D ⟶ F) (mD : B ⟶ F) (c₂ : F ⟶ G) (c₁ : D ⟶ H) (w : H ⟶ G)
    (hmD : mD = m₁ ≫ m₂) (hnat : m₂ ≫ c₂ = c₁ ≫ w) :
    (k ≫ m₁ ≫ c₁) ≫ w = k ≫ mD ≫ c₂ := by
  subst hmD
  simp only [Category.assoc, hnat]

end CategoryTheory

namespace DCAG.SheafOfModules.OnSpace

open DCAG.SheafOfModules.TensorStalkRingedSpace

attribute [local instance] monoidal

/-- The trace of a section against a pairing, on a local section.  Let `s : 𝒪_Z ⟶ A ⊗ A'`
be a section whose value at `1` over `V` is the finite sum `∑ j, e j ⊗ l j`, and let
`eps : A' ⊗ A ⟶ 𝒪_Z` be a pairing whose value on `l j ⊗ m` is the function `c j`.  Then the
composite `A ≅ 𝒪_Z ⊗ A ⟶ (A ⊗ A') ⊗ A ≅ A ⊗ (A' ⊗ A) ⟶ A ⊗ 𝒪_Z ≅ A` carries `m` to
`∑ j, c j • e j`. -/
theorem trace_apply_of_sum (Z : AlgebraicGeometry.RingedSpace.{u, u})
    (A A' : SheafOfModules.{u} (structureSheafRing Z))
    (s : 𝟙_ (SheafOfModules.{u} (structureSheafRing Z)) ⟶ A ⊗ A')
    (eps : A' ⊗ A ⟶ 𝟙_ (SheafOfModules.{u} (structureSheafRing Z))) (chi : A ⟶ A)
    (hchi : chi = (λ_ A).inv ≫ s ▷ A ≫ (α_ A A' A).hom ≫ A ◁ eps ≫ (ρ_ A).hom)
    (V : (TopologicalSpace.Opens Z.carrier)ᵒᵖ) (m : A.val.obj V)
    {I : Type*} [Fintype I] (e : I → A.val.obj V) (l : I → A'.val.obj V)
    (c : I → Z.presheaf.obj V)
    (hs : ((s.val.app V).hom) (unitSection Z V 1) =
      ∑ j, tensorObjTmul Z A A' V (e j) (l j))
    (heps : ∀ j, ((eps.val.app V).hom) (tensorObjTmul Z A' A V (l j) m) =
      unitSection Z V (c j)) :
    ((chi.val.app V).hom) m = ∑ j, c j • e j := by
  classical
  subst hchi
  rw [sheaf_comp_app_apply, leftUnitor_inv_apply, sheaf_comp_app_apply, whiskerRight_tmul, hs,
    tensorObjTmul_sum_left, sheaf_comp_app_apply, map_sum]
  have h1 : ∀ j : I, (((α_ A A' A).hom).val.app V).hom
      (tensorObjTmul Z (A ⊗ A') A V (tensorObjTmul Z A A' V (e j) (l j)) m) =
      tensorObjTmul Z A (A' ⊗ A) V (e j) (tensorObjTmul Z A' A V (l j) m) :=
    fun j ↦ associator_tmul Z A A' A V (e j) (l j) m
  rw [Finset.sum_congr rfl fun j _ ↦ h1 j, sheaf_comp_app_apply, map_sum]
  have h2 : ∀ j : I, ((A ◁ eps).val.app V).hom
      (tensorObjTmul Z A (A' ⊗ A) V (e j) (tensorObjTmul Z A' A V (l j) m)) =
      tensorObjTmul Z A (𝟙_ (SheafOfModules.{u} (structureSheafRing Z))) V (e j)
        (unitSection Z V (c j)) :=
    fun j ↦ (whiskerLeft_tmul Z A eps V (e j) _).trans (by rw [heps j])
  rw [Finset.sum_congr rfl fun j _ ↦ h2 j, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ rightUnitor_tmul Z A V (e j) (c j)

end DCAG.SheafOfModules.OnSpace

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.ReflexiveModules AlgebraicGeometry.VectorBundleKZero
open DCAG.SheafOfModules.OnSpace (tensorObjTmul unitSection sheaf_comp_app_apply
  coevaluation_locally_sum coevaluation_sum_identity dualEval map_id_apply hom_ext_of_locally
  trace_apply_of_sum evaluation_tmul whiskerRight_tmul)

attribute [local instance] onSpaceModulesMonoidal

variable {W X : Scheme.{u}} (q : W ⟶ X)

/-! ### Extensionality for morphisms out of a pullback -/

/-- The identity morphism of a sheaf of modules on a scheme does nothing to a local section. -/
private theorem id_val_app_apply (Z : Scheme.{u}) (N : Z.Modules) (V : Z.Opens)
    (y : N.val.obj (op V)) : (((𝟙 N : N ⟶ N)).val.app (op V)).hom y = y := rfl

/-- Two morphisms out of `q^*ℰ` which agree on the canonical images of local sections of `ℰ` over
the members of a covering of `X` are equal. -/
theorem hom_ext_of_pullbackUnit_locally (A : X.Modules) (N : W.Modules)
    (φ ψ : (Scheme.Modules.pullback q).obj A ⟶ N)
    (h : ∀ x : X.toRingedSpace.carrier, ∃ V₀ : X.Opens, x ∈ V₀ ∧
      ∀ (V : X.Opens) (_ : V ⟶ V₀) (m : A.val.obj (op V)),
        (φ.val.app (op (q ⁻¹ᵁ V))).hom
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app A).val.app (op V) m) =
          (ψ.val.app (op (q ⁻¹ᵁ V))).hom
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app A).val.app (op V) m)) :
    φ = ψ := by
  refine ((Scheme.Modules.pullbackPushforwardAdjunction q).homEquiv A N).injective ?_
  refine hom_ext_of_locally X.toRingedSpace _ _ fun x ↦ ?_
  obtain ⟨V₀, hx, hV⟩ := h x
  refine ⟨V₀, hx, fun V k ↦ ?_⟩
  ext m
  exact (DCAG.RingedSpace.homEquiv_val_app q.toLRSHom.toShHom A N φ (op V) m).trans
    ((hV V k m).trans
      (DCAG.RingedSpace.homEquiv_val_app q.toLRSHom.toShHom A N ψ (op V) m).symm)

/-! ### The two sectionwise computations -/

/-- The identification `𝒪_W ≅ q^*𝒪_X` carries `1` to the canonical image of `1`. -/
private theorem pullbackUnitIso_inv_apply_one (U : X.Opens) :
    (((DCAG.PullbackAlgebra.pullbackUnitIso q.toLRSHom.toShHom).inv).val.app
      (op (q ⁻¹ᵁ U))).hom (unitSection W.toRingedSpace (op (q ⁻¹ᵁ U)) 1) =
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).val.app (op U) (1 : X.presheaf.obj (op U)) := by
  have hone : (((DCAG.PullbackAlgebra.pullbackUnitIso q.toLRSHom.toShHom).hom).val.app
      (op (q ⁻¹ᵁ U))).hom (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).val.app (op U) (1 : X.presheaf.obj (op U))) =
      unitSection W.toRingedSpace (op (q ⁻¹ᵁ U)) 1 :=
    (DCAG.Chow.pullbackObjUnitToUnit_unit_app q U (unitSection X.toRingedSpace (op U) 1)).trans
      (map_one (q.app U).hom)
  exact (congrArg (fun z ↦ (((DCAG.PullbackAlgebra.pullbackUnitIso
        q.toLRSHom.toShHom).inv).val.app (op (q ⁻¹ᵁ U))).hom z) hone).symm.trans
      (DCAG.Chow.iso_inv_val_app_hom_val_app
        (DCAG.PullbackAlgebra.pullbackUnitIso q.toLRSHom.toShHom) (q ⁻¹ᵁ U) _)

/-- The comparison `q^*(ℰ ⊗ ℰ^∨) ≅ q^*ℰ ⊗ q^*(ℰ^∨)` carries the canonical image of a finite sum of
pure tensors to the sum of the pure tensors of the canonical images. -/
private theorem pullbackTensorIso_apply_sum (E : X.Modules) (U : X.Opens) {n : ℕ}
    (e : Fin n → E.val.obj (op U)) (l : Fin n → (dualSheaf E).val.obj (op U)) :
    (((DCAG.Chow.pullbackTensorIso q E (dualSheaf E)).hom).val.app
        (op (q ⁻¹ᵁ U))).hom
      (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj E).obj
              (dualSheaf E)))).val.app (op U)
        (∑ j, tensorObjTmul X.toRingedSpace E (dualSheaf E) (op U) (e j) (l j))) =
      ∑ j, tensorObjTmul W.toRingedSpace ((Scheme.Modules.pullback q).obj E)
        ((Scheme.Modules.pullback q).obj (dualSheaf E)) (op (q ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app (op U) (e j))
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
          (dualSheaf E)).val.app (op U) (l j)) := by
  refine Eq.trans (congrArg (fun z ↦ (((DCAG.Chow.pullbackTensorIso q E
      (dualSheaf E)).hom).val.app (op (q ⁻¹ᵁ U))).hom z) (map_sum _ _ _)) ?_
  refine Eq.trans (map_sum _ _ _) ?_
  exact Finset.sum_congr rfl fun j _ ↦
    DCAG.Chow.comparison_tensorSheafPure q E (dualSheaf E) U (e j) (l j)

/-- The pullback of the coevaluation of `ℰ`, at the function `1`.  On an open `U` of `X`
over which the coevaluation of `ℰ` expands as `∑ j, e j ⊗ l j`, the section
`𝒪_W ≅ q^*𝒪_X ⟶ q^*(ℰ ⊗ ℰ^∨) ≅ q^*ℰ ⊗ q^*(ℰ^∨)` carries `1` to the sum of the pure tensors of
the canonical images of `e j` and of `l j`. -/
theorem pullbackCoevaluation_apply_one (E : X.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (U : X.Opens) {n : ℕ} (e : Fin n → E.val.obj (op U))
    (l : Fin n → (dualSheaf E).val.obj (op U))
    (hexp : ((@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal X) E (dualSheaf E)
          (dualSheafExactPairing X E hE)).val.app (op U)).hom (1 : X.presheaf.obj (op U)) =
      ∑ j, tensorObjTmul X.toRingedSpace E (dualSheaf E) (op U) (e j) (l j)) :
    (((DCAG.PullbackAlgebra.pullbackUnitIso q.toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback q).map
          (@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal X) E (dualSheaf E)
            (dualSheafExactPairing X E hE)) ≫
        (DCAG.Chow.pullbackTensorIso q E (dualSheaf E)).hom).val.app
        (op (q ⁻¹ᵁ U))).hom (unitSection W.toRingedSpace (op (q ⁻¹ᵁ U)) 1) =
      ∑ j, tensorObjTmul W.toRingedSpace ((Scheme.Modules.pullback q).obj E)
        ((Scheme.Modules.pullback q).obj (dualSheaf E)) (op (q ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app (op U) (e j))
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
          (dualSheaf E)).val.app (op U) (l j)) := by
  classical
  have hg : (((Scheme.Modules.pullback q).map
        (@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal X) E (dualSheaf E)
          (dualSheafExactPairing X E hE))).val.app (op (q ⁻¹ᵁ U))).hom
      (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        (SheafOfModules.unit X.ringCatSheaf)).val.app (op U) (1 : X.presheaf.obj (op U))) =
      ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
          ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj E).obj
              (dualSheaf E)))).val.app (op U)
        (∑ j, tensorObjTmul X.toRingedSpace E (dualSheaf E) (op U) (e j) (l j)) :=
    (DCAG.Chow.pullback_map_unit_app q
        (@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal X) E (dualSheaf E)
          (dualSheafExactPairing X E hE)) U (unitSection X.toRingedSpace (op U) 1)).trans
      (congrArg (fun z ↦ ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        ((((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
          ⟨X.toRingedSpace.presheaf, X.toRingedSpace.IsSheaf⟩).obj E).obj
              (dualSheaf E)))).val.app (op U) z) hexp)
  exact DCAG.SheafOfModules.OnSpace.sheaf_comp3_app_apply_of W.toRingedSpace _ _ _
    (op (q ⁻¹ᵁ U)) _ (pullbackUnitIso_inv_apply_one q U) hg
    (pullbackTensorIso_apply_sum q E U e l)

/-- The evaluation of `q^*(ℰ^∨)` as a left dual of `q^*ℰ`, on a pure tensor of canonical
images.  It is the pullback of the function the local functional computes. -/
theorem pullbackDualPairing_evaluation_tmul (E : X.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (U : X.Opens) (lam : (dualSheaf E).val.obj (op U)) (m : E.val.obj (op U)) :
    ((@ExactPairing.evaluation _ _ (onSpaceModulesMonoidal W)
          ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback q).obj (dualSheaf E))
          (@exactPairingCongrRight _ _ (onSpaceModulesMonoidal W)
            ((Scheme.Modules.pullback q).obj E)
            ((Scheme.Modules.pullback q).obj (dualSheaf E))
            (dualSheaf ((Scheme.Modules.pullback q).obj E))
            (dualSheafExactPairing W ((Scheme.Modules.pullback q).obj E)
              (isFiniteLocallyFree_pullback q E hE))
            (pullbackDualSheafIso q E hE))).val.app (op (q ⁻¹ᵁ U))).hom
        (tensorObjTmul W.toRingedSpace ((Scheme.Modules.pullback q).obj (dualSheaf E))
          ((Scheme.Modules.pullback q).obj E) (op (q ⁻¹ᵁ U))
          (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
            (dualSheaf E)).val.app (op U) lam)
          (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app (op U) m)) =
      unitSection W.toRingedSpace (op (q ⁻¹ᵁ U))
        ((q.app U).hom (dualEval X.toRingedSpace E lam m)) := by
  refine Eq.trans (congrArg (fun φ ↦ (φ.val.app (op (q ⁻¹ᵁ U))).hom
      (tensorObjTmul W.toRingedSpace ((Scheme.Modules.pullback q).obj (dualSheaf E))
        ((Scheme.Modules.pullback q).obj E) (op (q ⁻¹ᵁ U))
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
          (dualSheaf E)).val.app (op U) lam)
        (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app (op U) m)))
    (@exactPairingCongrRight_evaluation _ _ (onSpaceModulesMonoidal W)
      ((Scheme.Modules.pullback q).obj E)
      ((Scheme.Modules.pullback q).obj (dualSheaf E))
      (dualSheaf ((Scheme.Modules.pullback q).obj E))
      (dualSheafExactPairing W ((Scheme.Modules.pullback q).obj E)
        (isFiniteLocallyFree_pullback q E hE))
      (pullbackDualSheafIso q E hE))) ?_
  refine Eq.trans (sheaf_comp_app_apply W.toRingedSpace _ _ (op (q ⁻¹ᵁ U)) _) ?_
  refine Eq.trans (congrArg (fun z ↦ ((@ExactPairing.evaluation _ _ (onSpaceModulesMonoidal W)
      ((Scheme.Modules.pullback q).obj E)
      (dualSheaf ((Scheme.Modules.pullback q).obj E))
      (dualSheafExactPairing W ((Scheme.Modules.pullback q).obj E)
        (isFiniteLocallyFree_pullback q E hE))).val.app (op (q ⁻¹ᵁ U))).hom z)
    (whiskerRight_tmul W.toRingedSpace (pullbackDualSheafIso q E hE).hom
      ((Scheme.Modules.pullback q).obj E) (op (q ⁻¹ᵁ U)) _ _)) ?_
  refine Eq.trans (evaluation_tmul W.toRingedSpace ((Scheme.Modules.pullback q).obj E)
    (q ⁻¹ᵁ U) _ _) ?_
  exact congrArg (unitSection W.toRingedSpace (op (q ⁻¹ᵁ U)))
    (DCAG.FundamentalGroup.pullbackDualSheafIso_unit_apply q E
      (@DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree X E hE) U lam m)

/-! ### The dual base-change map and the coevaluations -/

/-- The check `CategoryTheory.coevaluation_eq_of_trace_eq_id` asks for, with the candidate
section and the evaluation left as variables and their values on local sections taken as
hypotheses.  Keeping them free is what makes the statement proved here and the statement that
lemma uses syntactically the same; see the implementation notes. -/
private theorem pullbackDualPairing_trace_eq_id (E : X.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (s : 𝟙_ W.Modules ⟶ ((Scheme.Modules.pullback q).obj E) ⊗
      ((Scheme.Modules.pullback q).obj (dualSheaf E)))
    (eps : ((Scheme.Modules.pullback q).obj (dualSheaf E)) ⊗
      ((Scheme.Modules.pullback q).obj E) ⟶ 𝟙_ W.Modules)
    (hs : ∀ (V : X.Opens) (n : ℕ) (e : Fin n → E.val.obj (op V))
        (l : Fin n → (dualSheaf E).val.obj (op V)),
        ((@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal X) E (dualSheaf E)
              (dualSheafExactPairing X E hE)).val.app (op V)).hom
            (1 : X.presheaf.obj (op V)) =
          ∑ j, tensorObjTmul X.toRingedSpace E (dualSheaf E) (op V) (e j) (l j) →
        (s.val.app (op (q ⁻¹ᵁ V))).hom (unitSection W.toRingedSpace (op (q ⁻¹ᵁ V)) 1) =
          ∑ j, tensorObjTmul W.toRingedSpace ((Scheme.Modules.pullback q).obj E)
            ((Scheme.Modules.pullback q).obj (dualSheaf E)) (op (q ⁻¹ᵁ V))
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app (op V) (e j))
            (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
              (dualSheaf E)).val.app (op V) (l j)))
    (heps : ∀ (V : X.Opens) (lam : (dualSheaf E).val.obj (op V)) (m : E.val.obj (op V)),
        (eps.val.app (op (q ⁻¹ᵁ V))).hom
            (tensorObjTmul W.toRingedSpace ((Scheme.Modules.pullback q).obj (dualSheaf E))
              ((Scheme.Modules.pullback q).obj E) (op (q ⁻¹ᵁ V))
              (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
                (dualSheaf E)).val.app (op V) lam)
              (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app
                (op V) m)) =
          unitSection W.toRingedSpace (op (q ⁻¹ᵁ V))
            ((q.app V).hom (dualEval X.toRingedSpace E lam m)))
    (chi : (Scheme.Modules.pullback q).obj E ⟶ (Scheme.Modules.pullback q).obj E)
    (hchi : chi = (λ_ ((Scheme.Modules.pullback q).obj E)).inv ≫
        s ▷ ((Scheme.Modules.pullback q).obj E) ≫
        (α_ ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback q).obj (dualSheaf E))
          ((Scheme.Modules.pullback q).obj E)).hom ≫
        ((Scheme.Modules.pullback q).obj E) ◁ eps ≫
        (ρ_ ((Scheme.Modules.pullback q).obj E)).hom) :
    chi = 𝟙 ((Scheme.Modules.pullback q).obj E) := by
  classical
  refine hom_ext_of_pullbackUnit_locally q E _ _ _ fun x ↦ ?_
  obtain ⟨V₀, hxV₀, hV₀⟩ := coevaluation_locally_sum X.toRingedSpace E
    (isLocallyFiniteFreeSummand_of_isFiniteLocallyFree X E hE) x
  refine ⟨V₀, hxV₀, fun V k m ↦ ?_⟩
  obtain ⟨n, e, l, hexp⟩ := hV₀ V k
  have hdb : ∑ j, dualEval X.toRingedSpace E (l j) m • e j = m :=
    Eq.trans (Finset.sum_congr rfl fun j _ ↦
        congrArg (fun z ↦ dualEval X.toRingedSpace E (l j) m • z)
          (map_id_apply X.toRingedSpace E V (e j)).symm)
      (coevaluation_sum_identity X.toRingedSpace E
        (isLocallyFiniteFreeSummand_of_isFiniteLocallyFree X E hE) V e l hexp
        (op (Over.mk (𝟙 V))) m)
  have hT := trace_apply_of_sum W.toRingedSpace
      ((Scheme.Modules.pullback q).obj E) ((Scheme.Modules.pullback q).obj (dualSheaf E))
      s eps chi hchi (op (q ⁻¹ᵁ V))
      (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app (op V) m)
      (fun j ↦ ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app (op V) (e j))
      (fun j ↦ ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app
        (dualSheaf E)).val.app (op V) (l j))
      (fun j ↦ (q.app V).hom (dualEval X.toRingedSpace E (l j) m))
      (hs V n e l hexp) (fun j ↦ heps V (l j) m)
  refine Eq.trans ?_ (id_val_app_apply W ((Scheme.Modules.pullback q).obj E) (q ⁻¹ᵁ V)
    (((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app (op V) m)).symm
  exact hT.trans ((Finset.sum_congr rfl fun j _ ↦
      (DCAG.RingedSpace.pullbackUnit_smul q.toLRSHom.toShHom E (op V) _ (e j)).symm).trans
    ((map_sum _ _ _).symm.trans
      (congrArg (fun z ↦ ((Scheme.Modules.pullbackPushforwardAdjunction q).unit.app E).val.app
        (op V) z) hdb)))

/-- Let `q : W ⟶ X` be a morphism of schemes and `ℰ` a finite locally free `𝒪_X`-module. The
coevaluation of `q^*(ℰ^∨)` as a left dual of `q^*ℰ` is the pullback of the coevaluation of `ℰ`, read
through `𝒪_W ≅ q^*𝒪_X` and `q^*(ℰ ⊗ ℰ^∨) ≅ q^*ℰ ⊗ q^*(ℰ^∨)`. -/
theorem pullbackDualSheafIso_coevaluation_eq_pullback (E : X.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E) :
    @ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal W)
        ((Scheme.Modules.pullback q).obj E)
        ((Scheme.Modules.pullback q).obj (dualSheaf E))
        (@exactPairingCongrRight _ _ (onSpaceModulesMonoidal W)
          ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback q).obj (dualSheaf E))
          (dualSheaf ((Scheme.Modules.pullback q).obj E))
          (dualSheafExactPairing W ((Scheme.Modules.pullback q).obj E)
            (isFiniteLocallyFree_pullback q E hE))
          (pullbackDualSheafIso q E hE)) =
      (DCAG.PullbackAlgebra.pullbackUnitIso q.toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback q).map
          (@ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal X) E (dualSheaf E)
            (dualSheafExactPairing X E hE)) ≫
        (DCAG.Chow.pullbackTensorIso q E (dualSheaf E)).hom :=
  (coevaluation_eq_of_trace_eq_id
    (@exactPairingCongrRight _ _ (onSpaceModulesMonoidal W)
      ((Scheme.Modules.pullback q).obj E)
      ((Scheme.Modules.pullback q).obj (dualSheaf E))
      (dualSheaf ((Scheme.Modules.pullback q).obj E))
      (dualSheafExactPairing W ((Scheme.Modules.pullback q).obj E)
        (isFiniteLocallyFree_pullback q E hE))
      (pullbackDualSheafIso q E hE)) _
    (pullbackDualPairing_trace_eq_id q E hE _ _
      (fun V _n e l hexp ↦ pullbackCoevaluation_apply_one q E hE V e l hexp)
      (fun V lam m ↦ pullbackDualPairing_evaluation_tmul q E hE V lam m) _ rfl)).symm

/-! ### The factor section -/

/-- Tensoring a morphism with the identity of a fixed second factor is right whiskering. -/
private theorem tensorSheaf_map_id_right {Z : Scheme.{u}} {P P₂ : Z.Modules} (Q : Z.Modules)
    (u : P ⟶ P₂) :
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨Z.toRingedSpace.presheaf, Z.toRingedSpace.IsSheaf⟩)).map
        ((u, 𝟙 Q) : ((P, Q) : _ × _) ⟶ (P₂, Q)) =
      MonoidalCategory.whiskerRight u Q :=
  (DCAG.SheafOfModules.OnSpace.tensorHom_eq_tensorSheafMap Z.toRingedSpace u (𝟙 Q)).symm.trans
    (MonoidalCategory.tensorHom_id u Q)

/-- The comparison `q^*(𝒜 ⊗ ℬ) ≅ q^*𝒜 ⊗ q^*ℬ` of [Stacks, Tag 01CD] is natural in `𝒜`. -/
theorem pullbackTensorIso_whiskerRight {A A₂ : X.Modules} (B : X.Modules) (a : A ⟶ A₂) :
    (Scheme.Modules.pullback q).map (MonoidalCategory.whiskerRight a B) ≫
        (DCAG.Chow.pullbackTensorIso q A₂ B).hom =
      (DCAG.Chow.pullbackTensorIso q A B).hom ≫
        MonoidalCategory.whiskerRight ((Scheme.Modules.pullback q).map a)
          ((Scheme.Modules.pullback q).obj B) := by
  refine Eq.trans (congrArg (fun z ↦ (Scheme.Modules.pullback q).map z ≫
      (DCAG.Chow.pullbackTensorIso q A₂ B).hom) (tensorSheaf_map_id_right B a).symm) ?_
  refine Eq.trans ((DCAG.RingedSpace.comparisonNatTrans q.toLRSHom.toShHom).naturality
    ((a, 𝟙 B) : ((A, B) : _ × _) ⟶ (A₂, B))) ?_
  refine congrArg (fun z ↦ (DCAG.Chow.pullbackTensorIso q A B).hom ≫ z) ?_
  refine Eq.trans (congrArg (fun z ↦ (Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u}
        ⟨W.toRingedSpace.presheaf, W.toRingedSpace.IsSheaf⟩)).map
      ((((Scheme.Modules.pullback q).map a), z) :
        ((((Scheme.Modules.pullback q).obj A), ((Scheme.Modules.pullback q).obj B)) : _ × _) ⟶
          (((Scheme.Modules.pullback q).obj A₂), ((Scheme.Modules.pullback q).obj B))))
    ((Scheme.Modules.pullback q).map_id B)) ?_
  exact tensorSheaf_map_id_right ((Scheme.Modules.pullback q).obj B)
    ((Scheme.Modules.pullback q).map a)

/-- For `a : ℰ ⟶ ℰ₂` between modules on `X` with `ℰ` finite locally free, the duality section of
`q^*a` is the pullback of the duality section of `a`. -/
theorem pullbackDualSheafIso_dualSection_eq_pullback (E E₂ : X.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E) (a : E ⟶ E₂) :
    @ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal W)
          ((Scheme.Modules.pullback q).obj E)
          ((Scheme.Modules.pullback q).obj (dualSheaf E))
          (@exactPairingCongrRight _ _ (onSpaceModulesMonoidal W)
            ((Scheme.Modules.pullback q).obj E)
            ((Scheme.Modules.pullback q).obj (dualSheaf E))
            (dualSheaf ((Scheme.Modules.pullback q).obj E))
            (dualSheafExactPairing W ((Scheme.Modules.pullback q).obj E)
              (isFiniteLocallyFree_pullback q E hE))
            (pullbackDualSheafIso q E hE)) ≫
        MonoidalCategory.whiskerRight ((Scheme.Modules.pullback q).map a)
          ((Scheme.Modules.pullback q).obj (dualSheaf E)) =
      (DCAG.PullbackAlgebra.pullbackUnitIso q.toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback q).map (dualTensorHomEquiv X E E₂ hE a) ≫
        (DCAG.Chow.pullbackTensorIso q E₂ (dualSheaf E)).hom :=
  (congrArg (fun z ↦ z ≫ MonoidalCategory.whiskerRight
      ((Scheme.Modules.pullback q).map a)
      ((Scheme.Modules.pullback q).obj (dualSheaf E)))
    (pullbackDualSheafIso_coevaluation_eq_pullback q E hE)).trans
    (assoc_comp_eq_of_factor _ _ _ _ _ _ _
      ((congrArg ((Scheme.Modules.pullback q).map)
          (dualTensorHomEquiv_eq_coevaluation_comp X E E₂ hE a)).trans
        (Functor.map_comp _ _ _))
      (pullbackTensorIso_whiskerRight q (dualSheaf E) a))

/-! ### The two factor pairings of the external tensor product -/

variable {Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The first factor of the duality section of `a ⊠ b` is the pullback along `pr₁` of the duality
section of `a`. -/
theorem externalTensorProductFirstPairing_dualSection_eq_pullback (E E₂ : X.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E) (a : E ⟶ E₂) :
    @ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal (Limits.pullback f g))
          ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj E)
          ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj (dualSheaf E))
          (externalTensorProductFirstPairing f g E hE) ≫
        MonoidalCategory.whiskerRight
          ((Scheme.Modules.pullback (Limits.pullback.fst f g)).map a)
          ((Scheme.Modules.pullback (Limits.pullback.fst f g)).obj (dualSheaf E)) =
      (DCAG.PullbackAlgebra.pullbackUnitIso
          (Limits.pullback.fst f g).toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback (Limits.pullback.fst f g)).map
          (dualTensorHomEquiv X E E₂ hE a) ≫
        (DCAG.Chow.pullbackTensorIso (Limits.pullback.fst f g) E₂ (dualSheaf E)).hom :=
  pullbackDualSheafIso_dualSection_eq_pullback (Limits.pullback.fst f g) E E₂ hE a

/-- The second factor of the duality section of `a ⊠ b` is the pullback along `pr₂` of the duality
section of `b`. -/
theorem externalTensorProductSecondPairing_dualSection_eq_pullback (G G₂ : Y.Modules)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) (b : G ⟶ G₂) :
    @ExactPairing.coevaluation _ _ (onSpaceModulesMonoidal (Limits.pullback f g))
          ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj G)
          ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj (dualSheaf G))
          (externalTensorProductSecondPairing f g G hG) ≫
        MonoidalCategory.whiskerRight
          ((Scheme.Modules.pullback (Limits.pullback.snd f g)).map b)
          ((Scheme.Modules.pullback (Limits.pullback.snd f g)).obj (dualSheaf G)) =
      (DCAG.PullbackAlgebra.pullbackUnitIso
          (Limits.pullback.snd f g).toLRSHom.toShHom).inv ≫
        (Scheme.Modules.pullback (Limits.pullback.snd f g)).map
          (dualTensorHomEquiv Y G G₂ hG b) ≫
        (DCAG.Chow.pullbackTensorIso (Limits.pullback.snd f g) G₂ (dualSheaf G)).hom :=
  pullbackDualSheafIso_dualSection_eq_pullback (Limits.pullback.snd f g) G G₂ hG b

end AlgebraicGeometry
