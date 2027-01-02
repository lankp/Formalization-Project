/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
public import SchemeTheory.Schemes.Modules.StalkImage
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.InducedStalkEquiv.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PartnerGraph

/-!
# The comparison of the dualizing sheaves of partners at the generic point

Let $Y_1$ and $Y_2$ be proper over a field $k$, with $Y_1$ integral, and let
$i \colon U \to Y_1$ and $\phi \colon U \to Y_2$ be open immersions over $k$ from an integral
scheme with generic point $\xi$.  Put $\xi_1 = i(\xi)$, the generic point of $Y_1$, and
$\xi_2 = \phi(\xi)$, and let $v_0$ be the image of $\xi$ under the graph $(i, \phi)$.  The local
ring of $Y_2$ at $\xi_2$ and the residue field of $v_0$ are identified with $k(Y_1)$.  If $E$ is the
kernel of an equivalence which is over $U$ the direct image of an invertible sheaf along the graph,
then an isomorphism $\theta$ of the twists of $E$ by the dualizing sheaves induces an isomorphism
$\psi$ from $\omega_{Y_1, \xi_1}$ to $\omega_{Y_2, \xi_2}$.

## Main results

* `DCAG.FieldKernels.eq_genericGraphPoint_iff`: a morphism from
  $\operatorname{Spec}(k(Y_1))$ to $Y_1 \times_k Y_2$ is the one above if it has image $v_0$ and
  induces the identity of $k(Y_1)$ through $p_1$.
* `DCAG.FieldKernels.existsUnique_isInducedStalkEquiv_dualizingSheaf`: the existence and
  uniqueness of $\psi$.

## Tags

dualizing sheaf, Fourier–Mukai partner, generic point, function field
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open DCAG.Duality hiding derivedPullback derivedPushforward
open AlgebraicGeometry.Scheme.Modules
open DCAG.DerivedTensor.RingedSite DCAG.ModuleSkyscraper

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.FieldKernels

section FunctionField

variable {U Y₁ Y₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral U] [AlgebraicGeometry.IsIntegral Y₁]
  (i : U ⟶ Y₁) (φ : U ⟶ Y₂) [IsOpenImmersion i] [IsOpenImmersion φ]

/-- The identification of the local ring of $Y_2$ at $\xi_2$ with $k(Y_1)$ is the one through the
local ring of $U$ at $\xi$. -/
theorem functionFieldMap_functionFieldEquiv (c) :
    i.functionFieldMap (functionFieldEquiv i φ c) = φ.stalkMap (genericPoint U) c :=
  congrArg (fun f : Y₂.presheaf.stalk (φ (genericPoint U)) ⟶ U.presheaf.stalk _ ↦ f c)
    (show (φ.stalkMap (genericPoint U) ≫ inv i.functionFieldMap) ≫ i.functionFieldMap = _ by simp)

/-- The generic point of $U$, as a morphism to $Y_1$, is the generic point of $Y_1$ composed with
the spectrum of the map of function fields. -/
theorem Spec_map_functionFieldMap_fromSpecStalk :
    Spec.map i.functionFieldMap ≫ Y₁.fromSpecStalk (genericPoint Y₁) =
      U.fromSpecStalk (genericPoint U) ≫ i :=
  functionFieldMap_fromSpecStalk i

variable {S : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i φ} (w : φ ≫ f₂ = i ≫ f₁)

omit [IsOpenImmersion φ] in
/-- The first projection of the generic point of the graph is the generic point of $Y_1$. -/
@[reassoc (attr := simp)]
theorem genericGraphPoint_fst :
    genericGraphPoint w ≫ pullback.fst f₁ f₂ = Y₁.fromSpecStalk (genericPoint Y₁) := by
  rw [genericGraphPoint, Category.assoc, Category.assoc, graphMap_fst,
    ← Spec_map_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc, IsIso.hom_inv_id, Spec.map_id,
    Category.id_comp]

/-- The second projection of the generic point of the graph is the point $\xi_2$ of $Y_2$, with the
identification of its local ring and $k(Y_1)$. -/
@[reassoc (attr := simp)]
theorem genericGraphPoint_snd :
    genericGraphPoint w ≫ pullback.snd f₁ f₂ =
      Spec.map (CommRingCat.ofHom (functionFieldEquiv i φ).toRingHom) ≫
        Y₂.fromSpecStalk (φ (genericPoint U)) := by
  rw [genericGraphPoint, Category.assoc, Category.assoc, graphMap_snd,
    ← Scheme.SpecMap_stalkMap_fromSpecStalk, ← Spec.map_comp_assoc]
  rfl

omit [IsOpenImmersion φ] in
/-- The image of the morphism is $v_0$. -/
@[simp]
theorem genericGraphPoint_apply (x) : genericGraphPoint w x = graphMap w (genericPoint U) := by
  have hx : (Spec.map (inv i.functionFieldMap)) x = IsLocalRing.closedPoint _ := by
    have : Subsingleton (Spec (U.presheaf.stalk (genericPoint U))) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum U.functionField))
    exact Subsingleton.elim _ _
  rw [genericGraphPoint, Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hx,
    Scheme.fromSpecStalk_closedPoint]

/-- A morphism from the spectrum of a field with image $v$ factors through the residue field of
$v$. -/
private theorem exists_eq_comp_fromSpecResidueField {K : Type u} [Field K] {P : Scheme.{u}}
    (g : Spec (.of K) ⟶ P) {v : P} (hv : g (IsLocalRing.closedPoint K) = v) :
    ∃ b : P.residueField v ⟶ .of K, g = Spec.map b ≫ P.fromSpecResidueField v := by
  subst hv
  exact ⟨_, (Scheme.descResidueField_stalkClosedPointTo_fromSpecResidueField K P g).symm⟩

/-- Let $p \colon P \to X$ be a morphism which is surjective from the residue field of $p(v)$ to
that of $v$.  Two morphisms from the spectrum of a field to $P$ with image $v$ are equal if their
compositions with $p$ are. -/
private theorem hom_ext_of_surjective_residue {K : Type u} [Field K] {P X : Scheme.{u}} (p : P ⟶ X)
    {v : P} (hp : Function.Surjective ((IsLocalRing.residue (P.presheaf.stalk v)).comp
      (p.stalkMap v).hom)) {g g' : Spec (.of K) ⟶ P} (hg : g (IsLocalRing.closedPoint K) = v)
    (hg' : g' (IsLocalRing.closedPoint K) = v) (h : g ≫ p = g' ≫ p) : g = g' := by
  obtain ⟨b, rfl⟩ := exists_eq_comp_fromSpecResidueField g hg
  obtain ⟨b', rfl⟩ := exists_eq_comp_fromSpecResidueField g' hg'
  have : Epi (p.residueFieldMap v) := ConcreteCategory.epi_of_surjective _ fun x ↦ by
    obtain ⟨c, rfl⟩ := hp x
    exact ⟨X.residue _ c, congrArg (fun f : X.presheaf.stalk (p v) ⟶ P.residueField v ↦ f c)
      (Scheme.residue_residueFieldMap p v)⟩
  rw [Category.assoc, Category.assoc, ← Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, cancel_mono, Spec.map_inj, cancel_epi] at h
  rw [h]

omit [IsOpenImmersion φ] in
/-- **The identification of $\kappa(v_0)$ with $k(Y_1)$.**  A morphism from
$\operatorname{Spec}(k(Y_1))$ to $Y_1 \times_S Y_2$ is `genericGraphPoint` if and only if its image
is $v_0$ and the homomorphism from $\kappa(v_0)$ to $k(Y_1)$ which it induces is inverse to the one
from $k(Y_1)$ to $\kappa(v_0)$ induced by $p_1$. -/
theorem eq_genericGraphPoint_iff {g : Spec Y₁.functionField ⟶ pullback f₁ f₂} :
    g = genericGraphPoint w ↔ g (IsLocalRing.closedPoint Y₁.functionField) =
      graphMap w (genericPoint U) ∧
        g ≫ pullback.fst f₁ f₂ = Y₁.fromSpecStalk (genericPoint Y₁) := by
  refine ⟨?_, fun ⟨h₁, h₂⟩ ↦ hom_ext_of_surjective_residue (K := Y₁.functionField)
    (pullback.fst f₁ f₂) (bijective_residue_comp_stalkMap_fst w (genericPoint U)
      (Field.toIsField U.functionField)).2 h₁ (genericGraphPoint_apply w _)
        (h₂.trans (genericGraphPoint_fst w).symm)⟩
  rintro rfl
  exact ⟨genericGraphPoint_apply w _, genericGraphPoint_fst w⟩

/-- The isomorphism of the local rings at the projections of $v_0$ is the one of $k(Y_1)$ and
$\mathcal{O}_{Y_2, \xi_2}$. -/
theorem graphStalkEquivSnd_symm_graphStalkEquivFst (c : Y₁.functionField) :
    (graphStalkEquivSnd w (genericPoint U)).symm (graphStalkEquivFst w (genericPoint U)
      (Y₁.presheaf.stalkSpecializes (specializes_of_eq (genericPoint_eq_fst_graphMap w).symm) c)) =
    Y₂.presheaf.stalkSpecializes (specializes_of_eq (snd_graphMap_apply w (genericPoint U)))
      ((functionFieldEquiv i φ).symm c) := by
  obtain ⟨d, rfl⟩ := (functionFieldEquiv i φ).surjective c
  rw [RingEquiv.symm_apply_eq, RingEquiv.symm_apply_apply]
  have h₁ : Y₁.presheaf.stalkSpecializes (specializes_of_eq (genericPoint_eq_fst_graphMap w).symm) ≫
      (pullback.fst f₁ f₂).stalkMap (graphMap w (genericPoint U)) ≫
        (graphMap w).stalkMap (genericPoint U) = i.functionFieldMap := by
    rw [stalkMap_fst_comp_stalkMap_graphMap, i.functionFieldMap_eq_stalkCongr_comp,
      TopCat.Presheaf.stalkCongr_hom]
    exact TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _
  have h₂ : Y₂.presheaf.stalkSpecializes
        (specializes_of_eq (snd_graphMap_apply w (genericPoint U))) ≫
      (pullback.snd f₁ f₂).stalkMap (graphMap w (genericPoint U)) ≫
        (graphMap w).stalkMap (genericPoint U) = φ.stalkMap (genericPoint U) := by
    rw [stalkMap_snd_comp_stalkMap_graphMap, TopCat.Presheaf.stalkCongr_hom]
    refine (TopCat.Presheaf.stalkSpecializes_comp_assoc _ _ _ _).trans ?_
    exact (congrArg (· ≫ _) (TopCat.Presheaf.stalkSpecializes_refl _ _)).trans (Category.id_comp _)
  exact ((congrArg (fun f : Y₁.functionField ⟶ U.presheaf.stalk _ ↦ f (functionFieldEquiv i φ d))
    h₁).trans (functionFieldMap_functionFieldEquiv i φ d)).trans
      (congrArg (fun f : Y₂.presheaf.stalk (φ (genericPoint U)) ⟶ U.presheaf.stalk _ ↦ f d) h₂).symm

end FunctionField

section Partner

variable {k : Type u} [Field k] {U Y₁ Y₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral U]
  [AlgebraicGeometry.IsIntegral Y₁] {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

/-- **The comparison of the dualizing sheaves at the generic point.**  An isomorphism $\theta$ of
the twists of $E$ by the dualizing sheaves induces a unique isomorphism $\psi$ from
$\omega_{Y_1, \xi_1}$ to $\omega_{Y_2, \xi_2}$. -/
theorem existsUnique_isInducedStalkEquiv_dualizingSheaf
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s))
    (θ : ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) :
    ∃! ψ, IsInducedStalkEquiv w θ (-s (genericPoint U)) ψ := by
  obtain ⟨χ, ⟨h, h'⟩, hu⟩ := existsUnique_addEquiv_stalk_dualizingSheaf w h₁ hd₁ h₂ hd₂ hL e θ
  let A := (dualizingSheaf f₁).stalkCongrEquiv (genericPoint_eq_fst_graphMap w)
  let B := (dualizingSheaf f₂).stalkCongrEquiv (snd_graphMap_apply w (genericPoint U)).symm
  refine ⟨A.trans (χ.trans B.symm), ⟨fun c x ↦ ?_, fun a x ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
  · refine B.symm_apply_eq.mpr ?_
    have hA : A (c • x) = Y₁.presheaf.stalkSpecializes _ c • A x := stalkCongrEquiv_smul _ _ c x
    have hB := (dualizingSheaf f₂).stalkCongrEquiv_smul (snd_graphMap_apply w (genericPoint U)).symm
      ((functionFieldEquiv i φ).symm c) (B.symm (χ (A x)))
    refine (congrArg χ hA).trans ((h _ _).trans (Eq.trans ?_ hB.symm))
    exact congrArg₂ (· • ·) (graphStalkEquivSnd_symm_graphStalkEquivFst w c)
      (B.apply_symm_apply _).symm
  · exact (h' a (A x)).trans (congrArg _ (B.apply_symm_apply _).symm)
  · have : A.symm.trans (ψ.trans B) = χ := by
      refine hu _ ⟨fun c x ↦ ?_, fun a x ↦ ?_⟩
      · obtain ⟨c, rfl⟩ := (Y₁.presheaf.stalkCongr
          (.of_eq (genericPoint_eq_fst_graphMap w))).commRingCatIsoToRingEquiv.surjective c
        obtain ⟨y, rfl⟩ := A.surjective x
        have hA : A (c • y) = Y₁.presheaf.stalkSpecializes _ c • A y := stalkCongrEquiv_smul _ _ c y
        refine (congrArg (fun z ↦ B (ψ z)) (A.symm_apply_eq.mpr hA.symm)).trans
          ((congrArg B (hψ.map_smul c y)).trans ((stalkCongrEquiv_smul _ _ _ _).trans ?_))
        exact congrArg₂ (· • ·) (graphStalkEquivSnd_symm_graphStalkEquivFst w c).symm
          (congrArg (fun z ↦ B (ψ z)) (A.symm_apply_apply y).symm)
      · exact (congrArg _ (congrArg _ (A.apply_symm_apply x).symm)).trans
          (hψ.map_stalkProduct a (A.symm x))
    ext x
    exact (B.symm_apply_eq.mpr ((DFunLike.congr_fun this (A x)).symm.trans
      (congrArg (fun y ↦ B (ψ y)) (A.symm_apply_apply x)))).symm

end Partner

end DCAG.FieldKernels
