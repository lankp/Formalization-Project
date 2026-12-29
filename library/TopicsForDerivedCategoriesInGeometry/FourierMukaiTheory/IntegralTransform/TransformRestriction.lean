/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FlatOverFieldTarget
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ConnectedComponents.Decomposition
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BaseChange
public import Preliminaries.Categories.Limits.PullbackComp
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.MorphismOfAdjoints
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.TransformRestriction
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Transport

/-!
# Integral transforms and open and closed subspaces

Let $Y_1$ and $Y_2$ be proper algebraic spaces over a field $k$, and let $j_C \colon C \to Y_1$ and
$j_D \colon D \to Y_2$ be open immersions with closed images.  Then $C$ and $D$ are proper over $k$,
and for $E \in D_{\mathrm{qc}}(Y_1 \times_k Y_2)$ there is a natural isomorphism
$\mathbf{L}(j_D)^* \Phi_E(\mathbf{R}(j_C)_* A) \cong \Phi_{\mathbf{L}(j_C \times_k j_D)^* E}(A)$.

## Main definitions

* `DCAG.AlgebraicSpace.prodMap`: the morphism $j_C \times j_D$ of fibre products.

## Main results

In the namespace `DCAG.AlgebraicSpace`:

* `nonempty_restrict_spanTransform_iso`: the isomorphism for a span, under flatness conditions.
* `isProperHom_and_nonempty_restrict_transformOver_iso`: [Lan26k, Lemma 6.10].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 6.10.
* [Stacks] The Stacks Project, Tags 08IN, 08IR and 0D6E.

## Tags

integral transform, open and closed subspace, base change, projection formula
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
  DCAG.BaseChange DCAG.IntegralTransform

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Y₁ Y₂ C D' Z : AlgebraicSpaces B S hS}

/-- The morphism $j_1 \times_Z j_2 \colon C \times_Z D \to Y_1 \times_Z Y_2$ of fibre products. -/
def prodMap (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z) (j₁ : C ⟶ Y₁) (j₂ : D' ⟶ Y₂) :
    pullback (j₁ ≫ f₁) (j₂ ≫ f₂) ⟶ pullback f₁ f₂ :=
  pullback.map _ _ _ _ j₁ j₂ (𝟙 Z) (Category.comp_id _) (Category.comp_id _)

/-- The morphism $j_1 \times_Z j_2$ followed by the first projection of $Y_1 \times_Z Y_2$ is the
first projection of $C \times_Z D$ followed by $j_1$. -/
@[reassoc (attr := simp)]
theorem prodMap_fst (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z) (j₁ : C ⟶ Y₁) (j₂ : D' ⟶ Y₂) :
    prodMap f₁ f₂ j₁ j₂ ≫ pullback.fst f₁ f₂ = pullback.fst _ _ ≫ j₁ :=
  pullback.lift_fst _ _ _

/-- The morphism $j_1 \times_Z j_2$ followed by the second projection of $Y_1 \times_Z Y_2$ is the
second projection of $C \times_Z D$ followed by $j_2$. -/
@[reassoc (attr := simp)]
theorem prodMap_snd (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z) (j₁ : C ⟶ Y₁) (j₂ : D' ⟶ Y₂) :
    prodMap f₁ f₂ j₁ j₂ ≫ pullback.snd f₁ f₂ = pullback.snd _ _ ≫ j₂ :=
  pullback.lift_snd _ _ _

/-! ### The squares -/

section Squares

variable (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z) (j₁ : C ⟶ Y₁) (j₂ : D' ⟶ Y₂)

/-- The morphism $j_1 \times_Z \operatorname{id} \colon C \times_Z D \to Y_1 \times_Z D$. -/
def prodMapId : pullback (j₁ ≫ f₁) (j₂ ≫ f₂) ⟶ pullback f₁ (j₂ ≫ f₂) :=
  pullback.lift (pullback.fst _ _ ≫ j₁) (pullback.snd _ _) (by simp [pullback.condition])

/-- The morphism $j_1 \times_Z \operatorname{id}$ followed by the first projection of
$Y_1 \times_Z D$ is the first projection of $C \times_Z D$ followed by $j_1$. -/
@[reassoc (attr := simp)]
theorem prodMapId_fst :
    prodMapId f₁ f₂ j₁ j₂ ≫ pullback.fst f₁ (j₂ ≫ f₂) = pullback.fst (j₁ ≫ f₁) (j₂ ≫ f₂) ≫ j₁ :=
  pullback.lift_fst _ _ _

/-- The morphism $j_1 \times_Z \operatorname{id}$ followed by the second projection of
$Y_1 \times_Z D$ is the second projection of $C \times_Z D$. -/
@[reassoc (attr := simp)]
theorem prodMapId_snd :
    prodMapId f₁ f₂ j₁ j₂ ≫ pullback.snd f₁ (j₂ ≫ f₂) = pullback.snd (j₁ ≫ f₁) (j₂ ≫ f₂) :=
  pullback.lift_snd _ _ _

/-- The morphism $j_1 \times_Z j_2$ is the composite of $j_1 \times_Z \operatorname{id} \colon C
\times_Z D \to Y_1 \times_Z D$ and the morphism $Y_1 \times_Z D \to Y_1 \times_Z Y_2$ induced by
$j_2$. -/
theorem prodMapId_comp_mapOfComp :
    prodMapId f₁ f₂ j₁ j₂ ≫ pullback.mapOfComp f₁ j₂ f₂ = prodMap f₁ f₂ j₁ j₂ := by
  ext <;> simp

/-- The square of $j_1 \times_Z \operatorname{id}$ and $j_1$ over the first projections is
cartesian. -/
theorem isPullback_prodMapId :
    IsPullback (pullback.fst _ _) (prodMapId f₁ f₂ j₁ j₂) j₁ (pullback.fst _ _) :=
  .flip <| .of_right (h₁₂ := pullback.snd f₁ (j₂ ≫ f₂)) (h₂₂ := f₁) (v₁₃ := j₂ ≫ f₂)
    (by simpa using (IsPullback.of_hasPullback (j₁ ≫ f₁) (j₂ ≫ f₂)).flip) (by simp)
    (IsPullback.of_hasPullback f₁ (j₂ ≫ f₂)).flip

/-- The product of two flat morphisms is flat. -/
theorem isFlatHom_prodMap {j₁ : C ⟶ Y₁} {j₂ : D' ⟶ Y₂} (hj₁ : IsFlatHom j₁) (hj₂ : IsFlatHom j₂) :
    IsFlatHom (prodMap f₁ f₂ j₁ j₂) := by
  rw [← prodMapId_comp_mapOfComp]
  exact isFlat_comp B S hS (pullback (j₁ ≫ f₁) (j₂ ≫ f₂)).2 (pullback f₁ (j₂ ≫ f₂)).2
    (pullback f₁ f₂).2 (prodMapId f₁ f₂ j₁ j₂).hom (pullback.mapOfComp f₁ j₂ f₂).hom
    (IntegralTransform.isFlatHom_of_isPullback (isPullback_prodMapId f₁ f₂ j₁ j₂) hj₁)
    (IntegralTransform.isFlatHom_of_isPullback (pullback.isPullback_mapOfComp f₁ j₂ f₂).flip hj₂)

end Squares

/-! ### The transform of a direct image, restricted to a subspace -/

/-- Let `Y₁ ←p- W -q→ Y₂` be a span of algebraic spaces with `q` quasi-compact and quasi-separated,
$j_1 \colon C \to Y_1$ a quasi-compact and quasi-separated morphism, and $j_2 \colon D \to Y_2$ a
flat morphism.  Let $W_2 = W \times_{Y_2} D$ be flat over $Y_1$, and let
$W_3 = C \times_{Y_1} W_2$.  Then for $E \in D_{\mathrm{qc}}(W)$ there is an isomorphism
$\mathbf{L}j_2^* \Phi_E(\mathbf{R}(j_1)_* A) \cong \Phi_{E'}(A)$, natural in
$A \in D_{\mathrm{qc}}(C)$, for the pullback $E'$ of $E$ to $W_3$: flat base change for the two
squares and the projection formula. -/
theorem nonempty_restrict_spanTransform_iso {W W₂ W₃ : AlgebraicSpaces B S hS} {p : W ⟶ Y₁}
    {q : W ⟶ Y₂} {j₁ : C ⟶ Y₁} {j₂ : D' ⟶ Y₂} {a : W₂ ⟶ W} {q₂ : W₂ ⟶ D'} {b : W₃ ⟶ W₂}
    {p₃ : W₃ ⟶ C} (sq₂ : IsPullback a q₂ q j₂) (sq₁ : IsPullback p₃ b j₁ (a ≫ p))
    (hc : IsQuasiCompact B S hS q.hom) (hs : IsQuasiSeparated B S hS q.hom) (hj₂ : IsFlatHom j₂)
    (hc₁ : IsQuasiCompact B S hS j₁.hom) (hs₁ : IsQuasiSeparated B S hS j₁.hom)
    (hp : IsFlatHom (a ≫ p)) {E : D B S hS W} (hE : Dqc W E) :
    Nonempty ((Dqc C).ι ⋙ push j₁ ⋙ spanTransform p q E ⋙ pull j₂ ≅
      (Dqc C).ι ⋙ spanTransform p₃ (b ≫ q₂) ((pull (b ≫ a)).obj E)) := by
  refine (tensorPullPushData B S hS).nonempty_restrictTransform_iso sq₂.toCommSq.flip
    sq₁.toCommSq.flip E (Dqc C)
    (fun A hA ↦ Mates.isIso_theta_app_of_isFlat sq₂ hc hs hj₂ _ ?_)
    (fun A hA ↦ Mates.isIso_theta_app_of_isFlat sq₁ hc₁ hs₁ hp _ hA)
    fun A hA ↦ IntegralTransform.isIso_projMap_app b
      (IntegralTransform.isQuasiCompact_hom_of_isPullback sq₁ hc₁)
      (IntegralTransform.isQuasiSeparated_hom_of_isPullback sq₁ hs₁) ?_ ?_
  · exact qcohDerived_smallEtaleDerivedTensor W _ _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS p _
        (dqc_push j₁ hc₁ hs₁ _ hA)) hE
  · exact derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS a E hE
  · exact derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS p₃ _ hA

/-- An open immersion with closed image, followed by a proper morphism, is proper. -/
theorem isProperHom_comp_of_isOpenImmersion {f : Y₁ ⟶ Z} (hf : IsProperHom f) {j : C ⟶ Y₁}
    (hj : IsOpenImmersion B S hS j.hom) (hc : IsClosed (Set.range (ptsMap j))) :
    IsProperHom (j ≫ f) :=
  isProper_comp' B S hS j.hom f.hom Y₁.2 Z.2 (isProper_of_isClosedImmersion B S hS C.2 Y₁.2 _
    (isClosedImmersion_of_isOpenImmersion_of_isClosed_range_pointsMap B S hS j.hom hj hc)) hf

variable {k : Type u} [Field k] {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {f₁ : Y₁ ⟶ fieldSpace hS hk σ} {f₂ : Y₂ ⟶ fieldSpace hS hk σ}

/-- **Lemma 6.10** (`lem:transform_restriction`): the restriction of an integral transform to open
and closed subspaces.

Source statement: "Let $f_i\colon Y_i\to\operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Suppose that $j_C\colon C\to Y_1$ and $j_D\colon D\to Y_2$ are open
immersions such that $|j_C|(|C|)$ and $|j_D|(|D|)$ are closed. Then $C$ and $D$ are proper over $k$.
Moreover, for every $E\in D_{\operatorname{qc}}(Y_1\times_kY_2)$ and
$A\in D^b_{\operatorname{coh}}(C)$, there exists a natural isomorphism
$\mathbf{L}(j_D)^\ast\Phi_E(\mathbf{R}(j_C)_\ast A)
\cong\Phi_{\mathbf{L}(j_C\times_k j_D)^\ast E}(A)$, where the right-hand side is the integral
transform with kernel $\mathbf{L}(j_C\times_k j_D)^\ast E\in D_{\operatorname{qc}}(C\times_kD)$."

The isomorphism is natural in $A \in D_{\mathrm{qc}}(C)$. -/
@[paper Lan26k "lem:transform_restriction"]
theorem isProperHom_and_nonempty_restrict_transformOver_iso (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) {j₁ : C ⟶ Y₁} {j₂ : D' ⟶ Y₂} (hj₁ : IsOpenImmersion B S hS j₁.hom)
    (hj₂ : IsOpenImmersion B S hS j₂.hom) (hc₁ : IsClosed (Set.range (ptsMap j₁)))
    (hc₂ : IsClosed (Set.range (ptsMap j₂))) :
    IsProperHom (j₁ ≫ f₁) ∧ IsProperHom (j₂ ≫ f₂) ∧ ∀ E : D B S hS (pullback f₁ f₂), Dqc _ E →
      Dqc _ ((pull (prodMap f₁ f₂ j₁ j₂)).obj E) ∧
      Nonempty ((Dqc C).ι ⋙ push j₁ ⋙ transformOver f₁ f₂ E ⋙ pull j₂ ≅
        (Dqc C).ι ⋙ transformOver (j₁ ≫ f₁) (j₂ ≫ f₂)
          ((pull (prodMap f₁ f₂ j₁ j₂)).obj E)) := by
  refine ⟨isProperHom_comp_of_isOpenImmersion hf₁ hj₁ hc₁,
    isProperHom_comp_of_isOpenImmersion hf₂ hj₂ hc₂, fun E hE ↦
      ⟨derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS _ E hE, ?_⟩⟩
  have hq := isQuasiCompact_and_isQuasiSeparated j₁ hj₁ hc₁
  have sq := IsPullback.of_hasPullback f₁ f₂
  have hp : IsFlatHom (pullback.fst f₁ (j₂ ≫ f₂)) :=
    IntegralTransform.isFlatHom_of_isPullback (IsPullback.of_hasPullback f₁ (j₂ ≫ f₂)).flip
      (isFlat_to_field B S hS D'.2 (Iso.refl _) (j₂ ≫ f₂).hom)
  have ha := pullback.mapOfComp_fst f₁ j₂ f₂
  have := nonempty_restrict_spanTransform_iso (p := pullback.fst f₁ f₂)
    (pullback.isPullback_mapOfComp f₁ j₂ f₂) (ha.symm ▸ isPullback_prodMapId f₁ f₂ j₁ j₂)
    (IntegralTransform.isQuasiCompact_hom_of_isPullback sq
      (IntegralTransform.isQuasiCompact_of_isProper hf₁))
    (IntegralTransform.isQuasiSeparated_hom_of_isPullback sq
      (IntegralTransform.isQuasiSeparated_of_isProper hf₁))
    (isFlatHom_of_isOpenImmersion j₂ hj₂) hq.1 hq.2 (ha.symm ▸ hp) hE
  rwa [prodMapId_snd, prodMapId_comp_mapOfComp] at this

end DCAG.AlgebraicSpace
