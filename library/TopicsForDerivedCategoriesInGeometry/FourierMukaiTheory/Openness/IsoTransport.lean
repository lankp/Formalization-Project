/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ImageOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.MorphismProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.MonoidalPull
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Restriction
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded

/-!
# Derived pullback along an isomorphism; integral transforms of isomorphic spans

Used in GL26 §12 (`sec:loci`), over algebraic spaces ("pseudofunctoriality identifies the fibre
kernels").

## Main definitions

* `pullEquivalence e`: for an isomorphism `e : X ≅ Y` of algebraic spaces, `Le^* : D(Y) ⥤ D(X)`
  is an equivalence with inverse `L(e⁻¹)^*` (Stacks 0D6D: the composition and unit isomorphisms
  of `L(-)^*`).  `pushIsoPull e : Re_* ≅ L(e⁻¹)^*` (uniqueness of right adjoints).
* `spanTransformIso`: for spans `A₁ ⟵ W ⟶ A₂`, `A₁' ⟵ W' ⟶ A₂'`, isomorphisms `φ_i : A_i' ≅ A_i`,
  `ψ : W' ≅ W` commuting with the legs, and kernels `K' ≅ Lψ^*K`, the integral transforms satisfy
  `Φ'_{K'} ≅ L(φ₁⁻¹)^* ⋙ Φ_K ⋙ Lφ₂^*`.

## Main results

* `dqc_pull_iso_iff`: `Le^*` preserves and reflects `D_qc`; `dbCoh_pull_iso`: it preserves
  `D^b_coh`.
* `fFOrEquivOn_spanTransform_iff`: consequently "fully faithful (an equivalence) on `D_qc`, on
  `D^b_coh`" is invariant under isomorphisms of spans.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 07A4, 08F4, 08H4, 0D6D.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Openness

open DCAG.AlgebraicSpace DCAG.IntegralTransform

open DCAG.CategoricalPreliminaries

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Pullback along an isomorphism -/

section Iso

variable {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y)

/-- `Re_* ≅ L(e⁻¹)^*` for an isomorphism `e` (both are right adjoint to `Le^*`). -/
def pushIsoPull : push e.hom ≅ pull e.inv :=
  (pullPushAdj e.hom).rightAdjointUniq (pullEquivalence e).toAdjunction

/-- `𝟭 ≅ L(e⁻¹)^* ∘ Le^*`, the unit of `pullEquivalence e`. -/
def pullHomInvIso : 𝟭 (D B S hS Y) ≅ pull e.hom ⋙ pull e.inv := (pullEquivalence e).unitIso

/-- `Le^* ∘ L(e⁻¹)^* ≅ 𝟭`, the counit of `pullEquivalence e`. -/
def pullInvHomIso : pull e.inv ⋙ pull e.hom ≅ 𝟭 (D B S hS X) := (pullEquivalence e).counitIso

/-- `L(e⁻¹)^* Le^* E ≅ E`. -/
def pullInvPullIso (E : D B S hS Y) : (pull e.inv).obj ((pull e.hom).obj E) ≅ E :=
  ((pullEquivalence e).unitIso.app E).symm

/-- `Le^* L(e⁻¹)^* E ≅ E`. -/
def pullPullInvIso (E : D B S hS X) : (pull e.hom).obj ((pull e.inv).obj E) ≅ E :=
  (pullEquivalence e).counitIso.app E

/-- An isomorphism of algebraic spaces is surjective on points (AxiomMath's
`AlgebraicGeometry.Space.isSurjective_of_isIso`). -/
theorem isSurjective_of_iso : IsSurjective B S hS e.hom.hom := by
  have : IsIso e.hom.hom := (inferInstance : IsIso ((ObjectProperty.ι _).map e.hom))
  exact isSurjective_of_isIso B S hS e.hom.hom

/-- `Le^*` preserves and reflects `D_qc` (Stacks 08F4). -/
theorem dqc_pull_iso_iff (E : D B S hS Y) :
    Dqc X ((pull e.hom).obj E) ↔ Dqc Y E :=
  have : (Dqc Y).IsClosedUnderIsomorphisms := AlgebraicSpace.isClosedUnderIsomorphisms_dqc Y
  ⟨fun h ↦ (Dqc Y).prop_of_iso (pullInvPullIso e E)
    (AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS e.inv _ h),
    AlgebraicGeometry.Space.derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS e.hom E⟩

end Iso

/-! ### Integral transforms of isomorphic spans -/

section Span

variable {A₁ A₂ W A₁' A₂' W' : AlgebraicSpaces B S hS}

/-- `Lψ^*(-) ⊗^L K' ≅ Lψ^*(- ⊗^L K)`, naturally, for `K' ≅ Lψ^*K` (Stacks 07A4). -/
def pullTensorFlipIso (ψ : W' ⟶ W) (K : D B S hS W) (K' : D B S hS W')
    (κ : K' ≅ (pull ψ).obj K) :
    pull ψ ⋙ (tensor W').flip.obj K' ≅ (tensor W).flip.obj K ⋙ pull ψ :=
  NatIso.ofComponents
    (fun M ↦ ((tensor W').obj ((pull ψ).obj M)).mapIso κ ≪≫
      (AlgebraicSpace.pullTensorIso ψ M K).symm)
    (fun {M M'} f ↦ by
      simp only [Functor.comp_map, Functor.flip_obj_map, Iso.trans_hom, Functor.mapIso_hom,
        Iso.symm_hom, Category.assoc]
      rw [← Category.assoc, ← NatTrans.naturality, Category.assoc]
      congr 1
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact Mates.pullTensorIso_naturality_left ψ f K)

/-- **Integral transforms of isomorphic spans are conjugate**: for spans `p : W ⟶ A₁`,
`q : W ⟶ A₂` and `p' : W' ⟶ A₁'`, `q' : W' ⟶ A₂'`, isomorphisms `φ_i : A_i' ≅ A_i`, `ψ : W' ≅ W`
with `p' ≫ φ₁ = ψ ≫ p`, `q' ≫ φ₂ = ψ ≫ q`, and kernels `K' ≅ Lψ^*K`,
`Rq'_*(Lp'^*(-) ⊗^L K') ≅ Lφ₂^* Rq_*(Lp^* L(φ₁⁻¹)^*(-) ⊗^L K)`. -/
def spanTransformIso (p : W ⟶ A₁) (q : W ⟶ A₂) (K : D B S hS W) (p' : W' ⟶ A₁')
    (q' : W' ⟶ A₂') (K' : D B S hS W') (φ₁ : A₁' ≅ A₁) (φ₂ : A₂' ≅ A₂) (ψ : W' ≅ W)
    (hp : p' ≫ φ₁.hom = ψ.hom ≫ p) (hq : q' ≫ φ₂.hom = ψ.hom ≫ q)
    (κ : K' ≅ (pull ψ.hom).obj K) :
    spanTransform p' q' K' ≅ pull φ₁.inv ⋙ spanTransform p q K ⋙ pull φ₂.hom := by
  have hp' : p' = (ψ.hom ≫ p) ≫ φ₁.inv := by
    rw [← hp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hq' : q' = (ψ.hom ≫ q) ≫ φ₂.inv := by
    rw [← hq, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  -- `Lp'^* ≅ L(φ₁⁻¹)^* ⋙ Lp^* ⋙ Lψ^*`
  let s₁ : pull p' ≅ pull φ₁.inv ⋙ pull p ⋙ pull ψ.hom :=
    eqToIso (congrArg (fun f ↦ pull f) hp') ≪≫
      BaseChange.pullComp B S hS (ψ.hom ≫ p) φ₁.inv ≪≫
        isoWhiskerLeft (pull φ₁.inv) (BaseChange.pullComp B S hS ψ.hom p)
  -- `Rq'_* ≅ Rψ_* ⋙ Rq_* ⋙ R(φ₂⁻¹)_*`
  let s₂ : push q' ≅ (push ψ.hom ⋙ push q) ⋙ push φ₂.inv :=
    eqToIso (congrArg (fun f ↦ push f) hq') ≪≫
      (BaseChange.pullPushData B S hS).pushComp (ψ.hom ≫ q) φ₂.inv ≪≫
        isoWhiskerRight ((BaseChange.pullPushData B S hS).pushComp ψ.hom q) (push φ₂.inv)
  -- `Lψ^* ⋙ Rψ_* ≅ 𝟭`
  let u : pull ψ.hom ⋙ push ψ.hom ≅ 𝟭 (D B S hS W) :=
    isoWhiskerLeft (pull ψ.hom) (pushIsoPull ψ) ≪≫ (pullEquivalence ψ).unitIso.symm
  -- `Lψ^* ⋙ Rq'_* ≅ Rq_* ⋙ Lφ₂^*`
  let s₃ : pull ψ.hom ⋙ push q' ≅ push q ⋙ pull φ₂.hom :=
    isoWhiskerLeft (pull ψ.hom) s₂ ≪≫
      (Iso.refl _ : pull ψ.hom ⋙ (push ψ.hom ⋙ push q) ⋙ push φ₂.inv ≅
        (pull ψ.hom ⋙ push ψ.hom) ⋙ push q ⋙ push φ₂.inv) ≪≫
      isoWhiskerRight u (push q ⋙ push φ₂.inv) ≪≫ Functor.leftUnitor _ ≪≫
      isoWhiskerLeft (push q) (pushIsoPull φ₂.symm)
  exact
    (isoWhiskerRight s₁ ((tensor W').flip.obj K' ⋙ push q') :
      pull p' ⋙ (tensor W').flip.obj K' ⋙ push q' ≅
        (pull φ₁.inv ⋙ pull p ⋙ pull ψ.hom) ⋙ (tensor W').flip.obj K' ⋙ push q') ≪≫
    (isoWhiskerLeft (pull φ₁.inv ⋙ pull p)
        (isoWhiskerRight (pullTensorFlipIso ψ.hom K K' κ) (push q')) :
      (pull φ₁.inv ⋙ pull p) ⋙ (pull ψ.hom ⋙ (tensor W').flip.obj K') ⋙ push q' ≅
        (pull φ₁.inv ⋙ pull p) ⋙ ((tensor W).flip.obj K ⋙ pull ψ.hom) ⋙ push q') ≪≫
    (isoWhiskerLeft (pull φ₁.inv ⋙ pull p ⋙ (tensor W).flip.obj K) s₃ :
      (pull φ₁.inv ⋙ pull p ⋙ (tensor W).flip.obj K) ⋙ pull ψ.hom ⋙ push q' ≅
        (pull φ₁.inv ⋙ pull p ⋙ (tensor W).flip.obj K) ⋙ push q ⋙ pull φ₂.hom)

/-- **"Fully faithful (an equivalence) on a subcategory" is invariant under isomorphisms of
spans**: in the situation of `spanTransformIso`, for a family `P` of full subcategories of the
`D(𝒪_X)` stable under isomorphisms and under `Le^*` for isomorphisms `e` (e.g. `D_qc`, `D^b_coh`),
if `Φ_K` restricts to a fully faithful functor (resp. an equivalence) `P(A₁) → P(A₂)`, then
`Φ'_{K'}` restricts to one `P(A₁') → P(A₂')`. -/
theorem fFOrEquivOn_spanTransform_of_iso (equiv : Bool)
    (P : ∀ X : AlgebraicSpaces B S hS, ObjectProperty (D B S hS X))
    (hPiso : ∀ X, (P X).IsClosedUnderIsomorphisms)
    (hP : ∀ {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y) (E : D B S hS Y), P Y E →
      P X ((pull e.hom).obj E))
    (p : W ⟶ A₁) (q : W ⟶ A₂) (K : D B S hS W) (p' : W' ⟶ A₁') (q' : W' ⟶ A₂')
    (K' : D B S hS W') (φ₁ : A₁' ≅ A₁) (φ₂ : A₂' ≅ A₂) (ψ : W' ≅ W)
    (hp : p' ≫ φ₁.hom = ψ.hom ≫ p) (hq : q' ≫ φ₂.hom = ψ.hom ≫ q)
    (κ : K' ≅ (pull ψ.hom).obj K)
    (h : FFOrEquivOn equiv (P A₁) (P A₂) (spanTransform p q K)) :
    FFOrEquivOn equiv (P A₁') (P A₂') (spanTransform p' q' K') := by
  have := hPiso A₂'
  exact fFOrEquivOn_conj equiv (pull φ₁.inv) (pull φ₂.hom)
    (spanTransformIso p q K p' q' K' φ₁ φ₂ ψ hp hq κ) (fun X hX ↦ hP φ₁.symm X hX)
    (fun X hX ↦ ⟨_, hP φ₁ X hX, ⟨(pullInvPullIso φ₁ X).symm⟩⟩) (fun Y hY ↦ hP φ₂ Y hY)
    (fun Y' hY' ↦ ⟨_, hP φ₂.symm Y' hY', ⟨(pullPullInvIso φ₂ Y').symm⟩⟩) h

/-- **Invariance under isomorphisms of spans**, both directions
(`fFOrEquivOn_spanTransform_of_iso` for the span isomorphism and its inverse). -/
theorem fFOrEquivOn_spanTransform_iff (equiv : Bool)
    (P : ∀ X : AlgebraicSpaces B S hS, ObjectProperty (D B S hS X))
    (hPiso : ∀ X, (P X).IsClosedUnderIsomorphisms)
    (hP : ∀ {X Y : AlgebraicSpaces B S hS} (e : X ≅ Y) (E : D B S hS Y), P Y E →
      P X ((pull e.hom).obj E))
    (p : W ⟶ A₁) (q : W ⟶ A₂) (K : D B S hS W) (p' : W' ⟶ A₁') (q' : W' ⟶ A₂')
    (K' : D B S hS W') (φ₁ : A₁' ≅ A₁) (φ₂ : A₂' ≅ A₂) (ψ : W' ≅ W)
    (hp : p' ≫ φ₁.hom = ψ.hom ≫ p) (hq : q' ≫ φ₂.hom = ψ.hom ≫ q)
    (κ : K' ≅ (pull ψ.hom).obj K) :
    FFOrEquivOn equiv (P A₁') (P A₂') (spanTransform p' q' K') ↔
      FFOrEquivOn equiv (P A₁) (P A₂) (spanTransform p q K) :=
  ⟨fFOrEquivOn_spanTransform_of_iso equiv P hPiso hP p' q' K' p q K φ₁.symm φ₂.symm ψ.symm
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hp,
        Iso.inv_hom_id_assoc])
      (by rw [Iso.symm_hom, Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, hq,
        Iso.inv_hom_id_assoc])
      ((pullInvPullIso ψ K).symm ≪≫ (pull ψ.inv).mapIso κ.symm),
    fFOrEquivOn_spanTransform_of_iso equiv P hPiso hP p q K p' q' K' φ₁ φ₂ ψ hp hq κ⟩

end Span

end DCAG.Openness
