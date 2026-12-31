/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeAdjointKernel.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeRelativeDual
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.CubeComposition
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.StacksComparison

/-!
# Adjoints of integral transforms of schemes

Let $f_1 \colon Y_1 \to S$ and $f_2 \colon Y_2 \to S$ be proper morphisms of schemes with $S$
Noetherian, with projections $p_1$ and $p_2$ of $Y_1 \times_S Y_2$, and let $E$ be a bounded complex
with coherent cohomology on $Y_1 \times_S Y_2$.

## Main definitions

* `DCAG.IntegralTransform.spanQc`: the functor
  $M \mapsto \mathbf{R}q_*(\mathbf{L}p^*M \otimes^{\mathbf{L}} K)$ of a span of schemes.

## Main results

* `DCAG.IntegralTransform.nonempty_adjunction_relativeDual_snd`: the right adjoint.
* `DCAG.IntegralTransform.nonempty_adjunction_relativeDual_fst`: the left adjoint.
* `DCAG.IntegralTransform.isRelativelyPerfectOver_of_isEquivalenceOn`: the kernel of an
  equivalence is relatively perfect over both factors.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier--Mukai theory for algebraic spaces*.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver
open DCAG.CategoricalPreliminaries DCAG.Equivalence DCAG.Openness
open DCAG.AlgebraicGeometry.ProperSupportCoherent
  (isPseudoCoherent_of_derivedCategoryBBounded_isCoherent)

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.Duality DCAG.RelativelyPerfect
open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000]
  DCAG.SheafOfModules.Small.isGrothendieckAbelian_sheafOfModules

/-- The functor $M \mapsto \mathbf{R}q_*(\mathbf{L}p^*M \otimes^{\mathbf{L}} K)$ on the complexes
with quasi-coherent cohomology, for morphisms of schemes $p \colon W \to X$ and $q \colon W \to Y$
with $q$ quasi-compact and quasi-separated ([Stacks, Tag 08DZ]). -/
def spanQc {W X Y : Scheme.{u}} (p : W ⟶ X) (q : W ⟶ Y) [QuasiCompact q] [QuasiSeparated q]
    (K : DerivedCategory W.Modules) (hK : DCAG.Duality.derivedQuasiCoherent W K) :
    DCAG.Duality.quasiCoherentDerivedCategory X ⥤ DCAG.Duality.quasiCoherentDerivedCategory Y :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback p.toLRSHom.toShHom ⋙
    (DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
      W.toRingedSpace.sheaf).flip.obj K ⋙
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward q.toLRSHom.toShHom)
    fun M ↦ isQuasicoherent_derivedPushforward q
      ⟨_, isQCohAll_dtenR (isQCohAll_dpull p M.property) hK⟩

section Site

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Relative perfectness of a complex on a scheme and of the corresponding complex on a space
isomorphic to the represented one ([GVLMRP25, Proposition 3.1]). -/
theorem isRelativelyPerfect_pull_schemeAssociated_iff {W T : BigFppfOver B S hS}
    [QuasiSeparatedSpace ((toScheme B S hS).obj T)] (q : W ⟶ T) {V : AlgebraicSpaces B S hS}
    (e : V ≅ schemeSpace W) {r : V ⟶ schemeSpace T} (hr : e.hom ≫ schemeSpaceMap q = r)
    {E : DerivedCategory ((toScheme B S hS).obj W).Modules}
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj W) E) :
    IsRelativelyPerfect r ((pull e.hom).obj ((schemeAssociated W).obj E)) ↔
      IsRelativelyPerfectOver ((toScheme B S hS).map q) E := by
  have h₁ : IsRelativelyPerfect (schemeSpaceMap q) ((schemeAssociated W).obj E) ↔
      IsRelativelyPerfectOver ((toScheme B S hS).map q) E := by
    let i := (representedZariskiDerivedPullbackIsoAssociatedModule W).app E
    refine Iff.trans ⟨fun h ↦ isRelativelyPerfect_of_iso i.symm h, fun h ↦
      isRelativelyPerfect_of_iso i h⟩ ((isRelativelyPerfect_representedSpaceMap_iff q hE).trans ?_)
    exact ((relativePerfectness_tfae ((toScheme B S hS).map q) hE).out 1 3).symm.trans
      (and_iff_right hE).symm
  refine Iff.trans ⟨fun h ↦ ?_, fun h ↦ ?_⟩ h₁
  · exact isRelativelyPerfect_of_iso (pullPullInvIso e.symm _)
      (isRelativelyPerfect_pull_of_isoSquare r _ e.symm (Iso.refl _) (by simp [← hr]) h)
  · exact isRelativelyPerfect_pull_of_isoSquare _ _ e (Iso.refl _) (by simp [hr]) h

/-- The complex on a space isomorphic to a represented one which corresponds to a complex with
quasi-coherent cohomology on the scheme. -/
def pullAssociatedIso {W : BigFppfOver B S hS} {V : AlgebraicSpaces B S hS} (e : V ⟶ schemeSpace W)
    {E : DerivedCategory ((toScheme B S hS).obj W).Modules}
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj W) E) :
    ((pullQc e).obj ((associatedQc W).functor.obj ⟨E, hE⟩)).obj ≅
      (pull e).obj ((schemeAssociated W).obj E) :=
  (pull e).mapIso ((representedQuasicoherentEquivalenceFunctorCompιIso W).app ⟨E, hE⟩)

/-- The functor of a span of schemes, transported to the represented spaces, lifts the integral
transform of every isomorphic span of spaces. -/
def associatedSpanQcIso {W T₁ T₂ : BigFppfOver B S hS} (p : W ⟶ T₁) (q : W ⟶ T₂)
    [QuasiCompact ((toScheme B S hS).map q)] [QuasiSeparated ((toScheme B S hS).map q)]
    {V : AlgebraicSpaces B S hS} (e : V ⟶ schemeSpace W) [IsIso e]
    {r : V ⟶ schemeSpace T₁} {t : V ⟶ schemeSpace T₂} (hr : e ≫ schemeSpaceMap p = r)
    (ht : e ≫ schemeSpaceMap q = t) {K : DerivedCategory ((toScheme B S hS).obj W).Modules}
    (hK : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj W) K) {K' : D B S hS V}
    (k : K' ≅ (pull e).obj ((schemeAssociated W).obj K)) :
    ((associatedQc T₁).inverse ⋙
        spanQc ((toScheme B S hS).map p) ((toScheme B S hS).map q) K hK ⋙
        (associatedQc T₂).functor) ⋙ (Dqc (schemeSpace T₂)).ι ≅
      (Dqc (schemeSpace T₁)).ι ⋙ spanTransform r t K' :=
  (Functor.isoWhiskerLeft ((associatedQc T₁).inverse ⋙ spanQc ((toScheme B S hS).map p)
      ((toScheme B S hS).map q) K hK) (representedQuasicoherentEquivalenceFunctorCompιIso T₂) :) ≪≫
    (Functor.isoWhiskerLeft (associatedQc T₁).inverse
      (representedDerivedAssociatedModuleSpanIso p q K hK ≪≫
        Functor.isoWhiskerRight (representedQuasicoherentEquivalenceFunctorCompιIso T₁).symm
          (spanTransform (schemeSpaceMap p) (schemeSpaceMap q) ((schemeAssociated W).obj K))) :) ≪≫
    (Functor.isoWhiskerRight (associatedQc T₁).counitIso ((Dqc (schemeSpace T₁)).ι ⋙
      spanTransform (schemeSpaceMap p) (schemeSpaceMap q) ((schemeAssociated W).obj K)) :) ≪≫
    (Functor.isoWhiskerLeft (Dqc (schemeSpace T₁)).ι ((spanTransformPullIso e (schemeSpaceMap p)
        (schemeSpaceMap q) ((schemeAssociated W).obj K)).symm ≪≫ eqToIso (by subst hr ht; rfl) ≪≫
        Functor.isoWhiskerLeft (pull r)
          (Functor.isoWhiskerRight ((tensor V).flip.mapIso k.symm) (push t))) :)

/-- An adjunction between the transports of two functors along equivalences gives an adjunction
between the functors. -/
theorem nonempty_adjunction_of_transport {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] (a : C ≌ C') (b : D ≌ D') {F : C ⥤ D} {G : D ⥤ C}
    (adj : a.inverse ⋙ F ⋙ b.functor ⊣ b.inverse ⋙ G ⋙ a.functor) : Nonempty (F ⊣ G) :=
  ⟨adj.restrictFullyFaithful a.fullyFaithfulFunctor b.fullyFaithfulFunctor
    (Functor.isoWhiskerRight a.unitIso.symm (F ⋙ b.functor))
    (Functor.isoWhiskerRight b.unitIso.symm (G ⋙ a.functor))⟩

variable {T₁ T₂ P : BigFppfOver B S hS} (f : T₁ ⟶ P) (g : T₂ ⟶ P)

/-- The inverse of `schemeSpaceFibreProductIso` is compatible with the first projections. -/
theorem schemeSpaceFibreProductIso_inv_fst :
    (schemeSpaceFibreProductIso f g).symm.hom ≫ schemeSpaceMap (fibreProductFst f g) =
      pullback.fst _ _ :=
  (Iso.inv_comp_eq _).2 (IsPullback.isoPullback_hom_fst _).symm

/-- The inverse of `schemeSpaceFibreProductIso` is compatible with the second projections. -/
theorem schemeSpaceFibreProductIso_inv_snd :
    (schemeSpaceFibreProductIso f g).symm.hom ≫ schemeSpaceMap (fibreProductSnd f g) =
      pullback.snd _ _ :=
  (Iso.inv_comp_eq _).2 (IsPullback.isoPullback_hom_snd _).symm

variable [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj P)]
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₁)]
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₂)]
  [hN : AlgebraicGeometry.IsNoetherian
    (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g))]
  [h₁ : AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
  [h₂ : AlgebraicGeometry.IsProper ((toScheme B S hS).map g)]
  (E : DerivedCategory (pullback ((toScheme B S hS).map f) ((toScheme B S hS).map g)).Modules)
  (hE : boundedCoherentDerived _ E)

include hN h₁ h₂ in
/-- `nonempty_adjunction_relativeDual_snd` for schemes of a big fppf site. -/
theorem nonempty_adjunction_relativeDual_snd_site
    (hrel : IsRelativelyPerfectOver
      (pullback.snd ((toScheme B S hS).map f) ((toScheme B S hS).map g)) E) :
    boundedCoherentDerived _ ((pullback.snd ((toScheme B S hS).map f)
            ((toScheme B S hS).map g)).relativeDual E) ∧
      ∀ hr, Nonempty (spanQc (pullback.fst ((toScheme B S hS).map f) ((toScheme B S hS).map g))
          (pullback.snd _ _) E (boundedCoherentDerived_le_isQuasicoherent _ E hE) ⊣
        spanQc (pullback.snd ((toScheme B S hS).map f) ((toScheme B S hS).map g))
          (pullback.fst _ _) ((pullback.snd ((toScheme B S hS).map f)
            ((toScheme B S hS).map g)).relativeDual E) hr) := by
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj (BigFppfOver.fibreProduct f g)) := hN
  have hEq := boundedCoherentDerived_le_isQuasicoherent _ E hE
  have hEpc := isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE
  let e := (schemeSpaceFibreProductIso f g).symm
  have hr₁ := schemeSpaceFibreProductIso_inv_fst f g
  have hr₂ := schemeSpaceFibreProductIso_inv_snd f g
  have hP := isNoetherian_yoneda_of_isNoetherian P
  have hf : IsProperHom (schemeSpaceMap f) := (Space.isProper_yoneda_map_iff B S hS f).2 h₁
  have hg : IsProperHom (schemeSpaceMap g) := (Space.isProper_yoneda_map_iff B S hS g).2 h₂
  have hY := isNoetherianSpace_of_isProperHom _ hP hg
  have hW := isNoetherianSpace_of_isProperHom (pullback.snd (schemeSpaceMap f) (schemeSpaceMap g))
    hY (isProperHom_snd hf)
  let K := (pullQc e.hom).obj ((associatedQc (BigFppfOver.fibreProduct f g)).functor.obj ⟨E, hEq⟩)
  let k : K.obj ≅ schemeKernel f g E := pullAssociatedIso e.hom hEq
  have hK := (DbCoh _).prop_of_iso k.symm ((dbCoh_schemeKernel_iff f g E hEq).2 hE)
  have hKrel := isRelativelyPerfect_of_iso k.symm
    ((isRelativelyPerfect_pull_schemeAssociated_iff (fibreProductSnd f g) e hr₂ hEq).2 hrel)
  have hp := isQcqsHom_of_qcqs (pullback.snd (schemeSpaceMap f) (schemeSpaceMap g))
    hW.1 hW.2.1 hY.2.1
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  obtain ⟨i⟩ := nonempty_pullQc_associatedQc_relativeDual_iso e.hom (fibreProductSnd f g) hEq
    hEpc hr₂ hp adjZ
  have hd := (pullback.snd ((toScheme B S hS).map f)
    ((toScheme B S hS).map g)).derivedQuasiCoherent_relativeDual hEpc
  obtain ⟨h, hD⟩ := exists_adjunction_rightAdjointKernel _ _ hP hf hg K hK.2 hKrel hp adjZ
  let j := (Dqc _).ι.mapIso i.symm ≪≫ pullAssociatedIso e.hom hd
  refine ⟨(dbCoh_schemeKernel_iff f g _ hd).1 ((DbCoh _).prop_of_iso j hD), fun hr ↦ ?_⟩
  exact (h _ _ (associatedSpanQcIso (fibreProductFst f g) (fibreProductSnd f g) e.hom hr₁ hr₂ hEq k)
    (associatedSpanQcIso (fibreProductSnd f g) (fibreProductFst f g) e.hom hr₂ hr₁ hr j)).elim
      (nonempty_adjunction_of_transport _ _)

omit [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj T₂)] in
include hN h₁ h₂ in
/-- `nonempty_adjunction_relativeDual_fst` for schemes of a big fppf site. -/
theorem nonempty_adjunction_relativeDual_fst_site
    (hrel : IsRelativelyPerfectOver
      (pullback.fst ((toScheme B S hS).map f) ((toScheme B S hS).map g)) E) :
    boundedCoherentDerived _ ((pullback.fst ((toScheme B S hS).map f)
            ((toScheme B S hS).map g)).relativeDual E) ∧
      ∀ hr, Nonempty (spanQc (pullback.snd ((toScheme B S hS).map f) ((toScheme B S hS).map g))
          (pullback.fst _ _) ((pullback.fst ((toScheme B S hS).map f)
            ((toScheme B S hS).map g)).relativeDual E) hr ⊣
        spanQc (pullback.fst ((toScheme B S hS).map f) ((toScheme B S hS).map g))
          (pullback.snd _ _) E (boundedCoherentDerived_le_isQuasicoherent _ E hE)) := by
  have : AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj (BigFppfOver.fibreProduct f g)) := hN
  have hEq := boundedCoherentDerived_le_isQuasicoherent _ E hE
  have hEpc := isPseudoCoherent_of_derivedCategoryBBounded_isCoherent _ E hE
  let e := (schemeSpaceFibreProductIso f g).symm
  have hr₁ := schemeSpaceFibreProductIso_inv_fst f g
  have hr₂ := schemeSpaceFibreProductIso_inv_snd f g
  have hP := isNoetherian_yoneda_of_isNoetherian P
  have hf : IsProperHom (schemeSpaceMap f) := (Space.isProper_yoneda_map_iff B S hS f).2 h₁
  have hg : IsProperHom (schemeSpaceMap g) := (Space.isProper_yoneda_map_iff B S hS g).2 h₂
  have hY := isNoetherianSpace_of_isProperHom _ hP hf
  have hW := isNoetherianSpace_of_isProperHom (pullback.fst (schemeSpaceMap f) (schemeSpaceMap g))
    hY (isProperHom_fst hg)
  let K := (pullQc e.hom).obj ((associatedQc (BigFppfOver.fibreProduct f g)).functor.obj ⟨E, hEq⟩)
  let k : K.obj ≅ schemeKernel f g E := pullAssociatedIso e.hom hEq
  have hK := (DbCoh _).prop_of_iso k.symm ((dbCoh_schemeKernel_iff f g E hEq).2 hE)
  have hKrel := isRelativelyPerfect_of_iso k.symm
    ((isRelativelyPerfect_pull_schemeAssociated_iff (fibreProductFst f g) e hr₁ hEq).2 hrel)
  have hp := isQcqsHom_of_qcqs (pullback.fst (schemeSpaceMap f) (schemeSpaceMap g))
    hW.1 hW.2.1 hY.2.1
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  obtain ⟨i⟩ := nonempty_pullQc_associatedQc_relativeDual_iso e.hom (fibreProductFst f g) hEq
    hEpc hr₁ hp adjZ
  have hd := (pullback.fst ((toScheme B S hS).map f)
    ((toScheme B S hS).map g)).derivedQuasiCoherent_relativeDual hEpc
  obtain ⟨h, hD⟩ := exists_adjunction_leftAdjointKernel _ _ hP hf hg K hK.2 hKrel hp adjZ
  let j := (Dqc _).ι.mapIso i.symm ≪≫ pullAssociatedIso e.hom hd
  refine ⟨(dbCoh_schemeKernel_iff f g _ hd).1 ((DbCoh _).prop_of_iso j hD), fun hr ↦ ?_⟩
  exact (h _ _ (associatedSpanQcIso (fibreProductSnd f g) (fibreProductFst f g) e.hom hr₂ hr₁ hr j)
    (associatedSpanQcIso (fibreProductFst f g) (fibreProductSnd f g) e.hom hr₁ hr₂ hEq k)).elim
      (nonempty_adjunction_of_transport _ _)

include hN h₁ h₂ hE in
/-- `isRelativelyPerfectOver_of_isEquivalenceOn` for schemes of a big fppf site. -/
theorem isRelativelyPerfectOver_of_isEquivalenceOn_site
    (h : IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T₁))
      (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T₂))
      (fourierMukai ((toScheme B S hS).map f) ((toScheme B S hS).map g) E)) :
    IsRelativelyPerfectOver (pullback.fst ((toScheme B S hS).map f) ((toScheme B S hS).map g)) E ∧
      IsRelativelyPerfectOver
        (pullback.snd ((toScheme B S hS).map f) ((toScheme B S hS).map g)) E := by
  have hEq := boundedCoherentDerived_le_isQuasicoherent _ E hE
  obtain ⟨h₁', h₂'⟩ := Invariance.isRelPerfOver_of_isEquivalenceOn_dbCoh
    (isNoetherian_yoneda_of_isNoetherian P) ((Space.isProper_yoneda_map_iff B S hS f).2 h₁)
    ((Space.isProper_yoneda_map_iff B S hS g).2 h₂) ((dbCoh_schemeKernel_iff f g E hEq).2 hE)
    (Invariance.isEquivalenceOn_dbCoh_of_dqc (isNoetherian_yoneda_of_isNoetherian P)
      ((Space.isProper_yoneda_map_iff B S hS f).2 h₁)
      ((Space.isProper_yoneda_map_iff B S hS g).2 h₂)
      ((dbCoh_schemeKernel_iff f g E hEq).2 hE)
      ((isEquivalenceOn_dqc_transformOver_schemeKernel_iff f g E hEq).2 h))
  exact ⟨(isRelativelyPerfect_pull_schemeAssociated_iff (fibreProductFst f g) _
      (schemeSpaceFibreProductIso_inv_fst f g) hEq).1 h₁',
    (isRelativelyPerfect_pull_schemeAssociated_iff (fibreProductSnd f g) _
      (schemeSpaceFibreProductIso_inv_snd f g) hEq).1 h₂'⟩

end Site

/-- To prove a statement on two morphisms of schemes with the same target, it suffices to prove it
for the morphisms of a big fppf site which contains the three schemes. -/
theorem induction_on_site {motive : ∀ {S Y₁ Y₂ : Scheme.{u}}, (Y₁ ⟶ S) → (Y₂ ⟶ S) → Prop}
    (h : ∀ {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T₁ T₂ P : BigFppfOver B S hS}
      (f : T₁ ⟶ P) (g : T₂ ⟶ P), motive ((toScheme B S hS).map f) ((toScheme B S hS).map g))
    {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) : motive f₁ f₂ := by
  obtain ⟨B, hB⟩ := BigFppfSite.exists_containing.{u} {S, Y₁, Y₂}
  have hS : B.Contains S := hB _ (by simp)
  let P := siteObject B S hS hS (𝟙 S)
  let F₁ : siteObject B S hS (hB _ (by simp)) f₁ ⟶ P :=
    Over.homMk (ObjectProperty.homMk f₁) (ObjectProperty.hom_ext _ (Category.comp_id f₁))
  let F₂ : siteObject B S hS (hB _ (by simp)) f₂ ⟶ P :=
    Over.homMk (ObjectProperty.homMk f₂) (ObjectProperty.hom_ext _ (Category.comp_id f₂))
  exact h F₁ F₂

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
  [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₁]
  [AlgebraicGeometry.IsProper f₂] (E : DerivedCategory (pullback f₁ f₂).Modules)

/-- **The kernel of an equivalence is relatively perfect over both factors** ([GL26, Remark 2.7],
for the represented algebraic spaces). -/
theorem isRelativelyPerfectOver_of_isEquivalenceOn (hE : boundedCoherentDerived _ E)
    (h : IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent Y₁)
      (DCAG.Duality.derivedQuasiCoherent Y₂) (fourierMukai f₁ f₂ E)) :
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) E ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) E := by
  have key := induction_on_site.{u} (motive := fun {S Y₁ Y₂} f₁ f₂ ↦
    ∀ [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
    [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₁]
    [AlgebraicGeometry.IsProper f₂] (E : DerivedCategory (pullback f₁ f₂).Modules)
    (_ : boundedCoherentDerived _ E) (_ : IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent Y₁)
      (DCAG.Duality.derivedQuasiCoherent Y₂) (fourierMukai f₁ f₂ E)),
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) E ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) E) ?_ f₁ f₂
  · exact key E hE h
  · exact fun f g _ _ _ _ _ _ E hE h ↦ isRelativelyPerfectOver_of_isEquivalenceOn_site f g E hE h

/-- **The right adjoint of an integral transform of schemes.**  Let $E$ be bounded with coherent
cohomology on $Y_1 \times_S Y_2$ and relatively perfect over $Y_2$, and let
$D = \mathbf{R}\mathcal{H}om(E, p_2^\times\mathcal{O}_{Y_2})$.  Then $D$ is bounded with
coherent cohomology, and
$\Phi_E \dashv \mathbf{R}(p_1)_*(\mathbf{L}p_2^*(-) \otimes^{\mathbf{L}} D)$
on the complexes with quasi-coherent cohomology ([GL26, Proposition 9.3 (1)], for the
represented algebraic spaces). -/
theorem nonempty_adjunction_relativeDual_snd
    (hE : boundedCoherentDerived _ E)
    (hrel : IsRelativelyPerfectOver (pullback.snd f₁ f₂) E) :
    boundedCoherentDerived _ ((pullback.snd f₁ f₂).relativeDual E) ∧
      ∀ hr, Nonempty (spanQc (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) E
          (boundedCoherentDerived_le_isQuasicoherent _ E hE) ⊣
        spanQc (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
          ((pullback.snd f₁ f₂).relativeDual E) hr) := by
  revert E
  refine induction_on_site.{u} (motive := fun {S Y₁ Y₂} f₁ f₂ ↦
    ∀ [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
    [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₁]
    [AlgebraicGeometry.IsProper f₂] (E : DerivedCategory (pullback f₁ f₂).Modules)
    (hE : boundedCoherentDerived _ E) (_ : IsRelativelyPerfectOver (pullback.snd f₁ f₂) E),
    boundedCoherentDerived _ ((pullback.snd f₁ f₂).relativeDual E) ∧
      ∀ hr, Nonempty (spanQc (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) E
          (boundedCoherentDerived_le_isQuasicoherent _ E hE) ⊣
        spanQc (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
          ((pullback.snd f₁ f₂).relativeDual E) hr)) ?_ f₁ f₂
  intro B S hS T₁ T₂ P f g _ _ _ _ _ _ E hE h
  exact nonempty_adjunction_relativeDual_snd_site f g E hE h

/-- **The left adjoint of an integral transform of schemes.**  Let $E$ be bounded with coherent
cohomology on $Y_1 \times_S Y_2$ and relatively perfect over $Y_1$, and let
$D = \mathbf{R}\mathcal{H}om(E, p_1^\times\mathcal{O}_{Y_1})$.  Then $D$ is bounded with
coherent cohomology, and
$\mathbf{R}(p_1)_*(\mathbf{L}p_2^*(-) \otimes^{\mathbf{L}} D) \dashv \Phi_E$
on the complexes with quasi-coherent cohomology ([GL26, Lemma 9.5], for the represented algebraic
spaces). -/
theorem nonempty_adjunction_relativeDual_fst
    (hE : boundedCoherentDerived _ E)
    (hrel : IsRelativelyPerfectOver (pullback.fst f₁ f₂) E) :
    boundedCoherentDerived _ ((pullback.fst f₁ f₂).relativeDual E) ∧
      ∀ hr, Nonempty (spanQc (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
          ((pullback.fst f₁ f₂).relativeDual E) hr ⊣
        spanQc (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) E
          (boundedCoherentDerived_le_isQuasicoherent _ E hE)) := by
  revert E
  refine induction_on_site.{u} (motive := fun {S Y₁ Y₂} f₁ f₂ ↦
    ∀ [AlgebraicGeometry.IsNoetherian S]
    [AlgebraicGeometry.IsNoetherian Y₁] [AlgebraicGeometry.IsNoetherian Y₂]
    [AlgebraicGeometry.IsNoetherian (pullback f₁ f₂)] [AlgebraicGeometry.IsProper f₁]
    [AlgebraicGeometry.IsProper f₂] (E : DerivedCategory (pullback f₁ f₂).Modules)
    (hE : boundedCoherentDerived _ E) (_ : IsRelativelyPerfectOver (pullback.fst f₁ f₂) E),
    boundedCoherentDerived _ ((pullback.fst f₁ f₂).relativeDual E) ∧
      ∀ hr, Nonempty (spanQc (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
          ((pullback.fst f₁ f₂).relativeDual E) hr ⊣
        spanQc (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) E
          (boundedCoherentDerived_le_isQuasicoherent _ E hE))) ?_ f₁ f₂
  intro B S hS T₁ T₂ P f g _ _ _ _ _ _ E hE h
  exact nonempty_adjunction_relativeDual_fst_site f g E hE h

end DCAG.IntegralTransform
