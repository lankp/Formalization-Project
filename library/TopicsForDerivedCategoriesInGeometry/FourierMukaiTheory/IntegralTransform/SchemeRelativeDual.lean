/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedModuleSingle
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.AdjointKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeQuasiCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Transport

/-!
# The relative dual on the Zariski and on the étale site

Let $q \colon W \to T$ be a morphism of quasi-compact and quasi-separated schemes and $E$ a
pseudo-coherent complex with quasi-coherent cohomology on $W$.  The complex
$\mathbf{R}\mathcal{H}om(E, q^\times\mathcal{O}_T)$, formed on the Zariski sites, corresponds to the
same complex for the represented algebraic spaces, formed on the small étale sites.  Both represent
the functor $M \mapsto \operatorname{Hom}(\mathbf{R}q_*(M \otimes^{\mathbf{L}} E), \mathcal{O}_T)$,
and the equivalence between the complexes with quasi-coherent cohomology on the two sites
([Stacks, Tag 071Q]) is compatible with derived tensor products and derived
direct images.

## Main results

* `DCAG.IntegralTransform.nonempty_pullQc_associatedQc_relativeDual_iso`: the comparison.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 071Q, 08J8, 0A9E.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000]
  DCAG.SheafOfModules.Small.isGrothendieckAbelian_sheafOfModules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W T : BigFppfOver B S hS}

/-- The equivalence $D_{\operatorname{qc}}(T) \simeq D_{\operatorname{qc}}(h_T)$ between the
complexes with quasi-coherent cohomology on a scheme $T$ and on the algebraic space it represents
([Stacks, Tag 071Q]). -/
abbrev associatedQc (T : BigFppfOver B S hS) :
    DCAG.Duality.quasiCoherentDerivedCategory ((toScheme B S hS).obj T) ≌
      (Dqc (schemeSpace T)).FullSubcategory :=
  representedQuasicoherentDerivedEquivalence B S hS T

/-- The equivalence `associatedQc` maps the structure sheaf to the structure sheaf. -/
def associatedQcStructureSheafIso (T : BigFppfOver B S hS) :
    (associatedQc T).functor.obj ((toScheme B S hS).obj T).structureSheafQc ≅
      structureQcObj (schemeSpace T) :=
  ObjectProperty.isoMk _
    ((representedQuasicoherentEquivalenceFunctorCompιIso T).app _ ≪≫
      ((representedAssociatedModule B S hS T (isAlgebraicSpace_yoneda B S hS T)
        ).mapDerivedCategorySingleFunctor 0).app _ ≪≫ representedModuleSingleUnitIso T)

section Space

variable {V W₀ T₀ : AlgebraicSpaces B S hS} (e : V ⟶ W₀) [IsIso e] (q : W₀ ⟶ T₀)

/-- For an isomorphism $e$, the functor
$M \mapsto \mathbf{R}(qe)_*(\mathbf{L}e^*M \otimes^{\mathbf{L}} \mathbf{L}e^*K)$ is
$M \mapsto \mathbf{R}q_*(M \otimes^{\mathbf{L}} K)$ ([Stacks, Tags 07A4, 0D6D]). -/
def pullTensorPushIso (K : D B S hS W₀) :
    pull e ⋙ (tensor V).flip.obj ((pull e).obj K) ⋙ push (e ≫ q) ≅
      (tensor W₀).flip.obj K ⋙ push q :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (pullTensorRightIso e K).symm _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((tensor W₀).flip.obj K)
      (Functor.isoWhiskerLeft (pull e) ((BaseChange.pullPseudofunctor B S hS).pushComp e q) ≪≫
        (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (pullPushIsoOfIsIso e) _ ≪≫
        Functor.leftUnitor _)

/-- The isomorphism `pullTensorPushIso` on the complexes with quasi-coherent cohomology. -/
def pullTensorPushQcIso (K : (Dqc W₀).FullSubcategory) (hq : IsQcqsHom q)
    (hq' : IsQcqsHom (e ≫ q)) :
    pullQc e ⋙ tensorQcRight ((pullQc e).obj K) ⋙ pushQc (e ≫ q) hq'.qc hq'.qs ≅
      tensorQcRight K ⋙ pushQc q hq.qc hq.qs :=
  ((Dqc T₀).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (Dqc W₀).ι (pullTensorPushIso e q K.obj))

include e in
/-- For an isomorphism $e$, the functor $\mathbf{L}e^*$ is an equivalence on the complexes with
quasi-coherent cohomology. -/
theorem isEquivalence_pullQc : (pullQc e).IsEquivalence where
  faithful := ⟨fun h ↦ (Dqc W₀).ι.map_injective <|
    (pullEquivOfIsIso e).functor.map_injective (congrArg (Dqc V).ι.map h)⟩
  full := ⟨fun f ↦ ⟨ObjectProperty.homMk ((pullEquivOfIsIso e).functor.preimage f.hom),
    ObjectProperty.hom_ext _ ((pullEquivOfIsIso e).functor.map_preimage f.hom)⟩⟩
  essSurj := ⟨fun N ↦ ⟨(pullQc (inv e)).obj N,
    ⟨ObjectProperty.isoMk _ ((pullEquivOfIsIso e).counitIso.app N.obj)⟩⟩⟩

end Space

variable {V : AlgebraicSpaces B S hS} (e : V ⟶ schemeSpace W) [IsIso e] (q : W ⟶ T)
  [CompactSpace ((toScheme B S hS).obj W)] [QuasiSeparatedSpace ((toScheme B S hS).obj W)]
  [CompactSpace ((toScheme B S hS).obj T)] [QuasiSeparatedSpace ((toScheme B S hS).obj T)]

section Transform

variable {E : DerivedCategory ((toScheme B S hS).obj W).Modules}
  (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj W) E)

/-- The functor $M \mapsto M \otimes^{\mathbf{L}} E$ on the Zariski and on the étale site. -/
def tensorQcAssociatedIso :
    Scheme.tensorRightQc hE ⋙ (associatedQc W).functor ≅
      (associatedQc W).functor ⋙ tensorQcRight ((associatedQc W).functor.obj ⟨E, hE⟩) :=
  ((Dqc (schemeSpace W)).fullyFaithfulι.whiskeringRight _).preimageIso
    ((Functor.isoWhiskerLeft (Scheme.tensorRightQc hE)
        (representedQuasicoherentEquivalenceFunctorCompιIso W) :) ≪≫
      (Functor.isoWhiskerLeft (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj W)).ι
        (representedDerivedAssociatedModuleTensorIso W E ≪≫
        Functor.isoWhiskerLeft (schemeAssociated W) ((tensor (schemeSpace W)).flip.mapIso
          ((representedQuasicoherentEquivalenceFunctorCompιIso W).app ⟨E, hE⟩)).symm) :) ≪≫
      (Functor.isoWhiskerRight (representedQuasicoherentEquivalenceFunctorCompιIso W).symm
        ((tensor (schemeSpace W)).flip.obj ((associatedQc W).functor.obj ⟨E, hE⟩).obj) :))

/-- The functor $\mathbf{R}q_*$ on the Zariski and on the étale sites. -/
def pushforwardQcAssociatedIso (hq : IsQcqsHom (schemeSpaceMap q)) :
    ((toScheme B S hS).map q).derivedPushforwardQc ⋙ (associatedQc T).functor ≅
      (associatedQc W).functor ⋙ pushQc (schemeSpaceMap q) hq.qc hq.qs :=
  ((Dqc (schemeSpace T)).fullyFaithfulι.whiskeringRight _).preimageIso
    ((Functor.isoWhiskerLeft ((toScheme B S hS).map q).derivedPushforwardQc
        (representedQuasicoherentEquivalenceFunctorCompιIso T) :) ≪≫
      (representedDerivedAssociatedModulePushforwardIso q :) ≪≫
      (Functor.isoWhiskerRight (representedQuasicoherentEquivalenceFunctorCompιIso W).symm
        (push (schemeSpaceMap q)) :))

/-- The functor $M \mapsto \mathbf{R}q_*(M \otimes^{\mathbf{L}} E)$ on the Zariski and on the
étale sites. -/
def tensorPushforwardQcIso (hq : IsQcqsHom (schemeSpaceMap q))
    (hq' : IsQcqsHom (e ≫ schemeSpaceMap q)) :
    ((toScheme B S hS).map q).tensorPushforwardQc hE ⋙ (associatedQc T).functor ≅
      ((associatedQc W).functor ⋙ pullQc e) ⋙
        tensorQcRight ((pullQc e).obj ((associatedQc W).functor.obj ⟨E, hE⟩)) ⋙
          pushQc (e ≫ schemeSpaceMap q) hq'.qc hq'.qs :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (pushforwardQcAssociatedIso q hq) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tensorQcAssociatedIso hE) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (associatedQc W).functor
      (pullTensorPushQcIso e (schemeSpaceMap q) _ hq hq').symm ≪≫ (Functor.associator _ _ _).symm

end Transform

/-- **The relative duals on the Zariski and on the étale site correspond.**  Let
$q \colon W \to T$ be a morphism of quasi-compact and quasi-separated schemes, let $E$ be a
pseudo-coherent complex with quasi-coherent cohomology on $W$, and let $e \colon V \cong h_W$ be an
isomorphism of algebraic spaces and $r = h_q \circ e$.  The complex on $V$ corresponding to
$\mathbf{R}\mathcal{H}om(E, q^\times\mathcal{O}_T)$ is
$\mathbf{R}\mathcal{H}om(K, r^\times\mathcal{O}_{h_T})$, where $K$ corresponds to $E$. -/
theorem nonempty_pullQc_associatedQc_relativeDual_iso
    {E : DerivedCategory ((toScheme B S hS).obj W).Modules}
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj W) E)
    (hEpc : RingedSpace.IsPseudoCoherent (X := ((toScheme B S hS).obj W).toRingedSpace) E)
    {r : V ⟶ schemeSpace T} (hr : e ≫ schemeSpaceMap q = r) (hq : IsQcqsHom r)
    {Q : D B S hS V ⥤ (Dqc V).FullSubcategory} (adjV : (Dqc V).ι ⊣ Q) :
    Nonempty ((pullQc e).obj ((associatedQc W).functor.obj
        ⟨((toScheme B S hS).map q).relativeDual E,
          ((toScheme B S hS).map q).derivedQuasiCoherent_relativeDual hEpc⟩) ≅
      (qcHom adjV ((pullQc e).obj ((associatedQc W).functor.obj ⟨E, hE⟩))).obj
        ((upperTimes r hq).obj (structureQcObj (schemeSpace T)))) := by
  subst hr
  have : (pullQc e).IsEquivalence := isEquivalence_pullQc e
  have hs (U : BigFppfOver B S hS) [QuasiSeparatedSpace ((toScheme B S hS).obj U)] :
      IsQuasiSeparatedSpace (schemeSpace U) :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS U).2
      inferInstance
  have hq₀ : IsQcqsHom (schemeSpaceMap q) := isQcqsHom_of_qcqs _
    (isQuasiCompactSpace_yoneda_obj B S hS inferInstance) (hs W) (hs T)
  obtain ⟨i⟩ := (((toScheme B S hS).map q).relativeDualRepresentableBy hEpc
    hE).nonempty_iso_rightAdjoint_obj ((tensorQcRightQcHomAdj adjV _).comp (upperTimesAdj _ hq))
      ((associatedQc W).functor ⋙ pullQc e) (associatedQc T).fullyFaithfulFunctor
      (tensorPushforwardQcIso e q hE hq₀ hq)
  exact ⟨i ≪≫ (upperTimes _ hq ⋙ qcHom adjV _).mapIso (associatedQcStructureSheafIso T)⟩

end DCAG.IntegralTransform
