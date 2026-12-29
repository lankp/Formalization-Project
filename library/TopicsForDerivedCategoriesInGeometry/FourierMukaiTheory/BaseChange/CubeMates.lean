/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeComponents
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Ascent
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.UpperShriekPullbackPerfect

/-!
# The base change morphisms of integral transforms are mates

For a cube of algebraic spaces and a kernel `K` with quasi-coherent cohomology, let $\alpha$ and
$\beta$ be natural transformations between the integral transforms on $D_{\mathrm{qc}}$ whose
components are the composites `transformPullMap` and `transformPushMap` of [GL26, Lemmas 6.11 and
10.1].  Then $\beta$ is the right mate of $\alpha$ ([GL26, Lemma 10.2]), and the left mate of
$\alpha$ with respect to a pair of adjunctions between integral transforms is an isomorphism
([GL26, Proposition 10.5]).

## Main results

* `DCAG.BaseChange.exists_iso_app_eq_transformPullMap`,
  `DCAG.BaseChange.exists_iso_app_eq_transformPushMap`: the natural isomorphisms
  $\alpha^K$ and $\beta^K$ on $D_{\mathrm{qc}}$.
* `DCAG.BaseChange.mateEquiv_eq_of_app_eq`: $\beta$ is the right mate of $\alpha$.
* `DCAG.BaseChange.isIso_mateEquiv_symm_of_app_eq`: the left mate of $\alpha$ is an
  isomorphism.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (C : FMCube (AlgebraicSpaces B S hS)) (K : (Dqc C.Y₁₂).FullSubcategory)
  {hf : IsQuasiCompact B S hS C.f'₁.hom} {hf' : IsQuasiSeparated B S hS C.f'₁.hom}
  {hg : IsQuasiCompact B S hS C.g'₁.hom} {hg' : IsQuasiSeparated B S hS C.g'₁.hom}

/-- **The natural isomorphism $\alpha^K$ on $D_{\mathrm{qc}}$** ([GL26, Lemma 6.11]), with the
components `transformPullMap`, for `f'₁` flat, quasi-compact and quasi-separated. -/
theorem exists_iso_app_eq_transformPullMap (hfl : IsFlat B S hS C.f'₁.hom) :
    ∃ α : transform C.f'₂ C.f'₁ hf hf' K ⋙ pullQc C.t₂ ≅
        pullQc C.t₁ ⋙ transform C.g'₂ C.g'₁ hg hg' ((pullQc C.t').obj K),
      ∀ E, (α.hom.app E).hom =
        transformPullMap C.isPullback₁.w C.isPullback₂.w K.obj E.obj :=
  have hi (E : (Dqc C.Y₁).FullSubcategory) :=
    isIso_transformPullMap_of_isFlat C K.property hfl hf hf' E.property
  ⟨NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ (transformPullMap C.isPullback₁.w C.isPullback₂.w K.obj E.obj) (hi E)))
    fun g ↦ ObjectProperty.hom_ext _ (transformPullMap_naturality C K.obj g.hom), fun _ ↦ rfl⟩

/-- **The natural isomorphism $\beta^K$ on $D_{\mathrm{qc}}$** ([GL26, Lemma 10.1]), with the
components `transformPushMap`, for `f'₂` flat and `t₁`, `t₂`, `t'` quasi-compact and
quasi-separated. -/
theorem exists_iso_app_eq_transformPushMap (hfl : IsFlat B S hS C.f'₂.hom)
    (ht₁ : IsQuasiCompact B S hS C.t₁.hom) (ht₁' : IsQuasiSeparated B S hS C.t₁.hom)
    (ht₂ : IsQuasiCompact B S hS C.t₂.hom) (ht₂' : IsQuasiSeparated B S hS C.t₂.hom)
    (ht : IsQuasiCompact B S hS C.t'.hom) (ht' : IsQuasiSeparated B S hS C.t'.hom) :
    ∃ β : pushQc C.t₁ ht₁ ht₁' ⋙ transform C.f'₂ C.f'₁ hf hf' K ≅
        transform C.g'₂ C.g'₁ hg hg' ((pullQc C.t').obj K) ⋙
          pushQc C.t₂ ht₂ ht₂',
      ∀ E, (β.hom.app E).hom =
        transformPushMap C.isPullback₁.w C.isPullback₂.w K.obj E.obj :=
  have hi (E : (Dqc C.Y₁T).FullSubcategory) :=
    isIso_transformPushMap_of_isFlat C K.property hfl ht₁ ht₁' ht ht' E.property
  ⟨NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ (transformPushMap C.isPullback₁.w C.isPullback₂.w K.obj E.obj) (hi E)))
    fun g ↦ ObjectProperty.hom_ext _ (transformPushMap_naturality C K.obj g.hom), fun _ ↦ rfl⟩

/-- **$\beta^K$ is the right mate of $\alpha^K$** ([GL26, Lemma 10.2]): natural transformations on
$D_{\mathrm{qc}}$ with the components `transformPullMap` and `transformPushMap` are mates for
$\mathbf{L}t_i^* \dashv \mathbf{R}(t_i)_*$, the adjunctions with the counits of $D(\mathcal{O})$. -/
theorem mateEquiv_eq_of_app_eq
    {ht₁ : IsQuasiCompact B S hS C.t₁.hom} {ht₁' : IsQuasiSeparated B S hS C.t₁.hom}
    {ht₂ : IsQuasiCompact B S hS C.t₂.hom} {ht₂' : IsQuasiSeparated B S hS C.t₂.hom}
    {α : transform C.f'₂ C.f'₁ hf hf' K ⋙ pullQc C.t₂ ⟶
      pullQc C.t₁ ⋙ transform C.g'₂ C.g'₁ hg hg' ((pullQc C.t').obj K)}
    (hα : ∀ E, (α.app E).hom = transformPullMap C.isPullback₁.w C.isPullback₂.w K.obj E.obj)
    {β : pushQc C.t₁ ht₁ ht₁' ⋙ transform C.f'₂ C.f'₁ hf hf' K ⟶
      transform C.g'₂ C.g'₁ hg hg' ((pullQc C.t').obj K) ⋙ pushQc C.t₂ ht₂ ht₂'}
    (hβ : ∀ E, (β.app E).hom = transformPushMap C.isPullback₁.w C.isPullback₂.w K.obj E.obj)
    (adj₁ : pullQc C.t₁ ⊣ pushQc C.t₁ ht₁ ht₁')
    (hadj₁ : ∀ E, (adj₁.counit.app E).hom = (pullPushAdj C.t₁).counit.app E.obj)
    (adj₂ : pullQc C.t₂ ⊣ pushQc C.t₂ ht₂ ht₂')
    (hadj₂ : ∀ E, (adj₂.counit.app E).hom = (pullPushAdj C.t₂).counit.app E.obj) :
    mateEquiv adj₁ adj₂ α = β := by
  refine ((mate_eq_tfae _ _ _ _).out 1 2 rfl rfl).2 ((counitSquare_iff_app _ _ _ _).2 fun E ↦
    ObjectProperty.hom_ext _ ?_)
  exact (congrArg₂ (· ≫ ·) (hα _) (congrArg
      (spanTransform C.g'₂ C.g'₁ ((pull C.t').obj K.obj)).map (hadj₁ E))).trans
    ((transformPullMap_comp_counit C K.obj E.obj).trans
      (congrArg₂ (· ≫ ·) (congrArg (pull C.t₂).map (hβ E)) (hadj₂ _)).symm)

/-- **The left mate of $\alpha^K$ is an isomorphism** ([GL26, Proposition 10.5]): let `α` have the
components `transformPullMap` for the kernel `K`, and let `adj` and `adj'` be adjunctions with the
integral transforms of `K` and $\mathbf{L}(t')^*K$ as right adjoints.  If `f'₂` is flat and `t₁`,
`t₂`, `t'` are quasi-compact and quasi-separated, then the left mate of `α` is an isomorphism. -/
theorem isIso_mateEquiv_symm_of_app_eq (hfl : IsFlat B S hS C.f'₂.hom)
    (ht₁ : IsQuasiCompact B S hS C.t₁.hom) (ht₁' : IsQuasiSeparated B S hS C.t₁.hom)
    (ht₂ : IsQuasiCompact B S hS C.t₂.hom) (ht₂' : IsQuasiSeparated B S hS C.t₂.hom)
    (ht : IsQuasiCompact B S hS C.t'.hom) (ht' : IsQuasiSeparated B S hS C.t'.hom)
    {α : transform C.f'₂ C.f'₁ hf hf' K ⋙ pullQc C.t₂ ⟶
      pullQc C.t₁ ⋙ transform C.g'₂ C.g'₁ hg hg' ((pullQc C.t').obj K)}
    (hα : ∀ E, (α.app E).hom = transformPullMap C.isPullback₁.w C.isPullback₂.w K.obj E.obj)
    {Φ : (Dqc C.Y₂).FullSubcategory ⥤ (Dqc C.Y₁).FullSubcategory}
    {Φ' : (Dqc C.Y₂T).FullSubcategory ⥤ (Dqc C.Y₁T).FullSubcategory}
    (adj : Φ ⊣ transform C.f'₂ C.f'₁ hf hf' K)
    (adj' : Φ' ⊣ transform C.g'₂ C.g'₁ hg hg' ((pullQc C.t').obj K)) :
    IsIso ((mateEquiv adj adj').symm α) := by
  obtain ⟨β, hβ⟩ := exists_iso_app_eq_transformPushMap C K (hf := hf) (hf' := hf') (hg := hg)
    (hg' := hg') hfl ht₁ ht₁' ht₂ ht₂' ht ht'
  have h := mateEquiv_eq_of_app_eq C K hα hβ
    (RelativelyQuasiPerfect.pullQcPushQcAdj C.t₁ ht₁ ht₁')
    (RelativelyQuasiPerfect.pullQcPushQcAdj_counit_app_hom C.t₁ ht₁ ht₁')
    (RelativelyQuasiPerfect.pullQcPushQcAdj C.t₂ ht₂ ht₂')
    (RelativelyQuasiPerfect.pullQcPushQcAdj_counit_app_hom C.t₂ ht₂ ht₂')
  refine Equivalence.isIso_mateEquiv_symm_of_isIso adj adj'
    (RelativelyQuasiPerfect.pullQcPushQcAdj C.t₂ ht₂ ht₂')
      (RelativelyQuasiPerfect.pullQcPushQcAdj C.t₁ ht₁ ht₁') α ?_
  rw [h]
  infer_instance

end DCAG.BaseChange
