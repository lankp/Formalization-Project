/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/RestrictOpenDescended.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.DescentInvariantsOpenPullback
public import SchemeTheory.Descent.DescentInvariantsProjections
public import SchemeTheory.Descent.DescentInvariantsSpecSquare
public import SchemeTheory.Descent.IntersectionOpenImmersion
public import SchemeTheory.Descent.Scheme.DescendedScheme

/-!
# Descent of an invariant open

Let `f : X ⟶ S` be a surjective flat morphism of affine schemes, `D` a descent datum relative to `f`
whose scheme `V` is ind-quasi-affine over `X`, `E ⊆ V` an intersection of quasi-compact opens that
is preserved by the gluing isomorphism and `W ⊆ E` an invariant open. If the image of `W` in the
spectrum of the functions on `E` is the preimage of an open `W₀` of the spectrum of the invariant
functions, then `W₀` descends the restriction of `D` to `W`.

## Main definitions

* `AlgebraicGeometry.DescentDatum.descendedRestrictOpen`: the scheme `W₀` over `S`, as a scheme that
  descends the restriction of `D` to `W`.

## Main results

* `AlgebraicGeometry.DescentDatum.subsetΓSpecLift_opensι_legs`: the morphism from `W` to the
  spectrum of a ring of invariant functions is compatible with the gluing isomorphism.
* `AlgebraicGeometry.DescentDatum.isEffective_restrictOpen_descentInvariants`: the restriction of
  `D` to `W` is effective.

## References

* [Stacks Project, Tag 0API](https://stacks.math.columbia.edu/tag/0API)
* [Stacks Project, Tag 0APJ](https://stacks.math.columbia.edu/tag/0APJ)
* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace DescentDatum

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f) (E : Set D.over.left)
    (W : D.over.left.Opens) (hWinv : D.IsTransitionInvariant W)
    (hWE : (W : Set D.over.left) ⊆ E)

/-! ### The canonical embedding of `X ×_S W` -/

include hWE in
/-- For `W ⊆ E`, the morphism `X ×[S] W ⟶ X ×[S] V` has image in the preimage of `E`. -/
lemma univ_subset_preimage_homTargetMap :
    (Set.univ : Set ↥(pullback f ((D.restrictOpen W hWinv).over.hom ≫ f))) ⊆
      ⇑(homTargetMap (D.restrictOpenHom W hWinv)) ⁻¹'
        (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) := by
  intro z _
  have hz : (pullback.snd f (D.over.hom ≫ f))
        ((homTargetMap (D.restrictOpenHom W hWinv)) z) =
      W.ι ((pullback.snd f ((D.restrictOpen W hWinv).over.hom ≫ f)) z) := by
    rw [← Scheme.Hom.comp_apply, homTargetMap_comp_snd, restrictOpenHom_hom_left]
    exact Scheme.Hom.comp_apply _ _ _
  rw [Set.mem_preimage, Set.mem_preimage, hz]
  exact hWE ((pullback.snd f ((D.restrictOpen W hWinv).over.hom ≫ f)) z).2

variable (h₁ : (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.hom ⁻¹' (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E))
    (h₂ : (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) ⊆
      ⇑D.transitionPullbackIso.inv ⁻¹' (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E))

include hWE in
/-- The morphism from `X ×[S] W` to the spectrum of the functions on `X ×[S] E`, followed by the
spectrum of the restriction along `X ×[S] V ⟶ V`, is the projection to `W` followed by the
morphism from `W` to the spectrum of the functions on `E`. -/
@[reassoc]
lemma subsetΓSpecLift_homTargetMap_comp_sectionsRingOnSubsetMap_snd :
    subsetΓSpecLift (homTargetMap (D.restrictOpenHom W hWinv))
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)
          (univ_subset_preimage_homTargetMap D E W hWinv hWE) ≫
        Spec.map (Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _)) =
      pullback.snd f ((D.restrictOpen W hWinv).over.hom ≫ f) ≫
        subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE) := by
  have he : homTargetMap (D.restrictOpenHom W hWinv) ≫ pullback.snd f (D.over.hom ≫ f) =
      pullback.snd f ((D.restrictOpen W hWinv).over.hom ≫ f) ≫ W.ι :=
    (homTargetMap_comp_snd (D.restrictOpenHom W hWinv)).trans
      (congrArg (fun t ↦ pullback.snd f ((D.restrictOpen W hWinv).over.hom ≫ f) ≫ t)
        (restrictOpenHom_hom_left D W hWinv))
  have hc : (Set.univ : Set ↥(pullback f ((D.restrictOpen W hWinv).over.hom ≫ f))) ⊆
      (pullback.snd f ((D.restrictOpen W hWinv).over.hom ≫ f) ≫ W.ι).base ⁻¹' E :=
    univ_subset_preimage_comp _ W.ι (univ_subset_preimage_opensι E W hWE)
      (univ_subset_preimage_univ _)
  rw [subsetΓSpecLift_comp_specMap_sectionsRingOnSubsetMap]
  exact (subsetΓSpecLift_congr he E _ hc).trans
    (subsetΓSpecLift_comp_left _ W.ι E (univ_subset_preimage_opensι E W hWE) hc)

/-- The morphism `X ×[S] W ⟶ X ×[S] V ≅ V ×[S] X ⟶ V` is the composite
`X ×[S] W ≅ W ×[S] X ⟶ W ⟶ V`. -/
private lemma homTargetMap_comp_inv_comp_fst :
    homTargetMap (D.restrictOpenHom W hWinv) ≫
        D.transitionPullbackIso.inv ≫ pullback.fst (D.over.hom ≫ f) f =
      (D.restrictOpen W hWinv).transitionPullbackIso.inv ≫
        pullback.fst ((D.restrictOpen W hWinv).over.hom ≫ f) f ≫ W.ι := by
  have h : homTargetMap (D.restrictOpenHom W hWinv) ≫ D.transitionPullbackIso.inv =
      (D.restrictOpen W hWinv).transitionPullbackIso.inv ≫
        homSourceMap (D.restrictOpenHom W hWinv) := by
    rw [Iso.comp_inv_eq, Category.assoc,
      transitionPullbackIso_naturality (D.restrictOpenHom W hWinv), Iso.inv_hom_id_assoc]
  rw [← Category.assoc, h, Category.assoc, homSourceMap_comp_fst (D.restrictOpenHom W hWinv),
    restrictOpenHom_hom_left]

include hWE h₂ in
/-- The morphism from `X ×[S] W` to the spectrum of the functions on `X ×[S] E`, followed by the
spectrum of the restriction along `X ×[S] V ≅ V ×[S] X ⟶ V`, is the composite of
`X ×[S] W ≅ W ×[S] X ⟶ W` with the morphism from `W` to the spectrum of the functions on `E`. -/
@[reassoc]
lemma subsetΓSpecLift_homTargetMap_comp_legFst :
    subsetΓSpecLift (homTargetMap (D.restrictOpenHom W hWinv))
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E)
          (univ_subset_preimage_homTargetMap D E W hWinv hWE) ≫
        Spec.map (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
            (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
          (D.transitionSectionsIso E h₁ h₂).hom) =
      (D.restrictOpen W hWinv).transitionPullbackIso.inv ≫
        pullback.fst ((D.restrictOpen W hWinv).over.hom ≫ f) f ≫
          subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE) := by
  have hc2 : (Set.univ : Set ↥(pullback ((D.restrictOpen W hWinv).over.hom ≫ f) f)) ⊆
      (pullback.fst ((D.restrictOpen W hWinv).over.hom ≫ f) f ≫ W.ι).base ⁻¹' E :=
    univ_subset_preimage_comp _ W.ι (univ_subset_preimage_opensι E W hWE)
      (univ_subset_preimage_univ _)
  have hc1 : (Set.univ : Set ↥(pullback f ((D.restrictOpen W hWinv).over.hom ≫ f))) ⊆
      ((D.restrictOpen W hWinv).transitionPullbackIso.inv ≫
        pullback.fst ((D.restrictOpen W hWinv).over.hom ≫ f) f ≫ W.ι).base ⁻¹' E :=
    univ_subset_preimage_comp _ _ hc2 (univ_subset_preimage_univ _)
  rw [D.sectionsRingOnSubsetMap_comp_transitionSectionsIso_hom E h₁ h₂]
  refine (subsetΓSpecLift_comp_specMap_sectionsRingOnSubsetMap _ _ E _ h₂ _).trans ?_
  refine (subsetΓSpecLift_congr (homTargetMap_comp_inv_comp_fst D W hWinv) E _ hc1).trans
    ((subsetΓSpecLift_comp_left _ _ E hc2 hc1).trans ?_)
  exact congrArg (fun t ↦ (D.restrictOpen W hWinv).transitionPullbackIso.inv ≫ t)
    (subsetΓSpecLift_comp_left _ W.ι E (univ_subset_preimage_opensι E W hWE) hc2)

include hWE h₁ h₂ in
/-- Let `R₀ ⟶ Γ(E)` be a ring homomorphism whose composites with the two homomorphisms
`Γ(E) ⟶ Γ(X ×[S] E)` agree. Then the morphism `W ⟶ Spec R₀` is compatible with the gluing
isomorphism of the restriction of `D` to `W`. -/
theorem subsetΓSpecLift_opensι_legs {R₀ : CommRingCat.{u}}
    (ι₀ : R₀ ⟶ D.over.left.sectionsRingOnSubset E)
    (hcompat : ι₀ ≫ (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
            (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
          (D.transitionSectionsIso E h₁ h₂).hom) =
        ι₀ ≫ Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _)) :
    (D.restrictOpen W hWinv).transitionPullbackIso.hom ≫
        pullback.snd f ((D.restrictOpen W hWinv).over.hom ≫ f) ≫
          subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE) ≫ Spec.map ι₀ =
      pullback.fst ((D.restrictOpen W hWinv).over.hom ≫ f) f ≫
        subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE) ≫ Spec.map ι₀ := by
  have hmid : Spec.map (Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
          (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _)) ≫ Spec.map ι₀ =
      Spec.map (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
            (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
          (D.transitionSectionsIso E h₁ h₂).hom) ≫ Spec.map ι₀ := by
    rw [← Spec.map_comp, ← Spec.map_comp, hcompat]
  have h := ((subsetΓSpecLift_homTargetMap_comp_sectionsRingOnSubsetMap_snd_assoc D E W hWinv hWE
    (Spec.map ι₀)).symm.trans (_ ≫= hmid)).trans
      (subsetΓSpecLift_homTargetMap_comp_legFst_assoc D E W hWinv hWE h₁ h₂ (Spec.map ι₀))
  exact (_ ≫= h).trans (Iso.hom_inv_id_assoc _ _)

/-! ### The descended scheme -/

include hWE in
/-- The morphism from `W` to the spectrum of the functions on `E`, followed by the projection to
`X`, is the projection of `W` to `X`. -/
private lemma subsetΓSpecLift_opensι_comp_isoSpec_inv [IsAffine X]
    {a : Γ(X, ⊤) ⟶ D.over.left.sectionsRingOnSubset E}
    (ha : a = D.over.hom.appTop ≫ D.over.left.topToSubset E) :
    subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE) ≫ Spec.map a ≫ X.isoSpec.inv =
      (D.restrictOpen W hWinv).over.hom := by
  subst ha
  exact comp_specMap_appTop_isoSpec_inv_eq D.over.hom (D.over.left.topToSubset E) W
    (subsetΓSpecLift_comp_specMap_topToSubset W.ι E (univ_subset_preimage_opensι E W hWE))

variable [Algebra ↥Γ(S, ⊤) ↥Γ(X, ⊤)] [Algebra ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [Algebra ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [IsScalarTower ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)]
    [IsAffine S] [IsAffine X] [Flat f] [QuasiSeparatedSpace D.over.left]
    [IsIndQuasiAffineHom D.over.hom]
    {I : Type u} [Nonempty I] (U : I → D.over.left.Opens)
    (hU : ∀ i, IsCompact (U i : Set D.over.left)) (hE : E = ⋂ i, (U i : Set D.over.left))
    (C₀ : Type u) [CommRing C₀] [Algebra ↥Γ(S, ⊤) C₀]
    [Algebra C₀ ↥(D.over.left.sectionsRingOnSubset E)]
    [IsScalarTower ↥Γ(S, ⊤) C₀ ↥(D.over.left.sectionsRingOnSubset E)]

include hWE h₁ h₂ hU hE in
/-- Let `Γ(E)` be the base change to `Γ(X)` of a `Γ(S)`-algebra `C₀` of invariant functions, and
let the image of `W` in the spectrum of `Γ(E)` be the preimage of an open `W₀` of `Spec C₀`. Then
`W₀` descends the restriction of `D` to `W`. -/
def descendedRestrictOpen
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    (hAC : CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      D.over.hom.appTop ≫ D.over.left.topToSubset E)
    (hpo : Algebra.IsPushout ↥Γ(S, ⊤) ↥Γ(X, ⊤) C₀ ↥(D.over.left.sectionsRingOnSubset E))
    (hcompat : CommRingCat.ofHom (algebraMap C₀ ↥(D.over.left.sectionsRingOnSubset E)) ≫
          (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
              (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
            (D.transitionSectionsIso E h₁ h₂).hom) =
        CommRingCat.ofHom (algebraMap C₀ ↥(D.over.left.sectionsRingOnSubset E)) ≫
          Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _))
    (W₀ : (Spec (CommRingCat.of C₀)).Opens)
    (hW₀ : ((Spec.map (CommRingCat.ofHom
            (algebraMap C₀ ↥(D.over.left.sectionsRingOnSubset E))) ⁻¹ᵁ W₀ :
          (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E))).Opens) :
        Set (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E)))) =
      subsetΓSpecImage D.over.left E (W : Set D.over.left)) :
    (D.restrictOpen W hWinv).Descended := by
  have hV : IsIndQuasiAffine D.over.left := isIndQuasiAffine_of_isIndQuasiAffineHom_hom D.over
  have hpre := (range_subsetΓSpecLift_opensι E W hWE).trans hW₀.symm
  have hoi : IsOpenImmersion (subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE)) :=
    isOpenImmersion_subsetΓSpecLift_opensι D.over.left U hU E hE W hWE
  exact
    { base := Over.mk (W₀.ι ≫ Spec.map (CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) C₀)) ≫
        S.isoSpec.inv)
      proj := liftOpenPreimage (subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE))
        (Spec.map (CommRingCat.ofHom (algebraMap C₀ ↥(D.over.left.sectionsRingOnSubset E))))
        W₀ hpre
      isPullback := by
        rw [← subsetΓSpecLift_opensι_comp_isoSpec_inv D E W hWinv hWE hAC]
        exact isPullback_liftOpenPreimage
          (isPullback_specMap_algebraMap_of_isPushout f C₀
            ↥(D.over.left.sectionsRingOnSubset E) hRA hpo) W₀
          (subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE)) hpre
      proj_invariant := by
        refine (cancel_mono W₀.ι).mp ?_
        have hι := liftOpenPreimage_comp_ι
          (subsetΓSpecLift W.ι E (univ_subset_preimage_opensι E W hWE))
          (Spec.map (CommRingCat.ofHom (algebraMap C₀ ↥(D.over.left.sectionsRingOnSubset E))))
          W₀ hpre
        have h := subsetΓSpecLift_opensι_legs D E W hWinv hWE h₁ h₂ _ hcompat
        exact (Category.assoc _ _ _).trans
          ((_ ≫= (Category.assoc _ _ _).trans (_ ≫= hι)).trans
            (h.trans ((Category.assoc _ _ _).trans (_ ≫= hι)).symm)) }

omit [Flat f] [QuasiSeparatedSpace D.over.left] in
include hWE h₁ h₂ hU hE in
/-- Let `Γ(E)` be the base change to `Γ(X)` of a `Γ(S)`-algebra `C₀` of invariant functions, and
let the image of `W` in the spectrum of `Γ(E)` be the preimage of an open of `Spec C₀`. Then the
restriction of `D` to `W` is effective. -/
theorem isEffective_restrictOpen_of_isPushout
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    (hAC : CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      D.over.hom.appTop ≫ D.over.left.topToSubset E)
    (hpo : Algebra.IsPushout ↥Γ(S, ⊤) ↥Γ(X, ⊤) C₀ ↥(D.over.left.sectionsRingOnSubset E))
    (hcompat : CommRingCat.ofHom (algebraMap C₀ ↥(D.over.left.sectionsRingOnSubset E)) ≫
          (Scheme.sectionsRingOnSubsetMap (pullback.fst (D.over.hom ≫ f) f) E
              (⇑(pullback.fst (D.over.hom ≫ f) f) ⁻¹' E) (Set.Subset.refl _) ≫
            (D.transitionSectionsIso E h₁ h₂).hom) =
        CommRingCat.ofHom (algebraMap C₀ ↥(D.over.left.sectionsRingOnSubset E)) ≫
          Scheme.sectionsRingOnSubsetMap (pullback.snd f (D.over.hom ≫ f)) E
            (⇑(pullback.snd f (D.over.hom ≫ f)) ⁻¹' E) (Set.Subset.refl _))
    (W₀ : (Spec (CommRingCat.of C₀)).Opens)
    (hW₀ : ((Spec.map (CommRingCat.ofHom
            (algebraMap C₀ ↥(D.over.left.sectionsRingOnSubset E))) ⁻¹ᵁ W₀ :
          (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E))).Opens) :
        Set (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E)))) =
      subsetΓSpecImage D.over.left E (W : Set D.over.left)) :
    DescentData.IsEffective (D.restrictOpen W hWinv) :=
  (descendedRestrictOpen D E W hWinv hWE h₁ h₂ U hU hE C₀ hRA hAC hpo hcompat W₀
    hW₀).isEffective

/-! ### The invariant functions -/

variable [Surjective f]
    (hRC : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      (D.over.hom ≫ f).appTop ≫ D.over.left.topToSubset E)

include hWE h₁ h₂ hU hE hRC in
/-- If the image of `W` in the spectrum of the functions on `E` is the preimage of an open of the
spectrum of the invariant functions, then the restriction of `D` to `W` is effective. -/
theorem isEffective_restrictOpen_descentInvariants
    (hRA : CommRingCat.ofHom (algebraMap ↥Γ(S, ⊤) ↥Γ(X, ⊤)) = f.appTop)
    (hAC : CommRingCat.ofHom (algebraMap ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)) =
      D.over.hom.appTop ≫ D.over.left.topToSubset E)
    (W₀ : (Spec (CommRingCat.of ↥(ModuleCat.descentInvariants ↥Γ(S, ⊤) ↥Γ(X, ⊤)
        ↥(D.over.left.sectionsRingOnSubset E)
        (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂)))).Opens)
    (hW₀ : ((Spec.map (CommRingCat.ofHom (algebraMap
          (ModuleCat.descentInvariants ↥Γ(S, ⊤) ↥Γ(X, ⊤)
            ↥(D.over.left.sectionsRingOnSubset E)
            (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂))
          ↥(D.over.left.sectionsRingOnSubset E))) ⁻¹ᵁ W₀ :
          (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E))).Opens) :
        Set (Spec (CommRingCat.of ↥(D.over.left.sectionsRingOnSubset E)))) =
      subsetΓSpecImage D.over.left E (W : Set D.over.left)) :
    DescentData.IsEffective (D.restrictOpen W hWinv) :=
  isEffective_restrictOpen_of_isPushout D E W hWinv hWE h₁ h₂ U hU hE
    ↥(ModuleCat.descentInvariants ↥Γ(S, ⊤) ↥Γ(X, ⊤) ↥(D.over.left.sectionsRingOnSubset E)
      (D.descentAlgebraTransition E hRA hRC hAC U hU hE h₁ h₂))
    hRA hAC (D.isPushout_descentInvariants E hRA hRC hAC U hU hE h₁ h₂)
    (ModuleCat.descentInvariants_comp_transition
      (D.isPushout_algebraMap_transitionSource E hRA hRC U hU hE)
      (D.isPushout_algebraMap_transitionTarget E hRA hRC U hU hE)
      (D.transitionSectionsIso E h₁ h₂)
      (D.algebraMap_comp_transitionSectionsIso_hom E hAC h₁ h₂)
      (D.transitionSectionsIso_hom_eq_algebraMap_comp E hAC h₁ h₂))
    W₀ hW₀

end DescentDatum

end AlgebraicGeometry

end

end
