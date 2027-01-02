/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.CompositionIso
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.CompositionNaturality.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.ConvolutionNaturality
import all DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition
import all DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.CompositionIso

/-!
# The composition of integral transforms is natural in the kernels

Let $X$, $Y$ and $Z$ be schemes over $S$, and let $K$ and $K'$ be kernels on $X \times_S Y$ and
$Y \times_S Z$ with quasi-coherent cohomology.  AxiomMath's isomorphism
$\Phi_{K'} \circ \Phi_K \cong \Phi_{K''}$, for the convolution $K''$ of $K$ and $K'$, is natural in
the complex and in both kernels.  It is composed of base change, the projection formula and the
compatibilities of derived pullbacks and direct images with compositions and derived tensor
products, and each of these is natural in every variable.

## Main results

* `AlgebraicGeometry.quasiCoherentFourierMukaiCompNatIso_commSq`: the naturality of the composition.

## Implementation notes

AxiomMath does not expose the value of `quasiCoherentFourierMukaiCompNatIso`, so its module is
imported with `import all`.  The composite of the seven isomorphisms is treated for functors between
arbitrary categories (`chainIso`), where the checks are fast.

## References

* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules
  (derivedPullback derivedPullbackTensorIso derivedPushforward derivedTensor)
open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {S X Y Z W : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S)

/-- The identities of $M$ and $K$ induce the identity of $\Phi_K(M)$. -/
@[simp]
theorem fourierMukaiMap_id (M : DerivedCategory X.Modules)
    (K : DerivedCategory (pullback f g).Modules) :
    fourierMukaiMap f g (𝟙 M) (𝟙 K) = 𝟙 ((fourierMukai f g K).obj M) :=
  (congrArg (derivedPushforward (pullback.snd f g)).map ((congrArg (dtenMap · (𝟙 K))
    ((derivedPullback (pullback.fst f g)).map_id M)).trans (dtenMap_id _ _))).trans
      ((derivedPushforward (pullback.snd f g)).map_id _)

/-- Composites of morphisms of complexes and of kernels induce the composite of the morphisms of
transforms. -/
@[reassoc]
theorem fourierMukaiMap_comp {M N P : DerivedCategory X.Modules} (m : M ⟶ N) (n : N ⟶ P)
    {K L J : DerivedCategory (pullback f g).Modules} (u : K ⟶ L) (v : L ⟶ J) :
    fourierMukaiMap f g (m ≫ n) (u ≫ v) = fourierMukaiMap f g m u ≫ fourierMukaiMap f g n v :=
  (congrArg (derivedPushforward (pullback.snd f g)).map ((congrArg (dtenMap · (u ≫ v))
    ((derivedPullback (pullback.fst f g)).map_comp m n)).trans (dtenMap_comp _ _ _ _))).trans
      ((derivedPushforward (pullback.snd f g)).map_comp _ _)

/-- With the kernel fixed, `fourierMukaiMap` is the action of the integral transform on
morphisms. -/
theorem fourierMukaiMap_id_right {M N : DerivedCategory X.Modules} (m : M ⟶ N)
    (K : DerivedCategory (pullback f g).Modules) :
    fourierMukaiMap f g m (𝟙 K) = (fourierMukai f g K).map m :=
  congrArg (derivedPushforward (pullback.snd f g)).map
    (dtenMap_id_right ((derivedPullback (pullback.fst f g)).map m) K)

/-- The square with sides `a` and `b` and the components of the isomorphisms of functors `i` and
`i'` commutes. -/
private def IsoSq {C D : Type*} [Category C] [Category D] {F G F' G' : C ⥤ D}
    (i : F ≅ G) (i' : F' ≅ G') (A B : C) (a : F.obj A ⟶ F'.obj B) (b : G.obj A ⟶ G'.obj B) :
    Prop :=
  CommSq a (i.hom.app A) (i'.hom.app B) b

/-- `IsoSq` for equal isomorphisms. -/
private theorem isoSq_of_eq {C D : Type*} [Category C] [Category D] {F G F' G' : C ⥤ D}
    {i j : F ≅ G} {i' j' : F' ≅ G'} (h : i = j) (h' : i' = j') {A B : C} {a : F.obj A ⟶ F'.obj B}
    {b : G.obj A ⟶ G'.obj B} (w : IsoSq j j' A B a b) : IsoSq i i' A B a b := by
  rwa [h, h']

section Chain

variable {A B C Y E Z T XZ : Type*} [Category A] [Category B] [Category C] [Category Y]
  [Category E] [Category Z] [Category T] [Category XZ] (ι : A ⥤ B) (p : B ⥤ C) (tK : C ⥤ C)
  (q : C ⥤ Y) (r : Y ⥤ E) (tK' : E ⥤ E) (Q : E ⥤ Z) (s : C ⥤ T) (P : T ⥤ E) (t₁ t₂ t : T ⥤ T)
  (p' : B ⥤ XZ) (s' : XZ ⥤ T) (P' : T ⥤ XZ) (Q' : XZ ⥤ Z) (tc : XZ ⥤ XZ)
  (e₁ : q ⋙ r ⟶ s ⋙ P) [IsIso (Functor.whiskerLeft (ι ⋙ p ⋙ tK) e₁)] (e₂ : tK ⋙ s ≅ s ⋙ t₁)
  (e₃ : P ⋙ tK' ⟶ t₂ ⋙ P) [IsIso (Functor.whiskerLeft (ι ⋙ p ⋙ s ⋙ t₁) e₃)]
  (e₄ : t₁ ⋙ t₂ ≅ t) (e₅ : p ⋙ s ≅ p' ⋙ s') (e₆ : P ⋙ Q ≅ P' ⋙ Q')
  (e₇ : (ι ⋙ p') ⋙ s' ⋙ t ⋙ P' ≅ (ι ⋙ p') ⋙ tc)

/-- The chain of comparisons of `fourierMukaiCompIsoAux`, for functors between arbitrary
categories. -/
private noncomputable def chainIso :
    ι ⋙ (p ⋙ tK ⋙ q) ⋙ (r ⋙ tK' ⋙ Q) ≅ ι ⋙ (p' ⋙ tc ⋙ Q') :=
  (Functor.isoWhiskerRight (asIso (Functor.whiskerLeft (ι ⋙ p ⋙ tK) e₁)) (tK' ⋙ Q) :
      ι ⋙ (p ⋙ tK ⋙ q) ⋙ (r ⋙ tK' ⋙ Q) ≅ (ι ⋙ p ⋙ tK) ⋙ (s ⋙ P) ⋙ tK' ⋙ Q) ≪≫
    (Functor.isoWhiskerLeft (ι ⋙ p) (Functor.isoWhiskerRight e₂ (P ⋙ tK' ⋙ Q)) :
      _ ≅ (ι ⋙ p ⋙ s ⋙ t₁) ⋙ P ⋙ tK' ⋙ Q) ≪≫
    (Functor.isoWhiskerRight (asIso (Functor.whiskerLeft (ι ⋙ p ⋙ s ⋙ t₁) e₃)) Q :
      _ ≅ (ι ⋙ p ⋙ s ⋙ t₁) ⋙ t₂ ⋙ P ⋙ Q) ≪≫
    (Functor.isoWhiskerLeft (ι ⋙ p ⋙ s) (Functor.isoWhiskerRight e₄ (P ⋙ Q)) :
      _ ≅ ι ⋙ p ⋙ s ⋙ t ⋙ P ⋙ Q) ≪≫
    ((Functor.isoWhiskerLeft ι (Functor.isoWhiskerRight e₅ (t ⋙ P ⋙ Q)) :
      _ ≅ ι ⋙ p' ⋙ s' ⋙ t ⋙ P ⋙ Q) ≪≫
    (Functor.isoWhiskerLeft (ι ⋙ p' ⋙ s' ⋙ t) e₆ :
      _ ≅ (ι ⋙ p') ⋙ s' ⋙ t ⋙ P' ⋙ Q')) ≪≫
    Functor.isoWhiskerRight e₇ Q'

private theorem chainIso_hom_app (M : A) :
    (chainIso ι p tK q r tK' Q s P t₁ t₂ t p' s' P' Q' tc e₁ e₂ e₃ e₄ e₅ e₆ e₇).hom.app M =
      Q.map (tK'.map (e₁.app (tK.obj (p.obj (ι.obj M))))) ≫
        Q.map (tK'.map (P.map (e₂.hom.app (p.obj (ι.obj M))))) ≫
          Q.map (e₃.app (t₁.obj (s.obj (p.obj (ι.obj M))))) ≫
            Q.map (P.map (e₄.hom.app (s.obj (p.obj (ι.obj M))))) ≫
              Q.map (P.map (t.map (e₅.hom.app (ι.obj M)))) ≫
                e₆.hom.app (t.obj (s'.obj (p'.obj (ι.obj M)))) ≫ Q'.map (e₇.hom.app M) := by
  simp [chainIso]

/-- Commutative squares for the seven comparisons give one for the chain. -/
private theorem chainIso_commSq {uK : C ⥤ C} {uK' : E ⥤ E} {u₁ u₂ u : T ⥤ T} {uc : XZ ⥤ XZ}
    [IsIso (Functor.whiskerLeft (ι ⋙ p ⋙ uK) e₁)] {d₂ : uK ⋙ s ≅ s ⋙ u₁}
    {d₃ : P ⋙ uK' ⟶ u₂ ⋙ P} [IsIso (Functor.whiskerLeft (ι ⋙ p ⋙ s ⋙ u₁) d₃)]
    {d₄ : u₁ ⋙ u₂ ≅ u} {d₇ : (ι ⋙ p') ⋙ s' ⋙ u ⋙ P' ≅ (ι ⋙ p') ⋙ uc} {M N : A}
    {a₀ : _ ⟶ _} {a₁ : _ ⟶ _} {a₂ : _ ⟶ _} {a₃ : _ ⟶ _} {a₄ : _ ⟶ _} {a₅ : _ ⟶ _} {a₆ : _ ⟶ _}
    {a₇ : _ ⟶ _}
    (h₁ : CommSq a₀ (tK'.map (e₁.app (tK.obj (p.obj (ι.obj M)))))
      (uK'.map (e₁.app (uK.obj (p.obj (ι.obj N))))) a₁)
    (h₂ : CommSq a₁ (tK'.map (P.map (e₂.hom.app (p.obj (ι.obj M)))))
      (uK'.map (P.map (d₂.hom.app (p.obj (ι.obj N))))) a₂)
    (h₃ : CommSq a₂ (e₃.app (t₁.obj (s.obj (p.obj (ι.obj M)))))
      (d₃.app (u₁.obj (s.obj (p.obj (ι.obj N))))) (P.map a₃))
    (h₄ : CommSq a₃ (e₄.hom.app (s.obj (p.obj (ι.obj M))))
      (d₄.hom.app (s.obj (p.obj (ι.obj N)))) a₄)
    (h₅ : CommSq a₄ (t.map (e₅.hom.app (ι.obj M))) (u.map (e₅.hom.app (ι.obj N))) a₅)
    (h₆ : CommSq (Q.map (P.map a₅)) (e₆.hom.app (t.obj (s'.obj (p'.obj (ι.obj M)))))
      (e₆.hom.app (u.obj (s'.obj (p'.obj (ι.obj N))))) (Q'.map a₆))
    (h₇ : CommSq a₆ (e₇.hom.app M) (d₇.hom.app N) a₇) :
    IsoSq (chainIso ι p tK q r tK' Q s P t₁ t₂ t p' s' P' Q' tc e₁ e₂ e₃ e₄ e₅ e₆ e₇)
      (chainIso ι p uK q r uK' Q s P u₁ u₂ u p' s' P' Q' uc e₁ d₂ d₃ d₄ e₅ e₆ d₇) M N (Q.map a₀)
      (Q'.map a₇) := by
  rw [IsoSq, chainIso_hom_app, chainIso_hom_app]
  exact (Q.map_commSq h₁).vert_comp ((Q.map_commSq h₂).vert_comp ((Q.map_commSq h₃).vert_comp
    ((Q.map_commSq (P.map_commSq h₄)).vert_comp ((Q.map_commSq (P.map_commSq h₅)).vert_comp
      (h₆.vert_comp (Q'.map_commSq h₇))))))

end Chain

section Composition

variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
  [QuasiCompact h] [QuasiSeparated h] {K L : DerivedCategory (pullback f g).Modules} (u : K ⟶ L)
  {K' L' : DerivedCategory (pullback g h).Modules} (u' : K' ⟶ L')
  {M N : QuasicoherentDerivedCategory X} (m : M ⟶ N)

private theorem dprojectionRightIso_commSq {V W : Scheme.{u}} (p : V ⟶ W) [QuasiCompact p]
    [QuasiSeparated p] {C : Type*} [Category C] (F : C ⥤ DerivedCategory W.Modules)
    (hF : ∀ M, IsQCohAll (F.obj M)) {E E' : DerivedCategory V.Modules} (hE : IsQCohAll E)
    (hE' : IsQCohAll E') {M N : C} (m : M ⟶ N) (e : E ⟶ E') :
    CommSq ((derivedPushforward p).map (dtenMap ((derivedPullback p).map (F.map m)) e))
      ((dprojectionRightIso p F hF hE).hom.app M)
      ((dprojectionRightIso p F hF hE').hom.app N)
      (dtenMap (F.map m) ((derivedPushforward p).map e)) := by
  have h₁ := dtenBraidIso_commSq (F.map m) ((derivedPushforward p).map e)
  have h₂ := projectionFormulaMap_commSq p e (F.map m)
  have h₃ := (derivedPushforward p).map_commSq (CommSq.vert_inv
    (g := (dtenBraidIso V E).app ((derivedPullback p).obj (F.obj M)))
    (h := (dtenBraidIso V E').app ((derivedPullback p).obj (F.obj N)))
    (dtenBraidIso_commSq ((derivedPullback p).map (F.map m)) e))
  exact CommSq.vert_inv
    (g := (dprojectionRightIso p F hF hE).symm.app M)
    (h := (dprojectionRightIso p F hF hE').symm.app N)
    (h₁.vert_comp (h₂.vert_comp h₃))

omit [QuasiCompact g] [QuasiSeparated g] [QuasiCompact h] [QuasiSeparated h] in
/-- Base change along $p_{12}$ is an isomorphism on the values of $\mathbf Lp_X^*(-)
\otimes^{\mathbf L} K$. -/
private theorem isIso_whiskerLeft_dbaseChange [Flat g] (htor : TorIndependent f h)
    (hK : IsQCohAll K) :
    IsIso (Functor.whiskerLeft (qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙
      (derivedTensor (pullback f g)).flip.obj K)
      (dbaseChange (fourierMukaiPr12 f g h) (fourierMukaiPr23 f g h) (pullback.snd f g)
        (pullback.fst g h) (shHom_comp_eq (isPullback_fourierMukaiPr12_pr23 f g h).w))) :=
  isIso_whiskerLeft_of_isIso_app _ _ fun M ↦ derivedBaseChangeIsIsoOnQuasicoherent _ _ _ _
    (isPullback_fourierMukaiPr12_pr23 f g h) inferInstance inferInstance
    (torIndependent_fourierMukaiMiddle f g h htor) _ _
    (isQCohAll_derivedTensor (isQCohAll_derivedPullback _ M.property) hK)

/-- The projection formula for $p_{23}$ is an isomorphism on the values of
$\mathbf Lp_{12}^*\mathbf Lp_X^*(-) \otimes^{\mathbf L} \mathbf Lp_{12}^*K$. -/
private theorem isIso_whiskerLeft_dprojectionLeft (hK : IsQCohAll K) (hK' : IsQCohAll K') :
    IsIso (Functor.whiskerLeft (qcohι X ⋙ derivedPullback (pullback.fst f g) ⋙
      derivedPullback (fourierMukaiPr12 f g h) ⋙
        (derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj
          ((derivedPullback (fourierMukaiPr12 f g h)).obj K))
            (dprojectionLeft (fourierMukaiPr23 f g h) K')) :=
  isIso_whiskerLeft_of_isIso_app _ _ fun M ↦ projectionFormulaIsIsoOnQuasicoherent
    (fourierMukaiPr23 f g h) inferInstance inferInstance _ K'
    (isQCohAll_derivedTensor (isQCohAll_derivedPullback _ (isQCohAll_derivedPullback _ M.property))
      (isQCohAll_derivedPullback _ hK)) hK'

/-- AxiomMath's isomorphism is an instance of `chainIso`. -/
private theorem fourierMukaiCompIsoAux_eq [Flat g] (htor : TorIndependent f h)
    (hK : IsQCohAll K) (hK' : IsQCohAll K') :
    have := isIso_whiskerLeft_dbaseChange f g h htor hK
    have := isIso_whiskerLeft_dprojectionLeft f g h hK hK'
    fourierMukaiCompIsoAux f g h htor hK hK' = chainIso (qcohι X)
      (derivedPullback (pullback.fst f g)) ((derivedTensor (pullback f g)).flip.obj K)
      (derivedPushforward (pullback.snd f g)) (derivedPullback (pullback.fst g h))
        ((derivedTensor (pullback g h)).flip.obj K')
      (derivedPushforward (pullback.snd g h)) (derivedPullback (fourierMukaiPr12 f g h))
        (derivedPushforward (fourierMukaiPr23 f g h))
      ((derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj
        ((derivedPullback (fourierMukaiPr12 f g h)).obj K))
      ((derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj
        ((derivedPullback (fourierMukaiPr23 f g h)).obj K'))
      ((derivedTensor (fourierMukaiTripleProduct f g h)).flip.obj
        (fourierMukaiConvolutionTensor f g h K K'))
      (derivedPullback (pullback.fst f h)) (derivedPullback (fourierMukaiPr13 f g h))
      (derivedPushforward (fourierMukaiPr13 f g h)) (derivedPushforward (pullback.snd f h))
      ((derivedTensor (pullback f h)).flip.obj (fourierMukaiConvolution f g h K K'))
      (dbaseChange (fourierMukaiPr12 f g h) (fourierMukaiPr23 f g h) (pullback.snd f g)
        (pullback.fst g h) (shHom_comp_eq (isPullback_fourierMukaiPr12_pr23 f g h).w))
      (derivedPullbackTensorIso (fourierMukaiPr12 f g h) K)
        (dprojectionLeft (fourierMukaiPr23 f g h) K')
      (derivedTensorCompIso (fourierMukaiTripleProduct f g h)
        ((derivedPullback (fourierMukaiPr12 f g h)).obj K)
        ((derivedPullback (fourierMukaiPr23 f g h)).obj K'))
      (derivedPullbackCompIsoEq (fourierMukaiPr12 f g h) (pullback.fst f g) (fourierMukaiPr13 f g h)
        (pullback.fst f h) (fourierMukaiPr13_fst f g h).symm)
      (derivedPushforwardCompIsoEq (fourierMukaiPr23 f g h) (pullback.snd g h)
        (fourierMukaiPr13 f g h)
        (pullback.snd f h) ((fourierMukaiPr23_snd f g h).trans (fourierMukaiPr13_snd f g h).symm))
      (dprojectionRightIso (fourierMukaiPr13 f g h)
        (qcohι X ⋙ derivedPullback (pullback.fst f h))
          (fun M ↦ isQCohAll_derivedPullback _ M.property)
        (isQCohAll_fourierMukaiConvolutionTensor f g h hK hK')) :=
  rfl

private theorem fourierMukaiCompIsoAux_commSq [Flat g] (htor : TorIndependent f h)
    (hK : IsQCohAll K)
    (hL : IsQCohAll L) (hK' : IsQCohAll K') (hL' : IsQCohAll L') :
    CommSq (fourierMukaiMap g h (fourierMukaiMap f g m.hom u) u')
      ((fourierMukaiCompIsoAux f g h htor hK hK').hom.app M)
      ((fourierMukaiCompIsoAux f g h htor hL hL').hom.app N)
      (fourierMukaiMap f h m.hom (fourierMukaiConvolutionMap f g h u u')) := by
  let m₀ := (qcohι X).map m
  let m₁ := (derivedPullback (pullback.fst f g)).map m₀
  let m₂ := (derivedPullback (fourierMukaiPr12 f g h)).map m₁
  let u₁ := (derivedPullback (fourierMukaiPr12 f g h)).map u
  let u₂ := (derivedPullback (fourierMukaiPr23 f g h)).map u'
  let t := fourierMukaiConvolutionTensorMap f g h u u'
  have h₁ := dtenMap_commSq_left ((dbaseChange (fourierMukaiPr12 f g h)
    (fourierMukaiPr23 f g h) (pullback.snd f g) (pullback.fst g h)
    (shHom_comp_eq (isPullback_fourierMukaiPr12_pr23 f g h).w)).commSq_comp (dtenMap m₁ u)) u'
  have h₂ := dtenMap_commSq_left ((derivedPushforward (fourierMukaiPr23 f g h)).map_commSq
    (derivedPullbackTensorIso_commSq (fourierMukaiPr12 f g h) m₁ u)) u'
  have h₃ := projectionFormulaMap_commSq (fourierMukaiPr23 f g h) (dtenMap m₂ u₁) u'
  have h₅ := dtenMap_commSq_left
    ((derivedPullbackCompIsoEq _ _ _ _ (fourierMukaiPr13_fst f g h).symm).hom.commSq_comp m₀) t
  have h₆ := (derivedPushforwardCompIsoEq _ _ _ _
    ((fourierMukaiPr23_snd f g h).trans (fourierMukaiPr13_snd f g h).symm)).hom.commSq_comp
      (dtenMap ((derivedPullback (fourierMukaiPr13 f g h)).map
        ((derivedPullback (pullback.fst f h)).map m₀)) t)
  have h₇ := dprojectionRightIso_commSq (fourierMukaiPr13 f g h)
    (qcohι X ⋙ derivedPullback (pullback.fst f h)) (fun M ↦ isQCohAll_derivedPullback _ M.property)
    (isQCohAll_fourierMukaiConvolutionTensor f g h hK hK')
    (isQCohAll_fourierMukaiConvolutionTensor f g h hL hL') m t
  have := isIso_whiskerLeft_dbaseChange f g h htor hK
  have := isIso_whiskerLeft_dbaseChange f g h htor hL
  have := isIso_whiskerLeft_dprojectionLeft f g h hK hK'
  have := isIso_whiskerLeft_dprojectionLeft f g h hL hL'
  refine isoSq_of_eq (fourierMukaiCompIsoAux_eq f g h htor hK hK')
    (fourierMukaiCompIsoAux_eq f g h htor hL hL') ?_
  apply chainIso_commSq
  exacts [h₁, h₂, h₃, dtenAssocIso_commSq m₂ u₁ u₂, h₅, h₆, h₇]

/-- **The isomorphism $\Phi_{K'} \circ \Phi_K \cong \Phi_{K''}$, for the convolution $K''$ of $K$
and $K'$, is natural in the complex and in the two kernels.** -/
theorem quasiCoherentFourierMukaiCompNatIso_commSq [Flat g] (htor : TorIndependent f h)
    (hK : IsQCohAll K) (hL : IsQCohAll L) (hK' : IsQCohAll K') (hL' : IsQCohAll L') :
    CommSq (fourierMukaiMap g h (fourierMukaiMap f g m.hom u) u')
      ((quasiCoherentFourierMukaiCompNatIso f g h htor hK hK').hom.app M).hom
      ((quasiCoherentFourierMukaiCompNatIso f g h htor hL hL').hom.app N).hom
      (fourierMukaiMap f h m.hom (fourierMukaiConvolutionMap f g h u u')) :=
  fourierMukaiCompIsoAux_commSq f g h u u' m htor hK hL hK' hL'

end Composition

end AlgebraicGeometry
