/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedTensorMap
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelUnit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.ConvolutionNaturality.Defs

/-!
# The convolution of kernels is natural in the kernels

Let $X$, $Y$, $Z$ and $W$ be schemes over $S$.  Morphisms $u \colon K \to L$ of kernels on
$X \times_S Y$ and $u' \colon K' \to L'$ of kernels on $Y \times_S Z$ induce a morphism of their
convolutions.  The associativity of the convolution and its two units, the structure sheaves of the
diagonals, are natural for these morphisms: base change, the projection formula and the
compatibilities of derived pullbacks and direct images with compositions and derived tensor products
are natural, and so are their composites.

## Main results

* `AlgebraicGeometry.fourierMukaiConvolutionAssocIso_commSq`: the associativity is natural in the
  three kernels.
* `AlgebraicGeometry.diagonalKernelConvolutionIso_commSq`,
  `AlgebraicGeometry.convolutionDiagonalKernelIso_commSq`: the units are natural in the kernel.

## References

* [Stacks Project, Tag 0FYS](https://stacks.math.columbia.edu/tag/0FYS)
* [Stacks Project, Tag 0G0F](https://stacks.math.columbia.edu/tag/0G0F)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
-/

@[expose] public section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open CategoryTheory CategoryTheory.Limits
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 10000] HasDerivedCategory.standard

variable {S X Y Z W : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S) (h : Z ⟶ S) (k : W ⟶ S)

section Map

variable {K L M : DerivedCategory (pullback f g).Modules}
  {K' L' M' : DerivedCategory (pullback g h).Modules}

/-- The identities of two kernels induce the identity of their convolution. -/
@[simp]
theorem fourierMukaiConvolutionMap_id (K : DerivedCategory (pullback f g).Modules)
    (K' : DerivedCategory (pullback g h).Modules) :
    fourierMukaiConvolutionMap f g h (𝟙 K) (𝟙 K') = 𝟙 (fourierMukaiConvolution f g h K K') :=
  (congrArg (derivedPushforward (fourierMukaiPr13 f g h)).map ((congrArg₂ dtenMap
    ((derivedPullback (fourierMukaiPr12 f g h)).map_id K)
      ((derivedPullback (fourierMukaiPr23 f g h)).map_id K')).trans
      (dtenMap_id _ _))).trans ((derivedPushforward (fourierMukaiPr13 f g h)).map_id _)

/-- Composites of morphisms of kernels induce the composite of the morphisms of convolutions. -/
@[reassoc]
theorem fourierMukaiConvolutionMap_comp (u : K ⟶ L) (v : L ⟶ M) (u' : K' ⟶ L') (v' : L' ⟶ M') :
    fourierMukaiConvolutionMap f g h (u ≫ v) (u' ≫ v') =
      fourierMukaiConvolutionMap f g h u u' ≫ fourierMukaiConvolutionMap f g h v v' :=
  (congrArg (derivedPushforward (fourierMukaiPr13 f g h)).map ((congrArg₂ dtenMap
    ((derivedPullback (fourierMukaiPr12 f g h)).map_comp u v)
    ((derivedPullback (fourierMukaiPr23 f g h)).map_comp u' v')).trans
      (dtenMap_comp _ _ _ _))).trans
      ((derivedPushforward (fourierMukaiPr13 f g h)).map_comp _ _)

end Map

/-- The base change morphism is natural in the complex. -/
theorem derivedBaseChangeMap_commSq {X' X S' S : Scheme.{u}} (g' : X' ⟶ X) (f' : X' ⟶ S')
    (f : X ⟶ S) (g : S' ⟶ S) (sq : g'.toLRSHom.toShHom ≫ f.toLRSHom.toShHom =
      f'.toLRSHom.toShHom ≫ g.toLRSHom.toShHom) {K L : DerivedCategory X.Modules} (u : K ⟶ L) :
    CommSq ((derivedPullback g).map ((derivedPushforward f).map u))
      (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap _ _ _ _ sq K)
      (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap _ _ _ _ sq L)
      ((derivedPushforward f').map ((derivedPullback g').map u)) :=
  ⟨(dbaseChange g' f' f g sq).naturality u⟩

/-- A morphism of functors gives commutative squares. -/
theorem _root_.CategoryTheory.NatTrans.commSq {C D : Type*} [Category C] [Category D] {F G : C ⥤ D}
    (α : F ⟶ G) {A B : C} (u : A ⟶ B) : CommSq (F.map u) (α.app A) (α.app B) (G.map u) :=
  ⟨α.naturality u⟩

/-- A morphism between composites of functors gives commutative squares. -/
theorem _root_.CategoryTheory.NatTrans.commSq_comp {C D D' E : Type*} [Category C] [Category D]
    [Category D'] [Category E] {F : C ⥤ D} {G : D ⥤ E} {F' : C ⥤ D'} {G' : D' ⥤ E}
    (α : F ⋙ G ⟶ F' ⋙ G') {A B : C} (u : A ⟶ B) :
    CommSq (G.map (F.map u)) (α.app A) (α.app B) (G'.map (F'.map u)) :=
  ⟨α.naturality u⟩

/-- The top of a commutative square may be replaced by an equal morphism. -/
theorem _root_.CategoryTheory.CommSq.of_eq_top {C : Type*} [Category C] {A B A' B' : C}
    {f f' : A ⟶ B} {a : A ⟶ A'} {b : B ⟶ B'} {g : A' ⟶ B'} (h : CommSq f a b g) (e : f' = f) :
    CommSq f' a b g :=
  e ▸ h

section Associativity

variable {f g h k} {c d : DerivedCategory (pullback f g).Modules} (u : c ⟶ d)
  {c' d' : DerivedCategory (pullback g h).Modules} (u' : c' ⟶ d')
  {c'' d'' : DerivedCategory (pullback h k).Modules} (u'' : c'' ⟶ d'')

variable (f g h k) in
/-- The morphism of complexes on $X \times_S Y \times_S Z \times_S W$ to which both sides of the
associativity are compared, an abbreviation for a composite of `dtenMap`. -/
noncomputable abbrev fourierMukaiQuadTensorMap :=
  dtenMap (dtenMap ((derivedPullback (fourierMukaiQuadToXYZ f g h k)).map
      ((derivedPullback (fourierMukaiPr12 f g h)).map u))
    ((derivedPullback (fourierMukaiQuadToXYZ f g h k)).map
      ((derivedPullback (fourierMukaiPr23 f g h)).map u')))
    ((derivedPullback (fourierMukaiQuadToXZW f g h k)).map
      ((derivedPullback (fourierMukaiPr23 f h k)).map u''))

variable [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
  [QuasiCompact h] [QuasiSeparated h] [QuasiCompact k] [QuasiSeparated k]

omit [QuasiCompact k] [QuasiSeparated k] in
/-- The left half of the associativity is natural in the three kernels. -/
theorem fourierMukaiConvolutionAssocLeft_commSq [Flat k] (hc : IsQCohAll c) (hd : IsQCohAll d)
    (hc' : IsQCohAll c') (hd' : IsQCohAll d') (hc'' : IsQCohAll c'') (hd'' : IsQCohAll d'') :
    CommSq (fourierMukaiConvolutionMap f h k (fourierMukaiConvolutionMap f g h u u') u'')
      (fourierMukaiConvolutionAssocLeft hc hc' hc'').hom
      (fourierMukaiConvolutionAssocLeft hd hd' hd'').hom
      ((derivedPushforward (fourierMukaiPr13 f h k)).map
        ((derivedPushforward (fourierMukaiQuadToXZW f g h k)).map
          (fourierMukaiQuadTensorMap f g h k u u' u''))) := by
  have h₁ := dtenMap_commSq_left (derivedBaseChangeMap_commSq (fourierMukaiQuadToXYZ f g h k)
    (fourierMukaiQuadToXZW f g h k) (fourierMukaiPr13 f g h) (fourierMukaiPr12 f h k)
    (shHom_comp_eq (pullback.condition (f := fourierMukaiPr13 f g h)
      (g := fourierMukaiPr12 f h k))) (fourierMukaiConvolutionTensorMap f g h u u'))
    ((derivedPullback (fourierMukaiPr23 f h k)).map u'')
  have h₂ := projectionFormulaMap_commSq (fourierMukaiQuadToXZW f g h k)
    ((derivedPullback (fourierMukaiQuadToXYZ f g h k)).map
      (fourierMukaiConvolutionTensorMap f g h u u'))
    ((derivedPullback (fourierMukaiPr23 f h k)).map u'')
  have h₃ := dtenMap_commSq_left (derivedPullbackTensorIso_commSq (fourierMukaiQuadToXYZ f g h k)
    ((derivedPullback (fourierMukaiPr12 f g h)).map u)
      ((derivedPullback (fourierMukaiPr23 f g h)).map u'))
    ((derivedPullback (fourierMukaiQuadToXZW f g h k)).map
      ((derivedPullback (fourierMukaiPr23 f h k)).map u''))
  exact ((derivedPushforward _).map_commSq h₁).vert_comp
    (((derivedPushforward _).map_commSq h₂).vert_comp
    ((derivedPushforward _).map_commSq ((derivedPushforward _).map_commSq h₃)))

/-- The inverse of the associativity of the derived tensor product is natural. -/
private theorem dtenAssocIso_inv_commSq {W : Scheme.{u}}
    {A A' B B' C C' : DerivedCategory W.Modules}
    (a : A ⟶ A') (b : B ⟶ B') (c : C ⟶ C') :
    CommSq (dtenMap a (dtenMap b c)) ((dtenAssocIso W B C).inv.app A)
      ((dtenAssocIso W B' C').inv.app A') (dtenMap (dtenMap a b) c) :=
  CommSq.vert_inv (g := (dtenAssocIso W B C).app A) (h := (dtenAssocIso W B' C').app A')
    (dtenAssocIso_commSq a b c)

/-- The right half of the associativity is natural in the three kernels. -/
theorem fourierMukaiConvolutionAssocRight_commSq [Flat f] (hc : IsQCohAll c) (hd : IsQCohAll d)
    (hc' : IsQCohAll c') (hd' : IsQCohAll d') (hc'' : IsQCohAll c'') (hd'' : IsQCohAll d'') :
    CommSq (fourierMukaiConvolutionMap f g k u (fourierMukaiConvolutionMap g h k u' u''))
      (fourierMukaiConvolutionAssocRight hc hc' hc'').hom
      (fourierMukaiConvolutionAssocRight hd hd' hd'').hom
      ((derivedPushforward (fourierMukaiPr13 f h k)).map
        ((derivedPushforward (fourierMukaiQuadToXZW f g h k)).map
          (fourierMukaiQuadTensorMap f g h k u u' u''))) := by
  let L₁ := derivedPullback (fourierMukaiQuadToXYZ f g h k)
  let L₂ := derivedPullback (fourierMukaiQuadToYZW f g h k)
  let a := (derivedPullback (fourierMukaiPr12 f g k)).map u
  let t := fourierMukaiConvolutionTensorMap g h k u' u''
  let b := L₂.map t
  let b₁ := (derivedPullback (fourierMukaiPr12 g h k)).map u'
  have h₁ := dtenMap_commSq_right a (derivedBaseChangeMap_commSq _ _ _ _
    (shHom_comp_eq (fourierMukaiQuad_right_w f g h k)) t)
  have h₃ := projectionFormulaMap_commSq (fourierMukaiQuadToXYW f g h k) b a
  have h₅ := (derivedPullbackTensorIso_commSq (fourierMukaiQuadToYZW f g h k) b₁ _).vert_comp
    ((dtenMap_commSq_right (L₂.map b₁)
      ((derivedPullbackCompIsoEq _ _ _ _ (fourierMukaiQuadToYZW_pr23 f g h k)).hom.commSq_comp
        u'')).vert_comp (dtenMap_commSq_left
      ((derivedPullbackCompIsoEq _ _ _ _ (fourierMukaiQuadToYZW_pr12 f g h k)).hom.commSq_comp u')
        _))
  have h₅' := (dtenMap_commSq_right ((derivedPullback (fourierMukaiQuadToXYW f g h k)).map a)
    h₅).vert_comp (dtenMap_commSq_left
      ((derivedPullbackCompIsoEq _ _ _ _ (fourierMukaiQuadToXYW_pr12 f g h k)).hom.commSq_comp u) _)
  have h₆ := dtenAssocIso_inv_commSq (L₁.map ((derivedPullback (fourierMukaiPr12 f g h)).map u))
    (L₁.map ((derivedPullback (fourierMukaiPr23 f g h)).map u'))
    ((derivedPullback (fourierMukaiQuadToXZW f g h k)).map
      ((derivedPullback (fourierMukaiPr23 f h k)).map u''))
  let P := derivedPushforward (fourierMukaiPr13 f g k)
  let Q := derivedPushforward (fourierMukaiQuadToXYW f g h k)
  exact (P.map_commSq h₁).vert_comp ((P.map_commSq (dtenBraidIso_commSq a _)).vert_comp
    ((P.map_commSq h₃).vert_comp ((P.map_commSq (Q.map_commSq (dtenBraidIso_commSq b _))).vert_comp
      ((P.map_commSq (Q.map_commSq h₅')).vert_comp
        ((P.map_commSq (Q.map_commSq h₆)).vert_comp ((derivedPushforwardCompIsoOfEq _ _ _ _
          (fourierMukaiQuadToXYW_pr13 f g h k)).hom.commSq_comp
            (fourierMukaiQuadTensorMap f g h k u u' u'')))))))

/-- **The associativity of the convolution is natural in the three kernels.** -/
theorem fourierMukaiConvolutionAssocIso_commSq [Flat f] [Flat k] (hc : IsQCohAll c)
    (hd : IsQCohAll d) (hc' : IsQCohAll c') (hd' : IsQCohAll d') (hc'' : IsQCohAll c'')
    (hd'' : IsQCohAll d'') :
    CommSq (fourierMukaiConvolutionMap f h k (fourierMukaiConvolutionMap f g h u u') u'')
      (fourierMukaiConvolutionAssocIso hc hc' hc'').hom
      (fourierMukaiConvolutionAssocIso hd hd' hd'').hom
      (fourierMukaiConvolutionMap f g k u (fourierMukaiConvolutionMap g h k u' u'')) :=
  (fourierMukaiConvolutionAssocLeft_commSq u u' u'' hc hd hc' hd' hc'' hd'').vert_comp
    (fourierMukaiConvolutionAssocRight_commSq u u' u'' hc hd hc' hd' hc'' hd'').vert_inv

end Associativity

section Units

/-- The isomorphism $\mathbf Ri_*\mathcal O_V \otimes^{\mathbf L} A \cong
\mathbf Ri_*\mathbf Li^*A$ for a closed immersion $i$ is natural in $A$. -/
theorem structPushforwardTensorIso_commSq {V W : Scheme.{u}} (i : V ⟶ W) [IsClosedImmersion i]
    {A B : DerivedCategory W.Modules} (a : A ⟶ B) :
    CommSq (dtenMap (𝟙 ((derivedPushforward i).obj (DCAG.EtaleFrobenius.derivedStructureSheaf V)))
      a)
      (structPushforwardTensorIso i A).hom (structPushforwardTensorIso i B).hom
      ((derivedPushforward i).map ((derivedPullback i).map a)) := by
  have h := (projectionFormulaMap_commSq i
    (𝟙 (DCAG.EtaleFrobenius.derivedStructureSheaf V)) a).vert_comp
      ((derivedPushforward i).map_commSq
      (((DCAG.RingedSpace.derivedTensorLeftUnitorNatIso V.toRingedSpace).hom.commSq
        ((derivedPullback i).map a)).of_eq_top
          (dtenMap_id_left (DCAG.EtaleFrobenius.derivedStructureSheaf V)
            ((derivedPullback i).map a))))
  exact h.of_eq_top (congrArg (fun t ↦ dtenMap t a) ((derivedPushforward i).map_id _).symm)

/-- **The left unit of the convolution is natural in the kernel.** -/
theorem diagonalKernelConvolutionIso_commSq [IsSeparated f] [Flat h]
    {K L : DerivedCategory (pullback f h).Modules} (u : K ⟶ L) :
    CommSq (fourierMukaiConvolutionMap f f h (𝟙 (diagonalKernel f)) u)
      (diagonalKernelConvolutionIso f h K).hom (diagonalKernelConvolutionIso f h L).hom u := by
  have h₁ := dtenMap_commSq_left (e := (diagonalKernelPullbackIso f h).hom)
    (e' := (diagonalKernelPullbackIso f h).hom) (a := 𝟙 _) (a₁ := 𝟙 _)
    ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩
      ((derivedPullback (fourierMukaiPr23 f f h)).map u)
  have h₂ := structPushforwardTensorIso_commSq (diagonalIntoTriple f h)
    ((derivedPullback (fourierMukaiPr23 f f h)).map u)
  have h₃ := (derivedPushforward (diagonalIntoTriple f h)).map_commSq
    ((diagonalIntoTriplePullbackCollapse f h).hom.commSq u)
  have h₄ := (diagonalIntoTriplePushforwardCollapse f h).hom.commSq u
  have h₅ := ((derivedPushforward (fourierMukaiPr13 f f h)).map_commSq
    (h₁.vert_comp (h₂.vert_comp h₃))).vert_comp h₄
  exact h₅.of_eq_top (congrArg (fun a ↦ (derivedPushforward (fourierMukaiPr13 f f h)).map (dtenMap a
    ((derivedPullback (fourierMukaiPr23 f f h)).map u)))
      ((derivedPullback (fourierMukaiPr12 f f h)).map_id _))

/-- **The right unit of the convolution is natural in the kernel.** -/
theorem convolutionDiagonalKernelIso_commSq [IsSeparated g] [Flat f]
    {K L : DerivedCategory (pullback f g).Modules} (u : K ⟶ L) :
    CommSq (fourierMukaiConvolutionMap f g g u (𝟙 (diagonalKernel g)))
      (convolutionDiagonalKernelIso f g K).hom (convolutionDiagonalKernelIso f g L).hom u := by
  let D := (derivedPullback (fourierMukaiPr23 f g g)).obj (diagonalKernel g)
  let a := (derivedPullback (fourierMukaiPr12 f g g)).map u
  have h₁ := (DerivedTensorProduct.tensorFlipSlotIso
    (AlgebraicGeometry.RingedSpace.toRingedSite (fourierMukaiTripleProduct f g g).toRingedSpace)
    (canonicalDerivedTensorProduct (fourierMukaiTripleProduct f g g).toRingedSpace.sheaf)
    D).symm.hom.commSq a
  have h₂ := ((derivedTensorProductFunctor
    (fourierMukaiTripleProduct f g g).toRingedSpace.sheaf).map
      (diagonalKernelPullbackIsoRight f g).hom).commSq a
  have h₃ := (structPushforwardTensorIso_commSq (diagonalIntoTripleRight f g) a).of_eq_top
    (dtenMap_id_left ((derivedPushforward (diagonalIntoTripleRight f g)).obj
      (DCAG.EtaleFrobenius.derivedStructureSheaf (pullback f g))) a).symm
  have h₄ := (derivedPushforward (diagonalIntoTripleRight f g)).map_commSq
    ((diagonalIntoTripleRightPullbackCollapse f g).hom.commSq u)
  have h₅ := (diagonalIntoTripleRightPushforwardCollapse f g).hom.commSq u
  have h₆ := h₁.vert_comp (h₂.vert_comp (h₃.vert_comp h₄))
  have h₇ := ((derivedPushforward (fourierMukaiPr13 f g g)).map_commSq h₆).vert_comp h₅
  exact h₇.of_eq_top (congrArg (derivedPushforward (fourierMukaiPr13 f g g)).map
    ((congrArg (dtenMap a)
    ((derivedPullback (fourierMukaiPr23 f g g)).map_id _)).trans (dtenMap_id_right a D)))

end Units

end AlgebraicGeometry
