/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRepresentableBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableEquivalence

/-!
# Base change of charts for representable algebraic spaces

## Main definitions

* `AlgebraicGeometry.Space.representedSpaceMap`: the morphism of algebraic spaces of a morphism of
  the big fppf site over `S`.
* `AlgebraicGeometry.Space.representedSmallEtaleBaseChangeIso`: the base change of the charts of a
  representable space is that of schemes.

## Main results

* `AlgebraicGeometry.Space.relativelyRepresentable_yoneda_map`: a morphism of representable
  algebraic spaces is representable.
* `AlgebraicGeometry.Space.isPullback_representedChart`: the base change of a chart along a morphism
  of representable spaces is a fibre product over `S`.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] BigFppfSite.hasPullbacks_schemes

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The morphism of algebraic spaces of a morphism of the big fppf site over `S`. -/
abbrev representedSpaceMap {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    (⟨yoneda.obj T', isAlgebraicSpace_yoneda B S hS T'⟩ : AlgebraicSpaces B S hS) ⟶
      ⟨yoneda.obj T, isAlgebraicSpace_yoneda B S hS T⟩ :=
  schemeSpaceMap g

/-- A morphism of representable algebraic spaces is representable. -/
theorem relativelyRepresentable_yoneda_map {T' T : BigFppfOver B S hS} (g : T' ⟶ T) :
    yoneda.relativelyRepresentable (yoneda.map g) :=
  have : HasPullbacks (BigFppfOver B S hS) := inferInstance
  Functor.relativelyRepresentable.map yoneda g

section RepresentedBaseChange

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

/-- A morphism of representable presheaves is the image of its element. -/
private theorem yoneda_map_yonedaEquiv {A U : BigFppfOver B S hS}
    (x : yoneda.obj A ⟶ (yoneda.obj U : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)) :
    yoneda.map (yonedaEquiv x) = x := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_yoneda_map]

/-- The base change of a chart along a morphism of representable spaces is a fibre product over `S`.
-/
theorem isPullback_representedChart (V : SmallEtale B S hS (yoneda.obj T)) :
    IsPullback (yonedaEquiv (hg.fst V.1.hom)) (hg.snd V.1.hom) g (yonedaEquiv V.1.hom) := by
  refine IsPullback.of_map_of_faithful yoneda ?_
  rw [yoneda_map_yonedaEquiv B S hS, yoneda_map_yonedaEquiv B S hS]
  exact hg.isPullback V.1.hom

/-- The base change of a chart along a morphism of representable spaces is a fibre product of
schemes. -/
theorem isPullback_representedChart_schemes (V : SmallEtale B S hS (yoneda.obj T)) :
    IsPullback (hg.snd V.1.hom).left (yonedaEquiv (hg.fst V.1.hom)).left
      (yonedaEquiv V.1.hom).left g.left := by
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.forget B S hS) := inferInstance
  exact ((isPullback_representedChart B S hS g hg V).map (BigFppfOver.forget B S hS)).flip

/-- The isomorphism of `representedSmallEtaleBaseChangeIso` on a chart. -/
noncomputable def representedSmallEtaleBaseChangeComponent
    (V : SmallEtale B S hS (yoneda.obj T)) :
    (smallBaseChange B S hS (representedSpaceMap B S hS g) hg ⋙
        (representedSmallEtaleEquivalence B S hS T').functor).obj V ≅
      ((representedSmallEtaleEquivalence B S hS T).functor ⋙
        _root_.AlgebraicGeometry.smallEtaleBaseChange (associatedBigEtaleSite B) g.left).obj V :=
  ObjectProperty.isoMk _ (Over.isoMk
    ((isPullback_representedChart_schemes B S hS g hg V).isoIsPullback _ _
      (IsPullback.of_hasPullback (yonedaEquiv V.1.hom).left g.left))
    ((isPullback_representedChart_schemes B S hS g hg V).isoIsPullback_hom_snd _ _ _))

/-- The morphism of schemes of `representedSmallEtaleBaseChangeComponent`. -/
theorem representedSmallEtaleBaseChangeComponent_hom
    (V : SmallEtale B S hS (yoneda.obj T)) :
    (representedSmallEtaleBaseChangeComponent B S hS g hg V).hom.hom.left =
      ((isPullback_representedChart_schemes B S hS g hg V).isoIsPullback _ _
        (IsPullback.of_hasPullback (yonedaEquiv V.1.hom).left g.left)).hom := rfl

/-- The base change of a morphism of charts, over `S`. -/
noncomputable abbrev representedChartHom
    {V W : SmallEtale B S hS (yoneda.obj T)} (k : V ⟶ W) :
    hg.pullback V.1.hom ⟶ hg.pullback W.1.hom :=
  hg.lift (hg.fst V.1.hom) (hg.snd V.1.hom ≫ k.hom.left)
    (representablePullback_lift_cond B S hS (representedSpaceMap B S hS g) hg k)

/-- A morphism of charts of `yoneda.obj T` is a morphism over `T`. -/
theorem representedChart_w {V W : SmallEtale B S hS (yoneda.obj T)} (k : V ⟶ W) :
    k.hom.left.left ≫ (yonedaEquiv W.1.hom).left = (yonedaEquiv V.1.hom).left := by
  have h : k.hom.left ≫ yonedaEquiv W.1.hom = yonedaEquiv V.1.hom := yoneda.map_injective <| by
    rw [Functor.map_comp, yoneda_map_yonedaEquiv B S hS, yoneda_map_yonedaEquiv B S hS]
    exact CostructuredArrow.w k.hom
  exact congrArg (fun z : V.1.left ⟶ T ↦ z.left) h

/-- The base change of a morphism of charts, on fibre products of schemes. -/
noncomputable abbrev representedPullbackMap
    {V W : SmallEtale B S hS (yoneda.obj T)} (k : V ⟶ W) :
    pullback (yonedaEquiv V.1.hom).left g.left ⟶
      pullback (yonedaEquiv W.1.hom).left g.left :=
  pullback.lift (pullback.fst (yonedaEquiv V.1.hom).left g.left ≫ k.hom.left.left)
    (pullback.snd (yonedaEquiv V.1.hom).left g.left)
    ((Category.assoc _ _ _).trans
      ((congrArg (fun z ↦ pullback.fst (yonedaEquiv V.1.hom).left g.left ≫ z)
        (representedChart_w B S hS k)).trans pullback.condition))

/-- The morphism `representedChartHom` is compatible with the projections to the charts. -/
theorem representedChartHom_comp_snd
    {V W : SmallEtale B S hS (yoneda.obj T)} (k : V ⟶ W) :
    (representedChartHom B S hS g hg k).left ≫ (hg.snd W.1.hom).left =
      (hg.snd V.1.hom).left ≫ k.hom.left.left :=
  congrArg (fun z : hg.pullback V.1.hom ⟶ W.1.left ↦ z.left)
    (smallBaseChange_map_snd B S hS (representedSpaceMap B S hS g) hg k)

/-- The morphism `representedChartHom` is compatible with the projections to `T'`. -/
theorem representedChartHom_comp_fst
    {V W : SmallEtale B S hS (yoneda.obj T)} (k : V ⟶ W) :
    (representedChartHom B S hS g hg k).left ≫ (yonedaEquiv (hg.fst W.1.hom)).left =
      (yonedaEquiv (hg.fst V.1.hom)).left := by
  have h : representedChartHom B S hS g hg k ≫ yonedaEquiv (hg.fst W.1.hom) =
      yonedaEquiv (hg.fst V.1.hom) := yoneda.map_injective <| by
    rw [Functor.map_comp, yoneda_map_yonedaEquiv B S hS, yoneda_map_yonedaEquiv B S hS]
    exact hg.lift_fst _ _ _
  exact congrArg (fun z : hg.pullback V.1.hom ⟶ T' ↦ z.left) h

/-- The isomorphisms `representedSmallEtaleBaseChangeComponent` are natural. -/
theorem representedSmallEtaleBaseChange_naturality
    {V W : SmallEtale B S hS (yoneda.obj T)} (k : V ⟶ W) :
    (representedChartHom B S hS g hg k).left ≫
        ((isPullback_representedChart_schemes B S hS g hg W).isoIsPullback _ _
          (IsPullback.of_hasPullback (yonedaEquiv W.1.hom).left g.left)).hom =
      ((isPullback_representedChart_schemes B S hS g hg V).isoIsPullback _ _
          (IsPullback.of_hasPullback (yonedaEquiv V.1.hom).left g.left)).hom ≫
        representedPullbackMap B S hS g k := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, IsPullback.isoIsPullback_hom_fst, representedChartHom_comp_snd,
      Category.assoc, representedPullbackMap, pullback.lift_fst, ← Category.assoc,
      IsPullback.isoIsPullback_hom_fst]
  · rw [Category.assoc, IsPullback.isoIsPullback_hom_snd, representedChartHom_comp_fst,
      Category.assoc, representedPullbackMap, pullback.lift_snd,
      IsPullback.isoIsPullback_hom_snd]

/-- The base change of the charts of a representable space is that of schemes. -/
noncomputable def representedSmallEtaleBaseChangeIso :
    smallBaseChange B S hS (representedSpaceMap B S hS g) hg ⋙
        (representedSmallEtaleEquivalence B S hS T').functor ≅
      (representedSmallEtaleEquivalence B S hS T).functor ⋙
        _root_.AlgebraicGeometry.smallEtaleBaseChange (associatedBigEtaleSite B) g.left :=
  NatIso.ofComponents (representedSmallEtaleBaseChangeComponent B S hS g hg) fun k ↦
    ObjectProperty.hom_ext _
      (Over.OverMorphism.ext (representedSmallEtaleBaseChange_naturality B S hS g hg k))

end RepresentedBaseChange

end AlgebraicGeometry.Space

end
