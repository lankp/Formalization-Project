/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SystemUniqueness/Basic.lean,
StacksFrontier/AlgebraicGeometry/Limits/FlatImageSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.LimitsOfSchemes.GoodDiagramLimit.Reduction

/-!
# Good diagrams from models of a morphism

Let `X` and `Y` be quasi-separated and of finite type over a limit of Noetherian schemes with affine
transition morphisms. A model of a morphism `X ⟶ Y` over the model of a good diagram for `Y` gives a
good diagram for `X` (compare [Stacks, Tag 0CNT]).

## Main definitions

* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.ofStage`: the good diagram whose model is
  the scheme-theoretic image at a stage.
* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.ofModel`: the good diagram for `X` from a
  model of `X ⟶ Y`.

## References

* [Stacks Project, Tag 0CNT](https://stacks.math.columbia.edu/tag/0CNT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]
  {D : LimitNoetherianSituation.{v, u} I}

namespace GoodDiagram

variable {X : Scheme.{u}} {f : X ⟶ D.limitScheme} (G : GoodDiagram D f)

/-- The embedding of the scheme-theoretic image at a stage is a closed immersion. -/
instance isClosedImmersion_stageMap_imageι (j : Over (op G.index)) :
    IsClosedImmersion (G.stageMap j).imageι :=
  inferInstance

/-- The embedding of the scheme-theoretic image at a stage is quasi-compact. -/
instance quasiCompact_stageMap_imageι (j : Over (op G.index)) :
    QuasiCompact (G.stageMap j).imageι :=
  inferInstance

/-- The embedding of the scheme-theoretic image at a stage is separated. -/
instance isSeparated_stageMap_imageι (j : Over (op G.index)) :
    IsSeparated (G.stageMap j).imageι :=
  inferInstance

/-- The embedding of the scheme-theoretic image at a stage is affine. -/
instance isAffineHom_stageMap_imageι (j : Over (op G.index)) :
    IsAffineHom (G.stageMap j).imageι :=
  inferInstance

/-- The model of a good diagram is quasi-compact. -/
instance compactSpace_model : CompactSpace G.W :=
  QuasiCompact.compactSpace_of_compactSpace G.modelMap

/-- The model of a good diagram is Noetherian. -/
instance isNoetherian_model : IsNoetherian G.W where
  __ := LocallyOfFiniteType.isLocallyNoetherian G.modelMap

/-- The model morphism of a good diagram is quasi-separated. -/
instance quasiSeparated_modelMap : QuasiSeparated G.modelMap :=
  QuasiSeparated.of_quasiSeparatedSpace _

/-- Each base change of the model is quasi-compact. -/
instance compactSpace_stageTarget (j : Over (op G.index)) : CompactSpace (G.stageTarget j) :=
  have : CompactSpace G.modelOver.left := G.compactSpace_model
  compactSpace_baseChangeDiagram_obj D.system (op G.index) G.modelOver j

/-- Each stage of the image system is quasi-compact. -/
instance compactSpace_imageSystem_obj (j : Over (op G.index)) :
    CompactSpace (G.imageSystem.obj j) :=
  @QuasiCompact.compactSpace_of_compactSpace _ _ (G.stageMap j).imageι
    (G.quasiCompact_stageMap_imageι j) (G.compactSpace_stageTarget j)

end GoodDiagram

end AlgebraicGeometry.LimitNoetherianSituation

namespace AlgebraicGeometry

/-! ### Scheme-theoretic images under flat base change -/

section ImageFlat

/-- The square of base changes induced by a cartesian square is cartesian. -/
lemma isPullback_induced_baseChange
    {S B W Z Y X : Scheme.{u}} (s : S ⟶ B) (m : W ⟶ B)
    (p : Y ⟶ S) (y : Y ⟶ W) (q : Z ⟶ W)
    (a : X ⟶ Z) (f : X ⟶ Y)
    (hy : p ≫ s = y ≫ m) (hx : a ≫ q = f ≫ y)
    (h : IsPullback a f q y) :
    IsPullback
      (pullback.lift (f ≫ p) a (by
        calc
          (f ≫ p) ≫ s = f ≫ (p ≫ s) := Category.assoc _ _ _
          _ = f ≫ (y ≫ m) := by rw [hy]
          _ = (f ≫ y) ≫ m := (Category.assoc _ _ _).symm
          _ = (a ≫ q) ≫ m := by rw [hx]
          _ = a ≫ q ≫ m := Category.assoc _ _ _))
      f
      (pullback.lift (pullback.fst s (q ≫ m))
        (pullback.snd s (q ≫ m) ≫ q) (by
          rw [Category.assoc, ← pullback.condition]))
      (pullback.lift p y hy) := by
  apply IsPullback.mk' (by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
    · simp only [Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, pullback.lift_snd]
      exact hx)
  · intro T l l' hl hl'
    refine h.hom_ext ?_ hl'
    have := congrArg (· ≫ pullback.snd s (q ≫ m)) hl
    simpa only [Category.assoc, pullback.lift_snd] using this
  · intro T c b hbc
    have hc : (c ≫ pullback.snd s (q ≫ m)) ≫ q = b ≫ y := by
      have := congrArg (· ≫ pullback.snd s m) hbc
      simpa only [Category.assoc, pullback.lift_snd] using this
    refine ⟨h.lift (c ≫ pullback.snd s (q ≫ m)) b hc, ?_, h.lift_snd _ _ _⟩
    apply pullback.hom_ext
    · have hb : b ≫ p = c ≫ pullback.fst s (q ≫ m) := by
        have := congrArg (· ≫ pullback.fst s m) hbc
        simpa only [Category.assoc, pullback.lift_fst] using this.symm
      simp only [Category.assoc, pullback.lift_fst, h.lift_snd_assoc, hb]
    · simp only [Category.assoc, pullback.lift_snd, h.lift_fst]

end ImageFlat

namespace LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-! ### Replacing a good diagram by one of its stages -/

/-- The projection of `X` to the stage `j` factors through its scheme-theoretic image there. -/
private theorem GoodDiagram.comp_π_app_eq {D : LimitNoetherianSituation.{v, u} I} {X : Scheme.{u}}
    {p : X ⟶ D.limitScheme} (G : GoodDiagram D p) (j : Over (op G.index)) :
    p ≫ D.limitCone.π.app j.left = (G.stageMap j).toImage ≫ (G.stageMap j).imageι ≫
      pullback.fst (D.system.map j.hom) G.modelMap := by
  rw [Scheme.Hom.toImage_imageι_assoc]
  exact (pullback.lift_fst _ _ _).symm

/-- `X` is a closed subscheme of the base change to the limit of its scheme-theoretic image at the
stage `j`. -/
private theorem GoodDiagram.isClosedImmersion_lift_toImage {D : LimitNoetherianSituation.{v, u} I}
    {X : Scheme.{u}} {p : X ⟶ D.limitScheme}
    (G : GoodDiagram D p) (j : Over (op G.index)) :
    IsClosedImmersion (pullback.lift p (G.stageMap j).toImage (G.comp_π_app_eq j)) := by
  let q := G.stageMap j
  let b := q.imageι ≫ pullback.fst (D.system.map j.hom) G.modelMap
  let π (i : Iᵒᵖ) := D.limitCone.π.app i
  let a : pullback (π j.left) b ⟶ pullback (π (op G.index)) G.modelMap :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ q.imageι ≫ pullback.snd _ _) (by
      rw [Category.assoc, Category.assoc, ← pullback.condition]
      change pullback.fst _ _ ≫ π (op G.index) = pullback.snd _ _ ≫ b ≫ D.system.map j.hom
      rw [← pullback.condition_assoc, D.limitCone.w j.hom])
  have hπ (i : Iᵒᵖ) : IsAffineHom (π i) := D.isAffineHom_limitCone_π i
  have : IsAffineHom (pullback.snd (π j.left) b) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (π j.left) b) (hπ j.left)
  have : IsAffineHom (pullback.snd (D.system.map j.hom) G.modelMap) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (D.system.map j.hom) G.modelMap)
      (D.transition_affine j.hom)
  have : IsAffineHom (pullback.snd (π (op G.index)) G.modelMap) :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback (π (op G.index)) G.modelMap) (hπ _)
  have : IsAffineHom (a ≫ pullback.snd _ _) := by
    rw [pullback.lift_snd]
    infer_instance
  have : IsAffineHom a := IsAffineHom.of_comp a (pullback.snd _ _)
  let l := pullback.lift p q.toImage (G.comp_π_app_eq j)
  have hla : l ≫ a = G.induced := by
    apply pullback.hom_ext
    · simp only [l, a, Category.assoc, pullback.lift_fst]
      exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
    · simp only [l, a, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, pullback.lift_snd, ← Category.assoc, Scheme.Hom.toImage_imageι]
      exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
  have : IsClosedImmersion (l ≫ a) := hla ▸ G.isClosedImmersion
  exact IsClosedImmersion.of_comp l a

/-- The good diagram obtained from `G` by taking its scheme-theoretic image at the stage `j` as the
new model. Its image system is that of `G` above `j`. -/
noncomputable def GoodDiagram.ofStage {D : LimitNoetherianSituation.{v, u} I}
    [FinallySmall.{u} I] {X : Scheme.{u}} {p : X ⟶ D.limitScheme} [QuasiCompact p]
    (G : GoodDiagram D p) (j : Over (op G.index)) : GoodDiagram D p where
  index := unop j.left
  W := (G.stageMap j).image
  modelMap := (G.stageMap j).imageι ≫ pullback.fst (D.system.map j.hom) G.modelMap
  toModel := (G.stageMap j).toImage
  commutes := by exact G.comp_π_app_eq j
  locallyOfFiniteType :=
    have := G.locallyOfFiniteType
    inferInstance
  quasiCompact :=
    have := G.quasiCompact
    inferInstance
  isClosedImmersion := by exact G.isClosedImmersion_lift_toImage j

end LimitNoetherianSituation

namespace LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-! ### The good diagram and the morphism of systems attached to a model -/

section Model

variable {D : LimitNoetherianSituation.{v, u} I}
  {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}

/-- The good diagram for `X` obtained from a model `Z ⟶ H.W` of `f : X ⟶ Y` over the model of a good
diagram `H` for `Y`: its model is `Z ⟶ H.W ⟶ S_i`. -/
noncomputable def GoodDiagram.ofModel
    (f : X ⟶ Y) (hf : f ≫ pY = pX) (H : GoodDiagram D pY)
    (Z : Over H.W) (hZ : FinitePresentation Z.hom)
    (e : Over.mk f ≅ (Over.pullback H.toModel).obj Z) : GoodDiagram D pX := by
  let a : X ⟶ Z.left := e.hom.left ≫ pullback.fst Z.hom H.toModel
  have ha : a ≫ Z.hom = f ≫ H.toModel := by
    have he : e.hom.left ≫ pullback.snd Z.hom H.toModel = f := e.hom.w
    dsimp [a]
    rw [Category.assoc, pullback.condition, ← Category.assoc, he]
  have hm : pX ≫ D.limitCone.π.app (op H.index) =
      a ≫ (Z.hom ≫ H.modelMap) := by
    rw [← hf, Category.assoc, H.commutes, reassoc_of% ha]
  have hp : IsPullback a f Z.hom H.toModel :=
    IsPullback.of_iso_pullback (CommSq.mk ha) ((Over.forget Y).mapIso e) rfl e.hom.w
  have hpb := isPullback_induced_baseChange
    (D.limitCone.π.app (op H.index)) H.modelMap pY H.toModel Z.hom
    a f H.commutes ha hp
  have hclosed : IsClosedImmersion (pullback.lift pX a hm) := by
    have hs := MorphismProperty.of_isPullback hpb.flip H.isClosedImmersion
    simpa only [hf] using hs
  let _ : LocallyOfFinitePresentation Z.hom := hZ.1
  let _ : QuasiCompact Z.hom := hZ.2.1
  let _ : LocallyOfFiniteType H.modelMap := H.locallyOfFiniteType
  let _ : QuasiCompact H.modelMap := H.quasiCompact
  exact {
    index := H.index
    W := Z.left
    modelMap := Z.hom ≫ H.modelMap
    toModel := a
    commutes := hm
    locallyOfFiniteType := inferInstance
    quasiCompact := inferInstance
    isClosedImmersion := hclosed }

end Model

end LimitNoetherianSituation

end AlgebraicGeometry
