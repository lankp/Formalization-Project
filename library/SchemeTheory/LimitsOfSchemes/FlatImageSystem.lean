/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/FlatImageSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.AlgebraicGeometry.Morphisms.IsIso
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Limits
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Tactic.CategoryTheory.CategoryStar
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Flat
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.CategoryTheory.Filtered.Final
public import SchemeTheory.LimitsOfSchemes.SmallDominantIndex
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import SchemeTheory.LimitsOfSchemes.SystemUniqueness.Basic
public import SchemeTheory.LimitsOfSchemes.EventualLimitProperties.Basic
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
import SchemeTheory.LimitsOfSchemes.GoodDiagramLimit.Reduction
import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import SchemeTheory.GroupoidSchemes.IdealSheafComap
import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
import SchemeTheory.LimitsOfSchemes.ImageSystemLimit

/-!
# Flat morphisms of the image systems of good diagrams

Let `S = lim S_i` be the limit of a directed inverse system of Noetherian schemes with affine
transition morphisms, let `X ⟶ S` and `Y ⟶ S` be quasi-separated and of finite type, and let
`f : X ⟶ Y` be a morphism over `S` which is flat and of finite presentation. Given good diagrams
for `X ⟶ S` and `Y ⟶ S` (Tag 0CNN) and a morphism `F` of the associated systems of
scheme-theoretic images inducing `f` (Tag 0CNR), this file proves that on a sufficiently late
tail the stage morphisms are flat, the transition squares are cartesian, and the square comparing
`f` with each late stage morphism is cartesian.  This is Stacks Tag 0CNT.

## Main definitions

* `AlgebraicGeometry.LimitDescent.HasFinitePresentationModels`: Stacks Tag 01ZM part (1) -- the
  essential-surjectivity half of Tag 0EY1 -- as an explicit hypothesis.  See *The missing input*
  below.
* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.ofStage`: the good diagram obtained from
  a good diagram by using its scheme-theoretic image at one stage as a new model, for a finally
  small index.
* `AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.ofModel`: the good diagram for `X`
  obtained from a model of `f` over the model of a good diagram for `Y`.
* `AlgebraicGeometry.LimitNoetherianSituation.MorphismAt.ofModel`: the morphism of image systems
  attached to such a model, whose stage morphisms are base changes of the model morphism.

## Main results

The three assertions of Tag 0CNT, in the namespace
`AlgebraicGeometry.LimitNoetherianSituation`:

The reduction to a `u`-small index that keeps the index universe of Tag 0CNT free is
`AlgebraicGeometry.exists_small_isLimit_whisker_of_isSchemeTheoreticallyDominant`, in
`SchemeTheory.LimitsOfSchemes.SmallDominantIndex`: an inverse limit of schemes affine and
scheme-theoretically dominant over a base stays a limit after restriction along a monotone map
from a `u`-small directed preorder, with no smallness hypothesis on the original index.

## The method

This is the proof of the source.  By Tag 01ZM part (1) the morphism `f`, being of finite
presentation, is the base change of a morphism `U ⟶ Y_i` of finite presentation over some stage
of the system of images of `Y`; after increasing `i` that morphism is flat as well, by Tag 04AI.
Replacing the good diagram used for `X` by the one coming from `X ⟶ U ⟶ S_i`
(`GoodDiagram.ofModel`), the stage schemes of `X` become the scheme-theoretic images of `X` in
`Y_{i'} ×_{Y_i} U`; since `U ⟶ Y_i` is flat and the image of `Y ⟶ Y_i` is all of `Y_i`, Tag 081I
identifies that image with `Y_{i'} ×_{Y_i} U` itself.  So for the replaced good diagram the three
assertions hold on the nose, and Tag 0CNS transports them to the given one, the comparison being
an isomorphism of systems at every late stage.

## The input from Tag 01ZM part (1)

The three main results of this file no longer carry Stacks Tag 01ZM part (1),
`AlgebraicGeometry.LimitDescent.HasFinitePresentationModels`, as a hypothesis: their proofs do
not use it.  They are not themselves tagged with `0CNT`.  That hypothesis is **now proved**, as
`AlgebraicGeometry.LimitDescent.exists_isPullback_of_finitePresentation` in
`SchemeTheory.LimitsOfSchemes.LimitDescentGlueing.Glueing`, and discharged as
`AlgebraicGeometry.LimitDescent.hasFinitePresentationModels`; the unconditional, tagged forms of
the three results are
`StacksFrontier.AlgebraicGeometry.Limits.FlatImageSystemModels`.

## Implementation notes

The reduction to a `u`-small index is the one point where this file does not follow the source.
Tag 01ZM is only available for an index essentially small in the universe of the schemes, while
Tag 0CNT is stated for an index type unrelated to it; so the system of images of `Y` has to be
replaced by a cofinal-enough `u`-small subsystem before Tag 01ZM can be applied.  That is
possible here without any smallness hypothesis, and for a reason specific to this situation: the
projections from `X` to its images are scheme-theoretically dominant, so on an affine open of the
base every stage injects into the limit, the limit of rings is the *union* of the images of the
stages, and a `u`-small family of stages already exhausts it.  Threading that through, the
cofinality condition that the Tag 0CNM family otherwise needs is not needed here, and the index
universe stays free.  No smallness hypothesis is carried by the main results either: the stage
replacement is taken in its smallness-free form
`AlgebraicGeometry.LimitNoetherianSituation.GoodDiagram.ofStageSmallnessFree`, the two
inputs from Tag 0CNR, through Tag 0CNS, are taken in their smallness-free forms
`AlgebraicGeometry.LimitNoetherianSituation.exists_eventual_iso_imageSystem'` and
`AlgebraicGeometry.LimitNoetherianSituation.eventually_natural_imageSystem_comparison'`, and the
projections out of the limit are affine by
`AlgebraicGeometry.EventualLimit.isAffineHom_π_app`, which is universe polymorphic in the
index.

## References

* [Stacks Project, Tag 0CNT](https://stacks.math.columbia.edu/tag/0CNT)
* [Stacks Project, Tag 01ZM](https://stacks.math.columbia.edu/tag/01ZM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry

/-! ### Flat models over a stage -/

namespace LimitDescent

/-- **Stacks Project, Tag 01ZM part (1)**, at an index type in the universe of the schemes: every
scheme of finite presentation over a cofiltered limit of quasi-compact, quasi-separated schemes
with affine transition morphisms is the base change of one of finite presentation over a stage.

This is the essential-surjectivity half of Tag 0EY1 and is not proved in this library; only its
affine case is, as
`AlgebraicGeometry.LimitDescent.exists_model_of_locallyOfFinitePresentation_of_isAffine`.  It is
stated here as a predicate so that the results depending on it carry it as a hypothesis rather
than an open goal.  It is an instance of the statement of Tag 01ZM part (1), so proving that
tag discharges it. -/
def HasFinitePresentationModels : Prop :=
  ∀ {J : Type u} [Category.{u} J] [IsCofiltered J] (D : J ⥤ Scheme.{u})
    [∀ {i j : J} (a : i ⟶ j), IsAffineHom (D.map a)]
    [∀ i : J, CompactSpace (D.obj i)] [∀ i : J, QuasiSeparatedSpace (D.obj i)]
    (c : Cone D), IsLimit c → ∀ (X : Over c.pt), FinitePresentation X.hom →
      ∃ (i : J) (Xᵢ : Over (D.obj i)), FinitePresentation Xᵢ.hom ∧
        Nonempty (X ≅ (Over.pullback (c.π.app i)).obj Xᵢ)

end LimitDescent

/-! ### Scheme-theoretic images under flat base change -/

section ImageFlat

/-- A square of base changes induced by a cartesian square is cartesian. -/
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

/-- The good diagram obtained from `G` by taking its scheme-theoretic image at the stage `j` as
the new model.  This is the replacement of the initial diagram described in Remark 0CNS: the
image system of `ofStage G j` is the restriction of that of `G` to the tail above `j`. -/
noncomputable def GoodDiagram.ofStage {D : LimitNoetherianSituation.{v, u} I}
    [FinallySmall.{u} I] {X : Scheme.{u}} {p : X ⟶ D.limitScheme} [QuasiCompact p]
    (G : GoodDiagram D p) (j : Over (op G.index)) : GoodDiagram D p := by
  let q := GoodDiagram.stageMap G j
  let b := q.imageι ≫ pullback.fst (D.system.map j.hom) G.modelMap
  have hb : p ≫ D.limitCone.π.app j.left = q.toImage ≫ b := by
    simp only [b, ← Category.assoc, Scheme.Hom.toImage_imageι]
    exact (pullback.lift_fst _ _ _).symm
  let l := pullback.lift p q.toImage hb
  let a : pullback (D.limitCone.π.app j.left) b ⟶
      pullback (D.limitCone.π.app (op G.index)) G.modelMap :=
    pullback.lift (pullback.fst _ _)
      (pullback.snd _ _ ≫ q.imageι ≫ pullback.snd _ _) (by
        rw [Category.assoc, Category.assoc, ← pullback.condition]
        change pullback.fst _ _ ≫ D.limitCone.π.app (op G.index) =
          pullback.snd _ _ ≫ b ≫ D.system.map j.hom
        rw [← pullback.condition_assoc, D.limitCone.w j.hom])
  let _ : IsAffineHom (D.limitCone.π.app j.left) := isAffineHom_π_of_finallySmall D j.left
  let _ : IsAffineHom (D.limitCone.π.app (op G.index)) :=
    isAffineHom_π_of_finallySmall D (op G.index)
  let _ : IsAffineHom (pullback.snd (D.limitCone.π.app j.left) b) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (D.limitCone.π.app j.left) b)
      (isAffineHom_π_of_finallySmall D j.left)
  let _ : IsAffineHom q.imageι := inferInstance
  let _ : IsAffineHom (pullback.snd (D.system.map j.hom) G.modelMap) :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (D.system.map j.hom) G.modelMap)
      (D.transition_affine j.hom)
  have : IsAffineHom (a ≫ pullback.snd _ _) := by
    rw [pullback.lift_snd]
    infer_instance
  have : IsAffineHom a := IsAffineHom.of_comp a (pullback.snd _ _)
  have hla : l ≫ a = G.induced := by
    apply pullback.hom_ext
    · simp only [l, a, Category.assoc, pullback.lift_fst]
    · simp only [l, a, Category.assoc, pullback.lift_snd]
      rw [← Category.assoc, pullback.lift_snd, ← Category.assoc,
        Scheme.Hom.toImage_imageι]
      exact pullback.lift_snd _ _ _
  have : IsClosedImmersion (l ≫ a) := hla ▸ G.isClosedImmersion
  let _ : LocallyOfFiniteType G.modelMap := G.locallyOfFiniteType
  let _ : QuasiCompact G.modelMap := G.quasiCompact
  exact {
    index := unop j.left
    W := q.image
    modelMap := b
    toModel := q.toImage
    commutes := hb
    locallyOfFiniteType := inferInstance
    quasiCompact := inferInstance
    isClosedImmersion := IsClosedImmersion.of_comp l a }

end LimitNoetherianSituation

namespace LimitNoetherianSituation

variable {I : Type v} [Preorder I] [Nonempty I] [IsDirected I (· ≤ ·)]

/-! ### The good diagram and the morphism of systems attached to a model -/

section Model

variable {D : LimitNoetherianSituation.{v, u} I}
  {X Y : Scheme.{u}} {pX : X ⟶ D.limitScheme} {pY : Y ⟶ D.limitScheme}

/-- The good diagram for `X` obtained from a model `Z ⟶ H.W` of `f : X ⟶ Y` over the model of a
good diagram `H` for `Y`: its model is `Z ⟶ H.W ⟶ S_i`. -/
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
