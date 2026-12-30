/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidInSpacesOfComposable.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.More.PointwiseComposition
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Mathlib.CategoryTheory.Groupoid
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Building a groupoid in algebraic spaces from a composition law on composable pairs

A `AlgebraicGeometry.GroupoidInAlgebraicSpaces` (Stacks 043W) asks for its composition as a
morphism out of the *chosen* fibre product `AlgebraicGeometry.AlgebraicSpaces.fiberProduct` of the
source and target maps, while the object it is naturally defined on is the presheaf
`Deformation.composableArrows` of composable pairs of arrows, which is the pointwise fibre
product. The two are compared by `AlgebraicGeometry.composableToPullback`, and the structure's
pointwise groupoid condition is stated through that comparison. So a composition law given on
composable pairs cannot be fed to the structure without knowing that the comparison is invertible.

This file supplies what is missing, and then the resulting constructor.

* The presheaf of composable pairs, with its two projections, *is* a fibre product
  (`AlgebraicGeometry.isLimitComposablePullbackCone`), so `composableToPullback` is an isomorphism.
* Hence a composition law `c` on composable pairs determines a morphism
  `AlgebraicGeometry.compOfComposable` out of the chosen fibre product whose composite with the
  comparison is `c` again.
* `AlgebraicGeometry.GroupoidInAlgebraicSpaces.ofComposable` then builds a groupoid in algebraic
  spaces over the **final** algebraic space `AlgebraicGeometry.Space.terminalSpace`, where the two
  structure morphisms to the base and the three conditions that they are respected are unique and
  hence free.

A groupoid in algebraic spaces over the final algebraic space is what Stacks 04T4 parts (4) and
(5) build out of the self-intersection of an algebraic-space-valued point of an algebraic stack:
its spaces of objects and arrows are prescribed, so `objects` and `arrows` have to come out
*equal* — not merely isomorphic — to the given ones, which is why the constructor takes them as
arguments and makes them structure fields rather than producing them.

## Main definitions

* `AlgebraicGeometry.composableFst` and `AlgebraicGeometry.composableSnd`: the two projections of
  the presheaf of composable pairs of arrows.
* `AlgebraicGeometry.composableArrowsIsoPullback`: the comparison of the presheaf of composable
  pairs with the chosen fibre product, as an isomorphism.

## Main results

* `AlgebraicGeometry.isLimitComposablePullbackCone`: the presheaf of composable pairs of arrows is
  a fibre product of the source and target maps.
* `Deformation.PointwiseGroupoid.isPullback_comp_snd`: for a pointwise groupoid, composition and
  the second projection out of the composable pairs form a cartesian square of sets with two
  copies of the source map.
* `AlgebraicGeometry.Space.isPullback_comp_source`: **Stacks 043Z**, the lower right square of
  the composition diagram of a groupoid in algebraic spaces is cartesian.
* `AlgebraicGeometry.Space.isPullback_fst_comp`: **Stacks 043Z**, the triangle on top of the
  composition diagram of a groupoid in algebraic spaces, read as a square, is cartesian.

## Implementation notes

The groupoid structure produced by `Deformation.PointwiseGroupoid.ofIndexing` is the category
induced on the object set by the indexing map, written out rather than taken from Mathlib's
`CategoryTheory.InducedCategory`: the field `Deformation.PointwiseGroupoid.arrowEquiv` is about
the morphisms of the groupoid being constructed, and with the induced category the elaborator does
not reduce those to the morphisms of the indexing groupoid, so the identification cannot be
supplied. Written out, the `Hom` field *is* `index x ⟶ index y` and the identification goes in
directly. Everything else is inherited from the indexing groupoid, so nothing beyond the
identification is chosen.

## References

* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
* [Stacks Project, Tag 043W](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Tag 043Z](https://stacks.math.columbia.edu/tag/043Z)
* [Stacks Project, Tag 06K3](https://stacks.math.columbia.edu/tag/06K3)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace Deformation.PointwiseGroupoid

universe w u'

variable {U R : Type w} {source target : R → U}
  {comp : { p : R × R // source p.1 = target p.2 } → R}

/-- Composition and the second projection out of the set of composable pairs form a cartesian
square with two copies of the source map: a composable pair is determined by its second arrow
together with its composite, and every pair of an arrow and a composite with matching sources
arises from one — the first arrow being the composite followed by the inverse of the second. -/
@[sga "3 V 1.2" "(2)"]
theorem isPullback_comp_snd (H : PointwiseGroupoid source target comp) :
    IsPullback (C := Type w) (TypeCat.ofHom comp)
      (TypeCat.ofHom fun p : { p : R × R // source p.1 = target p.2 } => p.1.2)
      (TypeCat.ofHom source) (TypeCat.ofHom source) := by
  classical
  let _inst := H.groupoid
  rw [Limits.Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · ext p
    exact H.source_comp p.1.1 p.1.2 p.2
  · rintro ⟨⟨a, b⟩, hab⟩ ⟨⟨a', b'⟩, hab'⟩ ⟨hcomp, hsnd⟩
    change b = b' at hsnd
    subst hsnd
    change comp ⟨(a, b), hab⟩ = comp ⟨(a', b), hab'⟩ at hcomp
    have ht : target a = target a' :=
      (H.target_comp a b hab).symm.trans ((congrArg target hcomp).trans (H.target_comp a' b hab'))
    let β : source b ⟶ target b := (H.arrowEquiv (source b) (target b)).symm ⟨b, rfl, rfl⟩
    let α : target b ⟶ target a := (H.arrowEquiv (target b) (target a)).symm ⟨a, hab, rfl⟩
    let α' : target b ⟶ target a := (H.arrowEquiv (target b) (target a)).symm ⟨a', hab', ht.symm⟩
    have hcat : β ≫ α = β ≫ α' := by
      apply (H.arrowEquiv (source b) (target a)).injective
      apply Subtype.ext
      calc (H.arrowEquiv (source b) (target a) (β ≫ α)).1 = comp ⟨(a, b), hab⟩ := by
            simpa [α, β] using H.comp_eq β α
        _ = comp ⟨(a', b), hab'⟩ := hcomp
        _ = (H.arrowEquiv (source b) (target a) (β ≫ α')).1 := by
            simpa [α', β] using (H.comp_eq β α').symm
    have ha : a = a' := by
      simpa [α, α'] using
        congrArg (fun f => (H.arrowEquiv (target b) (target a) f).1) ((cancel_epi β).1 hcat)
    exact Subtype.ext (Prod.ext ha rfl)
  · intro d b hdb
    change source d = source b at hdb
    let β : source b ⟶ target b := (H.arrowEquiv (source b) (target b)).symm ⟨b, rfl, rfl⟩
    let γ : source b ⟶ target d := (H.arrowEquiv (source b) (target d)).symm ⟨d, hdb, rfl⟩
    let α : target b ⟶ target d := Groupoid.inv β ≫ γ
    refine ⟨⟨((H.arrowEquiv (target b) (target d) α).1, b),
      (H.arrowEquiv (target b) (target d) α).2.1⟩, ?_, rfl⟩
    calc comp ⟨((H.arrowEquiv (target b) (target d) α).1, b), _⟩
          = (H.arrowEquiv (source b) (target d) (β ≫ α)).1 := by
            simpa [β] using (H.comp_eq β α).symm
      _ = (H.arrowEquiv (source b) (target d) γ).1 :=
            congrArg (fun f => (H.arrowEquiv (source b) (target d) f).1)
              (by simp [α, ← Category.assoc])
      _ = d := by simp [γ]

end Deformation.PointwiseGroupoid

namespace AlgebraicGeometry

universe u

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}

/-- Two equal morphisms of set-valued presheaves agree at every point. -/
theorem natTrans_app_congr {F G : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} {a b : F ⟶ G}
    (h : a = b) (T : (BigFppfOver C S hS)ᵒᵖ) (x : F.obj T) : a.app T x = b.app T x := by
  subst h
  rfl

section Composable

variable {U R : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (s t : R ⟶ U)

/-- The first projection of the presheaf of composable pairs of arrows. -/
def composableFst : Deformation.composableArrows U R s t ⟶ R where
  app _ := ↾ fun p => p.1.1
  naturality := by intros; rfl

/-- The second projection of the presheaf of composable pairs of arrows. -/
def composableSnd : Deformation.composableArrows U R s t ⟶ R where
  app _ := ↾ fun p => p.1.2
  naturality := by intros; rfl

/-- The first projection sends a composable pair to its first arrow. -/
@[simp]
theorem composableFst_app (T : (BigFppfOver C S hS)ᵒᵖ)
    (p : (Deformation.composableArrows U R s t).obj T) :
    (composableFst s t).app T p = p.1.1 := rfl

/-- The second projection sends a composable pair to its second arrow. -/
@[simp]
theorem composableSnd_app (T : (BigFppfOver C S hS)ᵒᵖ)
    (p : (Deformation.composableArrows U R s t).obj T) :
    (composableSnd s t).app T p = p.1.2 := rfl

/-- The first arrow of the restriction of a composable pair is the restriction of its first
arrow. -/
@[simp]
theorem composableArrows_map_fst {T T' : (BigFppfOver C S hS)ᵒᵖ} (g : T ⟶ T')
    (p : (Deformation.composableArrows U R s t).obj T) :
    (((Deformation.composableArrows U R s t).map g) p).1.1 = R.map g p.1.1 := rfl

/-- The second arrow of the restriction of a composable pair is the restriction of its second
arrow. -/
@[simp]
theorem composableArrows_map_snd {T T' : (BigFppfOver C S hS)ᵒᵖ} (g : T ⟶ T')
    (p : (Deformation.composableArrows U R s t).obj T) :
    (((Deformation.composableArrows U R s t).map g) p).1.2 = R.map g p.1.2 := rfl

/-- The two projections of the presheaf of composable pairs equalize source and target. -/
theorem composableFst_comp_source :
    composableFst s t ≫ s = composableSnd s t ≫ t := by
  ext T p
  exact p.2

/-- The presheaf of composable pairs of arrows, with its two projections, is a fibre product of
the source and target maps. Limits of set-valued presheaves are computed pointwise and a
composable pair is by definition a pair of arrows whose source and target agree. -/
noncomputable def isLimitComposablePullbackCone :
    IsLimit (PullbackCone.mk (composableFst s t) (composableSnd s t)
      (composableFst_comp_source s t)) :=
  PullbackCone.IsLimit.mk _
    (fun c =>
      { app := fun T => ↾ fun w =>
          ⟨(c.fst.app T w, c.snd.app T w), by
            simpa using natTrans_app_congr c.condition T w⟩
        naturality := by
          intro T T' g
          ext w
          refine Subtype.ext (Prod.ext ?_ ?_) <;> simp })
    (fun c => by ext T w; rfl)
    (fun c => by ext T w; rfl)
    (fun c m h₁ h₂ => by
      ext T w
      refine Subtype.ext (Prod.ext ?_ ?_)
      · simpa using natTrans_app_congr h₁ T w
      · simpa using natTrans_app_congr h₂ T w)

/-- The comparison `AlgebraicGeometry.composableToPullback` followed by the first projection of
the chosen fibre product is the first projection of the presheaf of composable pairs. -/
@[simp]
theorem composableToPullback_comp_pullbackFst :
    composableToPullback s t ≫ pullback.fst s t = composableFst s t :=
  pullback.lift_fst _ _ _

/-- The comparison `AlgebraicGeometry.composableToPullback` followed by the second projection of
the chosen fibre product is the second projection of the presheaf of composable pairs. -/
@[simp]
theorem composableToPullback_comp_pullbackSnd :
    composableToPullback s t ≫ pullback.snd s t = composableSnd s t :=
  pullback.lift_snd _ _ _

/-- The comparison of the chosen fibre product of the source and target maps with the presheaf of
composable pairs of arrows, in the direction opposite to
`AlgebraicGeometry.composableToPullback`. -/
noncomputable def pullbackToComposable :
    pullback s t ⟶ Deformation.composableArrows U R s t :=
  PullbackCone.IsLimit.lift (isLimitComposablePullbackCone s t)
    (pullback.fst s t) (pullback.snd s t) pullback.condition

/-- The comparison `AlgebraicGeometry.pullbackToComposable` followed by the first projection of
the presheaf of composable pairs is the first projection of the chosen fibre product. -/
@[simp]
theorem pullbackToComposable_comp_composableFst :
    pullbackToComposable s t ≫ composableFst s t = pullback.fst s t :=
  PullbackCone.IsLimit.lift_fst _ _ _ _

/-- The comparison `AlgebraicGeometry.pullbackToComposable` followed by the second projection of
the presheaf of composable pairs is the second projection of the chosen fibre product. -/
@[simp]
theorem pullbackToComposable_comp_composableSnd :
    pullbackToComposable s t ≫ composableSnd s t = pullback.snd s t :=
  PullbackCone.IsLimit.lift_snd _ _ _ _

/-- `AlgebraicGeometry.pullbackToComposable` is a left inverse of
`AlgebraicGeometry.composableToPullback`. -/
@[simp]
theorem composableToPullback_comp_pullbackToComposable :
    composableToPullback s t ≫ pullbackToComposable s t = 𝟙 _ := by
  refine PullbackCone.IsLimit.hom_ext (isLimitComposablePullbackCone s t) ?_ ?_
  · change (composableToPullback s t ≫ pullbackToComposable s t) ≫ composableFst s t =
      𝟙 _ ≫ composableFst s t
    rw [Category.assoc, pullbackToComposable_comp_composableFst,
      composableToPullback_comp_pullbackFst, Category.id_comp]
  · change (composableToPullback s t ≫ pullbackToComposable s t) ≫ composableSnd s t =
      𝟙 _ ≫ composableSnd s t
    rw [Category.assoc, pullbackToComposable_comp_composableSnd,
      composableToPullback_comp_pullbackSnd, Category.id_comp]

/-- `AlgebraicGeometry.pullbackToComposable` is a right inverse of
`AlgebraicGeometry.composableToPullback`. -/
@[simp]
theorem pullbackToComposable_comp_composableToPullback :
    pullbackToComposable s t ≫ composableToPullback s t = 𝟙 _ := by
  refine pullback.hom_ext ?_ ?_ <;> simp

/-- The presheaf of composable pairs of arrows is isomorphic to the chosen fibre product of the
source and target maps, by the canonical comparison. -/
noncomputable def composableArrowsIsoPullback :
    Deformation.composableArrows U R s t ≅ pullback s t where
  hom := composableToPullback s t
  inv := pullbackToComposable s t

/-- The comparison of the presheaf of composable pairs with the chosen fibre product is an
isomorphism. -/
instance isIso_composableToPullback : IsIso (composableToPullback s t) :=
  (composableArrowsIsoPullback s t).isIso_hom

end Composable

namespace Space

/-- A square in a space-valued category is cartesian if its underlying square of presheaves is. -/
private theorem isPullback_of_hom {X Y Z W : AlgebraicSpaces C S hS} {f : X ⟶ Y} {g : X ⟶ Z}
    {h : Y ⟶ W} {i : Z ⟶ W} (H : IsPullback f.hom g.hom h.hom i.hom) : IsPullback f g h i :=
  IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ H.w) H

add_to_stacks 043Z "lower_left" AlgebraicGeometry.AlgebraicSpaces.isPullback_fiberProduct

/-- For a groupoid in algebraic spaces, composition and the second projection out of the space of
composable pairs of arrows form a cartesian square with two copies of the source map: a
composable pair is determined by its second arrow together with its composite, and every arrow
and composite with matching sources arise from one, the first arrow of the pair being the
composite preceded by the inverse of the second. -/
@[stacks 043Z "lower_right",
  stacks 04P9 "the lower-right square",
  stacks 0450 "the lower-left square for composition",
  stacks 0451 "the upper of the two lower left squares is cartesian"]
theorem isPullback_comp_source {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B) :
    IsPullback G.comp
      (ObjectProperty.homMk (pullback.snd G.source.hom G.target.hom) :
        AlgebraicSpaces.fiberProduct C S hS G.source G.target ⟶ G.arrows)
      G.source G.source := by
  have hcomposable : IsPullback
      (composableToPullback G.source.hom G.target.hom ≫ G.comp.hom)
      (composableSnd G.source.hom G.target.hom) G.source.hom G.source.hom :=
    IsPullback.of_forall_isPullback_app fun T =>
      (Classical.choice (G.pointwiseGroupoid T)).isPullback_comp_snd
  have hunderlying : IsPullback G.comp.hom
      (pullback.snd G.source.hom G.target.hom) G.source.hom G.source.hom :=
    hcomposable.of_iso (composableArrowsIsoPullback G.source.hom G.target.hom)
      (Iso.refl _) (Iso.refl _) (Iso.refl _) (Category.comp_id _)
      ((Category.comp_id _).trans
        (composableToPullback_comp_pullbackSnd G.source.hom G.target.hom).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact isPullback_of_hom hunderlying

/-- For a groupoid in algebraic spaces, the first projection out of the space of composable pairs
of arrows and composition form a cartesian square with two copies of the target map: a
composable pair is determined by its first arrow together with its composite, and every arrow
and composite with matching targets arise from one, the second arrow of the pair being the
composite preceded by the inverse of the first. -/
@[stacks 043Z "top_square",
  stacks 04P9 "the upper square"]
theorem isPullback_fst_comp {B : AlgebraicSpaces C S hS}
    (G : GroupoidInAlgebraicSpaces C S hS B) :
    IsPullback
      (ObjectProperty.homMk (pullback.fst G.source.hom G.target.hom) :
        AlgebraicSpaces.fiberProduct C S hS G.source G.target ⟶ G.arrows)
      G.comp G.target G.target := by
  have hcomposable : IsPullback (composableFst G.source.hom G.target.hom)
      (composableToPullback G.source.hom G.target.hom ≫ G.comp.hom)
      G.target.hom G.target.hom :=
    IsPullback.of_forall_isPullback_app fun T =>
      (Classical.choice (G.pointwiseGroupoid T)).isPullback_comp_fst
  have hunderlying : IsPullback (pullback.fst G.source.hom G.target.hom)
      G.comp.hom G.target.hom G.target.hom :=
    hcomposable.of_iso (composableArrowsIsoPullback G.source.hom G.target.hom)
      (Iso.refl _) (Iso.refl _) (Iso.refl _)
      ((Category.comp_id _).trans
        (composableToPullback_comp_pullbackFst G.source.hom G.target.hom).symm)
      (Category.comp_id _)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
      ((Category.comp_id _).trans (Category.id_comp _).symm)
  exact isPullback_of_hom hunderlying

end Space

end AlgebraicGeometry

end
