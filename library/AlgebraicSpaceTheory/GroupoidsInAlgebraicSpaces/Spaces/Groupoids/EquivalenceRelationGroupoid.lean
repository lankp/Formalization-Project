/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EquivalenceRelationGroupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import Preliminaries.Tags.StacksAttribute

/-!
# Equivalence relations extend uniquely to groupoids in algebraic spaces

Let `B` be an algebraic space over a scheme `S` of a big fppf site and let `U` and `R` be
algebraic spaces over `B`. An equivalence relation `j : R ⟶ U ×_B U` over `B` carries exactly
the data of a groupoid in algebraic spaces over `B`: the source and the target of the groupoid
are the two components of `j`, and the composition law is then forced, because an arrow of such
a groupoid is determined by its source and its target. This is **Stacks 043Y**.

## Main definitions

* `AlgebraicGeometry.Space.groupoidOfIsEquivalenceRelation`: the groupoid in algebraic spaces
  extending an equivalence relation.
* `AlgebraicGeometry.Space.PreRelation.SectionRel`: the relation induced by a pre-relation on the
  sections of the object space over a test scheme, and
  `AlgebraicGeometry.Space.PreRelation.pointwiseOfEquivalence`, the groupoid it gives there.
* `AlgebraicGeometry.Space.PreRelation.transitiveComp`: the composition morphism of the extending
  groupoid, the transitivity morphism of the internal relation read on the space of composable
  pairs `AlgebraicGeometry.Space.PreRelation.composablePairs`.

## Implementation notes

The pre-relation is taken, as in **Stacks 043C** and as for
`AlgebraicGeometry.Space.groupoidPreRelation`, in the slice of *presheaves* over the underlying
presheaf of the base: by **Stacks 02X2** the fibre product of algebraic spaces is the presheaf
one, so for algebraic `U` and `R` this is the pre-relation of the source, and the statement is
literally about the pre-relation that **Stacks 043X** attaches to a groupoid.

The object and arrow spaces of a bundled groupoid in algebraic spaces are data, so "this
groupoid extends this relation" is recorded by `ExtendsRelation`, whose morphism conditions are
transported along the equalities of spaces by `CategoryTheory.eqToHom`. Uniqueness is therefore
uniqueness of the whole bundle, composition included, which is the content of the lemma.

Over a test scheme the groupoid is the thin groupoid of the induced equivalence relation on the
sections of the object space, an arrow from `x` to `y` being the mere existence of a section of
the arrow space with source `x` and target `y`; the identification of its arrows with sections
of `R` chooses such a section, and this is a bijection because `j` is a monomorphism
(`AlgebraicGeometry.Space.PreRelation.testPoint_eq_of_mono`). The composition morphism of
algebraic spaces is the transitivity morphism of the internal equivalence relation, taken on
the fibre product `R ×_{s, U, t} R`; monicity is again what forces it to be the only possible
one, since `AlgebraicGeometry.Space.source_comp_section` and
`AlgebraicGeometry.Space.target_comp_section` already pin down the two endpoints of a composite
in *any* extending groupoid.

The pointwise characterization
`AlgebraicGeometry.Space.isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation` is what
converts the internal hypothesis into the monomorphism and the equivalence relations on test
points that both halves of the proof use.

The auxiliary notions attached to a pre-relation live in the `AlgebraicGeometry.Space.PreRelation`
namespace, beside `AlgebraicGeometry.Space.PreRelation.testPoint_eq_of_mono`. They are not
private, because the construction of the extending groupoid uses them in its *body* and the
equalities `AlgebraicGeometry.Space.groupoidOfIsEquivalenceRelation_extendsRelation` reads that
body off.

## References

* [Stacks Project, Tag 043C](https://stacks.math.columbia.edu/tag/043C)
* [Stacks Project, Tag 043W](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Tag 043X](https://stacks.math.columbia.edu/tag/043X)
* [Stacks Project, Tag 043Y](https://stacks.math.columbia.edu/tag/043Y)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B U R : AlgebraicSpaces C S hS} {qU : U ⟶ B} {qR : R ⟶ B}

/-! ### Sections of the space of composable pairs -/

/-- The first projection of the image of a composable pair in the presheaf fibre product is the
first member of the pair. -/
private theorem composableToPullback_app_fst
    {F G : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (s t : G ⟶ F)
    (T : (BigFppfOver C S hS)ᵒᵖ) (p : (Deformation.composableArrows F G s t).obj T) :
    (pullback.fst s t).app T ((composableToPullback s t).app T p) = p.1.1 := by
  change (composableToPullback s t ≫ pullback.fst s t).app T p = p.1.1
  rw [composableToPullback, pullback.lift_fst]
  rfl

/-- The second projection of the image of a composable pair in the presheaf fibre product is the
second member of the pair. -/
private theorem composableToPullback_app_snd
    {F G : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u} (s t : G ⟶ F)
    (T : (BigFppfOver C S hS)ᵒᵖ) (p : (Deformation.composableArrows F G s t).obj T) :
    (pullback.snd s t).app T ((composableToPullback s t).app T p) = p.1.2 := by
  change (composableToPullback s t ≫ pullback.snd s t).app T p = p.1.2
  rw [composableToPullback, pullback.lift_snd]
  rfl

/-! ### Sections of the arrow space -/

/-- The base point of the image of a section under a morphism over the base is the base point of
the section. -/
private theorem yonedaEquiv_symm_app_comp (f : Over.mk qR.hom ⟶ Over.mk qU.hom)
    (T : BigFppfOver C S hS) (a : R.obj.obj (op T)) :
    yonedaEquiv.symm (f.left.app (op T) a) ≫ qU.hom = yonedaEquiv.symm a ≫ qR.hom := by
  rw [← yonedaEquiv_symm_naturality_right T f.left a, Category.assoc]
  exact congrArg _ (Over.w f)

namespace PreRelation

/-- A section of the arrow space of a *relation* is determined by its source and its target. -/
theorem section_eq_of_endpoints (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (hj : Mono j) {T : BigFppfOver C S hS} {a b : R.obj.obj (op T)}
    (hs : j.source.left.app (op T) a = j.source.left.app (op T) b)
    (ht : j.target.left.app (op T) a = j.target.left.app (op T) b) : a = b := by
  have hsa := yonedaEquiv_symm_app_comp j.source T a
  have hsb := yonedaEquiv_symm_app_comp j.source T b
  have hta := yonedaEquiv_symm_app_comp j.target T a
  have hbase : yonedaEquiv.symm b ≫ qR.hom = yonedaEquiv.symm a ≫ qR.hom := by
    rw [← hsa, ← hsb, hs]
  have h := PreRelation.testPoint_eq_of_mono j
    (b := yonedaEquiv.symm a ≫ qR.hom)
    (x := ⟨yonedaEquiv.symm (j.target.left.app (op T) a), hta⟩)
    (y := ⟨yonedaEquiv.symm (j.source.left.app (op T) a), hsa⟩)
    (r := ⟨yonedaEquiv.symm a, rfl⟩)
    (s := ⟨yonedaEquiv.symm b, hbase⟩)
    (yonedaEquiv_symm_naturality_right T j.target.left a)
    (yonedaEquiv_symm_naturality_right T j.source.left a)
    (by rw [yonedaEquiv_symm_naturality_right T j.target.left b, ← ht])
    (by rw [yonedaEquiv_symm_naturality_right T j.source.left b, ← hs])
  exact yonedaEquiv.symm.injective h

/-- Two sections of the object space over a test scheme are *related* when some section of the
arrow space has them as its source and as its target. -/
def SectionRel (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (T : BigFppfOver C S hS) (x y : U.obj.obj (op T)) : Prop :=
  ∃ a : R.obj.obj (op T), j.source.left.app (op T) a = x ∧ j.target.left.app (op T) a = y

/-- A chosen section of the arrow space joining a related pair of sections of the object
space. -/
def sectionRelArrow (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    {T : BigFppfOver C S hS} {x y : U.obj.obj (op T)} (h : SectionRel j T x y) :
    {a : R.obj.obj (op T) //
      j.source.left.app (op T) a = x ∧ j.target.left.app (op T) a = y} :=
  ⟨Classical.choose h, Classical.choose_spec h⟩

/-- Related sections of the object space lie over the same point of the base. -/
private theorem base_eq_of_sectionRel (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    {T : BigFppfOver C S hS} {x y : U.obj.obj (op T)} (h : SectionRel j T x y) :
    yonedaEquiv.symm y ≫ qU.hom = yonedaEquiv.symm x ≫ qU.hom := by
  obtain ⟨a, hsa, hta⟩ := h
  rw [← hsa, ← hta, yonedaEquiv_symm_app_comp j.source T a, yonedaEquiv_symm_app_comp j.target T a]

/-- A related pair of sections of the object space is a related pair of test points. -/
private theorem rel_of_sectionRel (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    {T : BigFppfOver C S hS} {x y : U.obj.obj (op T)} (h : SectionRel j T x y)
    (b : yoneda.obj T ⟶ B.obj) (hx : yonedaEquiv.symm x ≫ qU.hom = b)
    (hy : yonedaEquiv.symm y ≫ qU.hom = b) :
    j.Rel b ⟨yonedaEquiv.symm y, hy⟩ ⟨yonedaEquiv.symm x, hx⟩ := by
  obtain ⟨a, hsa, hta⟩ := h
  refine ⟨⟨yonedaEquiv.symm a, ?_⟩, ?_, ?_⟩
  · change yonedaEquiv.symm a ≫ qR.hom = b
    rw [← yonedaEquiv_symm_app_comp j.source T a, hsa, hx]
  · rw [yonedaEquiv_symm_naturality_right T j.target.left a, hta]
  · rw [yonedaEquiv_symm_naturality_right T j.source.left a, hsa]

/-- A related pair of test points is a related pair of sections of the object space. -/
private theorem sectionRel_of_rel (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    {T : BigFppfOver C S hS} {b : yoneda.obj T ⟶ B.obj}
    {x y : TestPoint T b (Over.mk qU.hom)} (h : j.Rel b x y) :
    SectionRel j T (yonedaEquiv y.1) (yonedaEquiv x.1) := by
  obtain ⟨r, ht, hs⟩ := h
  refine ⟨yonedaEquiv r.1, ?_, ?_⟩
  · rw [← yonedaEquiv_comp r.1 j.source.left, hs]
  · rw [← yonedaEquiv_comp r.1 j.target.left, ht]

/-- The relation induced on the sections of the object space over a test scheme by a
pre-equivalence relation is an equivalence relation. -/
theorem sectionRel_equivalence (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (he : IsPreEquivalenceRelation j) (T : BigFppfOver C S hS) :
    Equivalence (SectionRel j T) where
  refl x := by
    have h := (he T (yonedaEquiv.symm x ≫ qU.hom)).refl
      (⟨yonedaEquiv.symm x, rfl⟩ : TestPoint T _ (Over.mk qU.hom))
    simpa using sectionRel_of_rel j h
  symm {x y} h := by
    have hb := base_eq_of_sectionRel j h
    have hrel := rel_of_sectionRel j h (yonedaEquiv.symm x ≫ qU.hom) rfl hb
    simpa using sectionRel_of_rel j ((he T (yonedaEquiv.symm x ≫ qU.hom)).symm hrel)
  trans {x y z} h₁ h₂ := by
    have hby := base_eq_of_sectionRel j h₁
    have hbz := base_eq_of_sectionRel j h₂
    have hrel₁ := rel_of_sectionRel j h₁ (yonedaEquiv.symm x ≫ qU.hom) rfl hby
    have hrel₂ := rel_of_sectionRel j h₂ (yonedaEquiv.symm x ≫ qU.hom) hby (hbz.trans hby)
    simpa using
      sectionRel_of_rel j ((he T (yonedaEquiv.symm x ≫ qU.hom)).trans hrel₂ hrel₁)

/-- The thin groupoid of the induced equivalence relation on the sections of the object space
over a test scheme, for any composition map with the expected endpoints. -/
def pointwiseOfEquivalence (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (hj : Mono j) (he : IsPreEquivalenceRelation j) (T : BigFppfOver C S hS)
    (cmp : {p : R.obj.obj (op T) × R.obj.obj (op T) //
        j.source.left.app (op T) p.1 = j.target.left.app (op T) p.2} → R.obj.obj (op T))
    (hcs : ∀ p, j.source.left.app (op T) (cmp p) = j.source.left.app (op T) p.1.2)
    (hct : ∀ p, j.target.left.app (op T) (cmp p) = j.target.left.app (op T) p.1.1) :
    Deformation.PointwiseGroupoid
      (j.source.left.app (op T)) (j.target.left.app (op T)) cmp := by
  classical
  letI : Category.{u, u} (U.obj.obj (op T)) :=
    { Hom x y := ULift.{u, 0} (PLift (SectionRel j T x y))
      id x := ULift.up (PLift.up ((sectionRel_equivalence j he T).refl x))
      comp f g :=
        ULift.up (PLift.up ((sectionRel_equivalence j he T).trans f.down.down g.down.down))
      id_comp _ := rfl
      comp_id _ := rfl
      assoc _ _ _ := rfl }
  letI grp : Groupoid.{u} (U.obj.obj (op T)) :=
    { inv f := ULift.up (PLift.up ((sectionRel_equivalence j he T).symm f.down.down))
      inv_comp _ := rfl
      comp_inv _ := rfl }
  let ae : ∀ x y : U.obj.obj (op T), (x ⟶ y) ≃
      {a : R.obj.obj (op T) //
        j.source.left.app (op T) a = x ∧ j.target.left.app (op T) a = y} := fun x y =>
    { toFun f := sectionRelArrow j f.down.down
      invFun a := ULift.up (PLift.up ⟨a.1, a.2.1, a.2.2⟩)
      left_inv _ := rfl
      right_inv a := by
        refine Subtype.ext (section_eq_of_endpoints j hj ?_ ?_)
        · exact (sectionRelArrow j _).2.1.trans a.2.1.symm
        · exact (sectionRelArrow j _).2.2.trans a.2.2.symm }
  refine ⟨grp, ae, fun {x y z} g f => ?_⟩
  have hpair : j.source.left.app (op T) (ae y z f).1 =
      j.target.left.app (op T) (ae x y g).1 := ((ae y z f).2.1).trans ((ae x y g).2.2).symm
  refine section_eq_of_endpoints j hj ?_ ?_
  · rw [hcs ⟨((ae y z f).1, (ae x y g).1), hpair⟩]
    exact ((ae x z (g ≫ f)).2.1).trans ((ae x y g).2.1).symm
  · rw [hct ⟨((ae y z f).1, (ae x y g).1), hpair⟩]
    exact ((ae x z (g ≫ f)).2.2).trans ((ae y z f).2.2).symm

/-! ### The extension of an equivalence relation -/

/-- A chosen internal equivalence relation structure on the two components of an equivalence
relation. -/
def chosenRelation (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    [IsEquivalenceRelation j.target j.source] : EquivalenceRelation j.target j.source :=
  Classical.choice IsEquivalenceRelation.nonempty_equivalenceRelation

/-- The space of composable pairs of arrows, as an object over the base. -/
@[sga "3 V 1.2" "special case"]
abbrev composablePairs (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom)) :
    Over B.obj :=
  Over.mk (pullback.fst j.source.left j.target.left ≫ qR.hom)

/-- The first arrow of a composable pair. -/
def firstArrow (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom)) :
    composablePairs j ⟶ Over.mk qR.hom :=
  Over.homMk (pullback.fst j.source.left j.target.left)

/-- The second arrow of a composable pair. -/
def secondArrow (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom)) :
    composablePairs j ⟶ Over.mk qR.hom :=
  Over.homMk (pullback.snd j.source.left j.target.left) (by
    have hws : j.source.left ≫ qU.hom = qR.hom := Over.w j.source
    have hwt : j.target.left ≫ qU.hom = qR.hom := Over.w j.target
    change pullback.snd j.source.left j.target.left ≫ qR.hom =
      pullback.fst j.source.left j.target.left ≫ qR.hom
    calc pullback.snd j.source.left j.target.left ≫ qR.hom
        = pullback.snd j.source.left j.target.left ≫ j.target.left ≫ qU.hom := by
          rw [hwt]
      _ = (pullback.snd j.source.left j.target.left ≫ j.target.left) ≫ qU.hom :=
          (Category.assoc _ _ _).symm
      _ = (pullback.fst j.source.left j.target.left ≫ j.source.left) ≫ qU.hom := by
          rw [pullback.condition]
      _ = pullback.fst j.source.left j.target.left ≫ qR.hom := by
          rw [Category.assoc, hws])

/-- The two arrows of a composable pair are composable. -/
theorem firstArrow_comp_source (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom)) :
    firstArrow j ≫ j.source = secondArrow j ≫ j.target := by
  apply CategoryTheory.Over.OverMorphism.ext
  change pullback.fst j.source.left j.target.left ≫ j.source.left =
    pullback.snd j.source.left j.target.left ≫ j.target.left
  exact pullback.condition

/-- The composition morphism of the extending groupoid: the transitivity morphism of the
internal relation, read on the space of composable pairs. -/
def transitiveComp (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) :
    AlgebraicSpaces.fiberProduct C S hS
        (ObjectProperty.homMk j.source.left : R ⟶ U)
        (ObjectProperty.homMk j.target.left : R ⟶ U) ⟶ R :=
  ObjectProperty.homMk
    (PullbackCone.IsLimit.lift e.isLimit (firstArrow j) (secondArrow j)
      (firstArrow_comp_source j) ≫ e.t).left

/-- The composition morphism is a morphism over the base. -/
theorem transitiveComp_comp_base (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) :
    (transitiveComp j e).hom ≫ qR.hom =
      pullback.fst j.source.left j.target.left ≫ qR.hom :=
  Over.w (PullbackCone.IsLimit.lift e.isLimit (firstArrow j) (secondArrow j)
    (firstArrow_comp_source j) ≫ e.t)

/-- The composite of a composable pair has the target of its first arrow. -/
private theorem transitiveComp_comp_target (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) :
    (transitiveComp j e).hom ≫ j.target.left =
      pullback.fst j.source.left j.target.left ≫ j.target.left := by
  have h : (PullbackCone.IsLimit.lift e.isLimit (firstArrow j) (secondArrow j)
      (firstArrow_comp_source j) ≫ e.t) ≫ j.target = firstArrow j ≫ j.target := by
    rw [Category.assoc, e.transitivity₁, ← Category.assoc,
      PullbackCone.IsLimit.lift_fst]
  exact congrArg (fun k : composablePairs j ⟶ Over.mk qU.hom => k.left) h

/-- The composite of a composable pair has the source of its second arrow. -/
private theorem transitiveComp_comp_source (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) :
    (transitiveComp j e).hom ≫ j.source.left =
      pullback.snd j.source.left j.target.left ≫ j.source.left := by
  have h : (PullbackCone.IsLimit.lift e.isLimit (firstArrow j) (secondArrow j)
      (firstArrow_comp_source j) ≫ e.t) ≫ j.source = secondArrow j ≫ j.source := by
    rw [Category.assoc, e.transitivity₂, ← Category.assoc,
      PullbackCone.IsLimit.lift_snd]
  exact congrArg (fun k : composablePairs j ⟶ Over.mk qU.hom => k.left) h

/-- Evaluating a composite `a ≫ c` of presheaf morphisms, followed by `f`, only depends on
`c ≫ f`. -/
private theorem app_comp_comp_eq {X Y Z W : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u}
    (a : X ⟶ Y) (c : Y ⟶ Z) (f : Z ⟶ W) (g : Y ⟶ W) (h : c ≫ f = g)
    (T : (BigFppfOver C S hS)ᵒᵖ) (p : X.obj T) :
    f.app T ((a ≫ c).app T p) = g.app T (a.app T p) := by
  rw [← h]
  rfl

/-- The source of the composite of a composable pair of sections. -/
theorem transitiveComp_section_source
    (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) (T : BigFppfOver C S hS)
    (p : (Deformation.composableArrows U.obj R.obj j.source.left j.target.left).obj (op T)) :
    j.source.left.app (op T)
        ((composableToPullback j.source.left j.target.left ≫
          (transitiveComp j e).hom).app (op T) p) =
      j.source.left.app (op T) p.1.2 :=
  (app_comp_comp_eq _ _ _ _ (transitiveComp_comp_source j e) _ p).trans
    (congrArg (j.source.left.app (op T)) (composableToPullback_app_snd _ _ (op T) p))

/-- The target of the composite of a composable pair of sections. -/
theorem transitiveComp_section_target
    (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) (T : BigFppfOver C S hS)
    (p : (Deformation.composableArrows U.obj R.obj j.source.left j.target.left).obj (op T)) :
    j.target.left.app (op T)
        ((composableToPullback j.source.left j.target.left ≫
          (transitiveComp j e).hom).app (op T) p) =
      j.target.left.app (op T) p.1.1 :=
  (app_comp_comp_eq _ _ _ _ (transitiveComp_comp_target j e) _ p).trans
    (congrArg (j.target.left.app (op T)) (composableToPullback_app_fst _ _ (op T) p))

end PreRelation

/-- **Stacks 043Y.** The groupoid in algebraic spaces over `B` extending an equivalence relation
`j : R ⟶ U ×_B U` over `B`: its object and arrow spaces are `U` and `R`, its source and target
are the two components of `j`, and its composition is the transitivity morphism of `j`. -/
def groupoidOfIsEquivalenceRelation (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    [IsEquivalenceRelation j.target j.source] : GroupoidInAlgebraicSpaces C S hS B where
  objects := U
  arrows := R
  objectsToBase := qU
  arrowsToBase := qR
  source := ObjectProperty.homMk j.source.left
  target := ObjectProperty.homMk j.target.left
  source_over := ObjectProperty.hom_ext _ (Over.w j.source)
  target_over := ObjectProperty.hom_ext _ (Over.w j.target)
  comp := j.transitiveComp j.chosenRelation.toTransitiveRelation
  comp_over :=
    ObjectProperty.hom_ext _
      (j.transitiveComp_comp_base j.chosenRelation.toTransitiveRelation)
  pointwiseGroupoid := by
    intro T
    have hj := (isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).mp inferInstance
    refine ⟨j.pointwiseOfEquivalence hj.1 hj.2 T.unop _ ?_ ?_⟩
    · exact j.transitiveComp_section_source j.chosenRelation.toTransitiveRelation T.unop
    · exact j.transitiveComp_section_target j.chosenRelation.toTransitiveRelation T.unop

end AlgebraicGeometry.Space

end
