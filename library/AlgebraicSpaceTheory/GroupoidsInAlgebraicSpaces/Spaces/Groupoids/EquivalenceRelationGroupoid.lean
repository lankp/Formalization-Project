/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/EquivalenceRelationGroupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic

/-!
# The groupoid of an equivalence relation

Let `U` and `R` be algebraic spaces over an algebraic space `B`, and `j : R ⟶ U ×_B U` an
equivalence relation over `B`.  Then `j` is the pre-relation of a groupoid in algebraic spaces over
`B` ([Stacks, Tag 043Y]): its source and target are the components of `j`, and its composition is
the transitivity morphism.

## Main definitions

* `AlgebraicGeometry.Space.groupoidOfIsEquivalenceRelation`: this groupoid.
* `AlgebraicGeometry.Space.PreRelation.pointwiseGroupoidOfIsPreEquivalenceRelation`: the groupoid
  on the sections over a scheme.
* `AlgebraicGeometry.Space.PreRelation.transitiveComp`: the composition.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 043C, 043W, 043X, 043Y
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {C : BigFppfSite.{u}} {S : Scheme.{u}} {hS : C.Contains S}
  {B U R : AlgebraicSpaces C S hS} {qU : U ⟶ B} {qR : R ⟶ B}

namespace PreRelation

/-- If the pre-relation is a monomorphism, a section of `R` is determined by its source and its
target. -/
theorem section_eq_of_source_eq_of_target_eq (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (hj : Mono j) {T : BigFppfOver C S hS} {a b : R.obj.obj (op T)}
    (hs : j.source.left.app (op T) a = j.source.left.app (op T) b)
    (ht : j.target.left.app (op T) a = j.target.left.app (op T) b) : a = b := by
  refine yonedaEquiv.symm.injective (j.hom_ext_of_mono ?_ ?_)
  · exact (yonedaEquiv_symm_naturality_right T j.target.left a).trans
      ((congrArg yonedaEquiv.symm ht).trans
        (yonedaEquiv_symm_naturality_right T j.target.left b).symm)
  · exact (yonedaEquiv_symm_naturality_right T j.source.left a).trans
      ((congrArg yonedaEquiv.symm hs).trans
        (yonedaEquiv_symm_naturality_right T j.source.left b).symm)

/-- A chosen section of `R` with given source and target. -/
def sectionRelArrow (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    {T : BigFppfOver C S hS} {x y : U.obj.obj (op T)} (h : SectionRel j T x y) :
    {a : R.obj.obj (op T) //
      j.source.left.app (op T) a = x ∧ j.target.left.app (op T) a = y} :=
  ⟨Classical.choose h, Classical.choose_spec h⟩

/-- The groupoid on the sections of `U` over `T` with one arrow for each related pair, for any
composition with the right source and target. -/
def pointwiseGroupoidOfIsPreEquivalenceRelation (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (hj : Mono j) (he : IsPreEquivalenceRelation j) (T : BigFppfOver C S hS)
    (cmp : {p : R.obj.obj (op T) × R.obj.obj (op T) //
        j.source.left.app (op T) p.1 = j.target.left.app (op T) p.2} → R.obj.obj (op T))
    (hcs : ∀ p, j.source.left.app (op T) (cmp p) = j.source.left.app (op T) p.1.2)
    (hct : ∀ p, j.target.left.app (op T) (cmp p) = j.target.left.app (op T) p.1.1) :
    Deformation.PointwiseGroupoid
      (j.source.left.app (op T)) (j.target.left.app (op T)) cmp := by
  letI : Category.{u, u} (U.obj.obj (op T)) :=
    { Hom x y := ULift.{u, 0} (PLift (SectionRel j T x y))
      id x := ULift.up (PLift.up ((equivalence_sectionRel j he T).refl x))
      comp f g :=
        ULift.up (PLift.up ((equivalence_sectionRel j he T).trans f.down.down g.down.down))
      id_comp _ := rfl
      comp_id _ := rfl
      assoc _ _ _ := rfl }
  letI grp : Groupoid.{u} (U.obj.obj (op T)) :=
    { inv f := ULift.up (PLift.up ((equivalence_sectionRel j he T).symm f.down.down))
      inv_comp _ := rfl
      comp_inv _ := rfl }
  let ae : ∀ x y : U.obj.obj (op T), (x ⟶ y) ≃
      {a : R.obj.obj (op T) //
        j.source.left.app (op T) a = x ∧ j.target.left.app (op T) a = y} := fun x y ↦
    { toFun f := sectionRelArrow j f.down.down
      invFun a := ULift.up (PLift.up ⟨a.1, a.2.1, a.2.2⟩)
      left_inv _ := rfl
      right_inv a := by
        refine Subtype.ext (section_eq_of_source_eq_of_target_eq j hj ?_ ?_)
        · exact (sectionRelArrow j _).2.1.trans a.2.1.symm
        · exact (sectionRelArrow j _).2.2.trans a.2.2.symm }
  refine ⟨grp, ae, fun {x y z} g f ↦ ?_⟩
  have hpair : j.source.left.app (op T) (ae y z f).1 =
      j.target.left.app (op T) (ae x y g).1 := ((ae y z f).2.1).trans ((ae x y g).2.2).symm
  refine section_eq_of_source_eq_of_target_eq j hj ?_ ?_
  · rw [hcs ⟨((ae y z f).1, (ae x y g).1), hpair⟩]
    exact ((ae x z (g ≫ f)).2.1).trans ((ae x y g).2.1).symm
  · rw [hct ⟨((ae y z f).1, (ae x y g).1), hpair⟩]
    exact ((ae x z (g ≫ f)).2.2).trans ((ae y z f).2.2).symm

/-! ### The composition -/

/-- A choice of the reflexivity, symmetry and transitivity morphisms of an equivalence relation. -/
def chosenRelation (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    [IsEquivalenceRelation j.target j.source] : EquivalenceRelation j.target j.source :=
  Classical.choice IsEquivalenceRelation.nonempty_equivalenceRelation

/-- The fibre product of source and target, whose points are the pairs of composable arrows, as an
object over the base.  See also [SGA, 3 V 1.2]. -/
abbrev composablePairs (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom)) :
    Over B.obj :=
  Over.mk (pullback.fst j.source.left j.target.left ≫ qR.hom)

/-- The first of two composable arrows. -/
def firstArrow (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom)) :
    composablePairs j ⟶ Over.mk qR.hom :=
  Over.homMk (pullback.fst j.source.left j.target.left)

/-- The second of two composable arrows. -/
def secondArrow (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom)) :
    composablePairs j ⟶ Over.mk qR.hom :=
  Over.homMk (pullback.snd j.source.left j.target.left) (by
    have hs : j.source.left ≫ qU.hom = qR.hom := Over.w j.source
    have ht : j.target.left ≫ qU.hom = qR.hom := Over.w j.target
    exact (pullback.snd _ _ ≫= ht).symm.trans
      ((pullback.condition_assoc qU.hom).symm.trans (pullback.fst _ _ ≫= hs)))

/-- The source of the first arrow is the target of the second. -/
theorem firstArrow_comp_source (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom)) :
    firstArrow j ≫ j.source = secondArrow j ≫ j.target :=
  Over.OverMorphism.ext pullback.condition

/-- The composition that a transitivity structure on the target and the source defines: the
transitivity morphism, on the fibre product of source and target. -/
def transitiveComp (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) :
    AlgebraicSpaces.fiberProduct C S hS
        (ObjectProperty.homMk j.source.left : R ⟶ U)
        (ObjectProperty.homMk j.target.left : R ⟶ U) ⟶ R :=
  ObjectProperty.homMk
    (PullbackCone.IsLimit.lift e.isLimit (firstArrow j) (secondArrow j)
      (firstArrow_comp_source j) ≫ e.t).left

/-- The composition is a morphism over the base. -/
theorem transitiveComp_comp_base (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) :
    (transitiveComp j e).hom ≫ qR.hom =
      pullback.fst j.source.left j.target.left ≫ qR.hom :=
  Over.w (PullbackCone.IsLimit.lift e.isLimit (firstArrow j) (secondArrow j)
    (firstArrow_comp_source j) ≫ e.t)

/-- The target of a composite is the target of the first arrow. -/
private theorem transitiveComp_comp_target (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) :
    (transitiveComp j e).hom ≫ j.target.left =
      pullback.fst j.source.left j.target.left ≫ j.target.left := by
  have h : (PullbackCone.IsLimit.lift e.isLimit (firstArrow j) (secondArrow j)
      (firstArrow_comp_source j) ≫ e.t) ≫ j.target = firstArrow j ≫ j.target := by
    rw [Category.assoc, e.transitivity₁, ← Category.assoc,
      PullbackCone.IsLimit.lift_fst]
  exact congrArg (fun k : composablePairs j ⟶ Over.mk qU.hom ↦ k.left) h

/-- The source of a composite is the source of the second arrow. -/
private theorem transitiveComp_comp_source (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) :
    (transitiveComp j e).hom ≫ j.source.left =
      pullback.snd j.source.left j.target.left ≫ j.source.left := by
  have h : (PullbackCone.IsLimit.lift e.isLimit (firstArrow j) (secondArrow j)
      (firstArrow_comp_source j) ≫ e.t) ≫ j.source = secondArrow j ≫ j.source := by
    rw [Category.assoc, e.transitivity₂, ← Category.assoc,
      PullbackCone.IsLimit.lift_snd]
  exact congrArg (fun k : composablePairs j ⟶ Over.mk qU.hom ↦ k.left) h

private theorem app_comp_comp_eq {X Y Z W : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u}
    (a : X ⟶ Y) (c : Y ⟶ Z) (f : Z ⟶ W) (g : Y ⟶ W) (h : c ≫ f = g)
    (T : (BigFppfOver C S hS)ᵒᵖ) (p : X.obj T) :
    f.app T ((a ≫ c).app T p) = g.app T (a.app T p) :=
  h ▸ rfl

/-- The source of the composite of two sections. -/
theorem source_app_transitiveComp
    (j : PreRelation (Over.mk qR.hom) (Over.mk qU.hom))
    (e : TransitiveRelation j.target j.source) (T : BigFppfOver C S hS)
    (p : (Deformation.composableArrows U.obj R.obj j.source.left j.target.left).obj (op T)) :
    j.source.left.app (op T)
        ((composableToPullback j.source.left j.target.left ≫
          (transitiveComp j e).hom).app (op T) p) =
      j.source.left.app (op T) p.1.2 :=
  (app_comp_comp_eq _ _ _ _ (transitiveComp_comp_source j e) _ p).trans
    (congrArg (j.source.left.app (op T)) (composableToPullback_app_snd _ _ (op T) p))

/-- The target of the composite of two sections. -/
theorem target_app_transitiveComp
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

/-! ### The groupoid of an equivalence relation -/

/-- **Stacks 043Y.** The groupoid in algebraic spaces over `B` of an equivalence relation
`j : R ⟶ U ×_B U` over `B`: its spaces are `U` and `R`, its source and target are the components of
`j`, and its composition is the transitivity morphism.  This is the existence of the extension; its
uniqueness is not stated. -/
@[stacks 043Y "existence"]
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
    refine ⟨j.pointwiseGroupoidOfIsPreEquivalenceRelation hj.1 hj.2 T.unop _ ?_ ?_⟩
    · exact j.source_app_transitiveComp j.chosenRelation.toTransitiveRelation T.unop
    · exact j.target_app_transitiveComp j.chosenRelation.toTransitiveRelation T.unop

end AlgebraicGeometry.Space

end
