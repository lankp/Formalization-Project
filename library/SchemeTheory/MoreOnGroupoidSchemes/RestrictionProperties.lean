/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/RestrictionProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
import SchemeTheory.MoreOnGroupoidSchemes.OverPullback

/-!
# Properties of the source and target maps of a restriction

Let `(U, R, s, t, c)` be a groupoid scheme and `g : U' ⟶ U` a morphism.

## Main results

* `AlgebraicGeometry.restriction_source_mem`, `AlgebraicGeometry.restriction_target_mem`: a property
  of `h : U' ×_{g, U, t} R ⟶ U` that is stable under base change passes to the source and target
  maps of the restriction along `g`.

## References

* [Stacks Project, Tag 04MP](https://stacks.math.columbia.edu/tag/04MP)
* [Stacks Project, Tag 04MV](https://stacks.math.columbia.edu/tag/04MV)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- A property that respects isomorphisms is invariant under composition with isomorphisms. -/
private lemma property_iso_comp {P : MorphismProperty Scheme.{u}} [P.RespectsIso]
    {A B C D : Scheme.{u}} (i : A ⟶ B) (f : B ⟶ C) (j : C ⟶ D)
    [IsIso i] [IsIso j] (hf : P f) : P (i ≫ f ≫ j) := by
  have hif : P (i ≫ f) := (P.cancel_left_of_respectsIso i f).mpr hf
  exact (P.cancel_right_of_respectsIso (i ≫ f) j).mpr hif

/-- If `h : U' ×_{g, U, t} R ⟶ U` has a property that is stable under base change, then so does the
source map of the restriction. -/
private lemma restrictionSource_mem {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (hP : P ((pullback.snd g G.target ≫ G.source).left)) :
    P (restrictionSource G g).left :=
  CategoryTheory.MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (((IsPullback.of_hasPullback
    (pullback.snd g G.target) (pullback.fst G.source g)).paste_vert
      (IsPullback.of_hasPullback G.source g)).map (Over.forget S)) hP

/-- If `s` and `g` have a property that is stable under base change and composition, then so does
the source map of the restriction. -/
private lemma restrictionSource_property {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects)
    (hs : P G.source.left) (hg : P g.left) :
    P (restrictionSource G g).left :=
  restrictionSource_mem G g P
    (overFibreProduct_comp (pullback.snd g G.target) G.source
      (overFibreProduct_snd g G.target hg) hs)

/-- If `t` and `g` have a property that is stable under base change and composition, then so does
the target map of the restriction. -/
private lemma restrictionTarget_property {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects)
    (ht : P G.target.left) (hg : P g.left) :
    P (restrictionTarget G g).left := by
  have hOuter : P (pullback.fst (pullback.snd g G.target) (pullback.fst G.source g)).left :=
    overFibreProduct_fst _ _ (overFibreProduct_fst G.source g hg)
  have hInner : P (pullback.fst g G.target).left := overFibreProduct_fst g G.target ht
  dsimp [restrictionTarget, restrictionArrows]
  exact P.comp_mem _ _ hOuter hInner

/-- A property of the source map does not depend on the choice of the restriction. -/
private lemma restriction_source_eq_property {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) (R : GroupoidScheme.Restriction G g)
    (h : P (restrictionSource G g).left) : P R.groupoid.source.left := by
  have : IsIso (eqToHom R.arrows_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.arrows_eq)))
  have : IsIso (eqToHom R.objects_eq.symm).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.objects_eq.symm)))
  rw [R.source_eq]
  dsimp only [Over.comp_left, Over.Hom.left]
  exact property_iso_comp _ _ _ h

/-- A property of the target map does not depend on the choice of the restriction. -/
private lemma restriction_target_eq_property {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) (R : GroupoidScheme.Restriction G g)
    (h : P (restrictionTarget G g).left) : P R.groupoid.target.left := by
  have : IsIso (eqToHom R.arrows_eq).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.arrows_eq)))
  have : IsIso (eqToHom R.objects_eq.symm).left :=
    inferInstanceAs (IsIso ((Over.forget S).map (eqToHom R.objects_eq.symm)))
  rw [R.target_eq]
  dsimp only [Over.comp_left, Over.Hom.left]
  exact property_iso_comp _ _ _ h

/-- If `s` and `g` have a property that is stable under base change and composition, then so does
the source map of `GroupoidScheme.restrict`. -/
private lemma restrict_source_property {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Scheme.{u}} (g : U' ⟶ G.objects.left)
    (hs : P G.source.left) (hg : P g) :
    P (GroupoidScheme.restrict G (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)
      ).groupoid.source.left :=
  restriction_source_eq_property G _ _ (restrictionSource_property G _ hs hg)

/-- If `t` and `g` have a property that is stable under base change and composition, then so does
the target map of `GroupoidScheme.restrict`. -/
private lemma restrict_target_property {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Scheme.{u}} (g : U' ⟶ G.objects.left)
    (ht : P G.target.left) (hg : P g) :
    P (GroupoidScheme.restrict G (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)
      ).groupoid.target.left :=
  restriction_target_eq_property G _ _ (restrictionTarget_property G _ ht hg)

/-- Let `P` be a property of morphisms that is stable under base change. If `h : U' ×_{g, U, t} R ⟶
U` has `P`, then so does the source map of the restriction along `g`. -/
@[stacks 04MV "source map"]
theorem restriction_source_mem {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) (R : GroupoidScheme.Restriction G g)
    (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (hP : P ((pullback.snd g G.target ≫ G.source).left)) :
    P R.groupoid.source.left :=
  restriction_source_eq_property G g R (restrictionSource_mem G g P hP)

/-- Let `P` be a property of morphisms that is stable under base change. If `h : U' ×_{g, U, t} R ⟶
U` has `P`, then so does the target map of the restriction along `g`. -/
@[stacks 04MV "target map"]
theorem restriction_target_mem {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) (R : GroupoidScheme.Restriction G g)
    (P : MorphismProperty Scheme) [P.IsStableUnderBaseChange]
    (hP : P ((pullback.snd g G.target ≫ G.source).left)) :
    P R.groupoid.target.left := by
  rw [← R.groupoid.source_inverse]
  have : IsIso R.groupoid.inverse.left := groupoidInverse_left_isIso R.groupoid
  change P (R.groupoid.inverse.left ≫ R.groupoid.source.left)
  rw [P.cancel_left_of_respectsIso]
  exact restriction_source_mem G g R P hP

/-- If `s` and `g` are locally of finite type, then so is the source map of the restriction along
`g`. -/
@[stacks 04MP "part (1), source map"]
theorem restrictionSource_locallyOfFiniteType {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Scheme.{u}} (g : U' ⟶ G.objects.left)
    [LocallyOfFiniteType G.source.left] [LocallyOfFiniteType g] :
    let U'_S : Over S := Over.mk (g ≫ G.objects.hom)
    let g' : U'_S ⟶ G.objects := Over.homMk g
    LocallyOfFiniteType (GroupoidScheme.restrict G g').groupoid.source.left := by
  dsimp only
  exact restrict_source_property (P := @LocallyOfFiniteType) G g inferInstance inferInstance

/-- If `t` and `g` are locally of finite type, then so is the target map of the restriction along
`g`. -/
@[stacks 04MP "part (1), target map"]
theorem restrictionTarget_locallyOfFiniteType {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Scheme.{u}} (g : U' ⟶ G.objects.left)
    [LocallyOfFiniteType G.target.left] [LocallyOfFiniteType g] :
    let U'_S : Over S := Over.mk (g ≫ G.objects.hom)
    let g' : U'_S ⟶ G.objects := Over.homMk g
    LocallyOfFiniteType (GroupoidScheme.restrict G g').groupoid.target.left := by
  dsimp only
  exact restrict_target_property (P := @LocallyOfFiniteType) G g inferInstance inferInstance

/-- If `s` and `g` are locally of finite presentation, then so is the source map of the restriction
along `g`. -/
@[stacks 04MP "part (2), source map"]
theorem restrictionSource_locallyOfFinitePresentation {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Scheme.{u}} (g : U' ⟶ G.objects.left)
    [LocallyOfFinitePresentation G.source.left] [LocallyOfFinitePresentation g] :
    let U'_S : Over S := Over.mk (g ≫ G.objects.hom)
    let g' : U'_S ⟶ G.objects := Over.homMk g
    LocallyOfFinitePresentation
      (GroupoidScheme.restrict G g').groupoid.source.left := by
  dsimp only
  exact restrict_source_property (P := @LocallyOfFinitePresentation) G g inferInstance inferInstance

/-- If `t` and `g` are locally of finite presentation, then so is the target map of the restriction
along `g`. -/
@[stacks 04MP "part (2), target map"]
theorem restrictionTarget_locallyOfFinitePresentation {S : Scheme.{u}}
    (G : GroupoidScheme S) {U' : Scheme.{u}} (g : U' ⟶ G.objects.left)
    [LocallyOfFinitePresentation G.target.left] [LocallyOfFinitePresentation g] :
    let U'_S : Over S := Over.mk (g ≫ G.objects.hom)
    let g' : U'_S ⟶ G.objects := Over.homMk g
    LocallyOfFinitePresentation
      (GroupoidScheme.restrict G g').groupoid.target.left := by
  dsimp only
  exact restrict_target_property (P := @LocallyOfFinitePresentation) G g inferInstance inferInstance

end AlgebraicGeometry
