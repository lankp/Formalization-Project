/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/DoubleRestrictionDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.MoreOnGroupoidSchemes.DoubleRestriction

/-!
# Descent of properties of `U'' ×_{U'} R' ⟶ U'`

Let `(U, R, s, t, c)` be a groupoid scheme, `g : U' ⟶ U` and `g' : U'' ⟶ U'`, and `R'` the scheme of
arrows of the restriction along `g`.

## Main results

* `AlgebraicGeometry.descent_to_open_image`: a property of `U'' ×_{U'} R' ⟶ U'` that is local on the
  target passes to `U'' ×_U R ⟶ U`, over the open image of `U' ×_U R`.

## References

* [Stacks Project, Tag 04MX](https://stacks.math.columbia.edu/tag/04MX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- If the projection of a cartesian square has a property that respects isomorphisms, then so does
that of `pullback f g`. -/
private theorem mem_pullback_snd_of_isPullback {C : Type*} [Category C]
    (P : MorphismProperty C) [P.RespectsIso] {A X Y Z : C} {fst : A ⟶ X} {snd : A ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] (h : IsPullback fst snd f g) (hs : P snd) :
    P (pullback.snd f g) := by
  have hcanon := IsPullback.of_hasPullback f g
  apply (P.cancel_left_of_respectsIso (h.isoIsPullback _ _ hcanon).hom _).mp
  rwa [h.isoIsPullback_hom_snd _ _ hcanon]

/-- Let `P` be a property of morphisms that is stable under base change and local on the target for
a topology, and let `s ∘ pr₁ : U' ×_U R ⟶ U` be a covering of an open `V ⊆ U`. If `s' ∘ pr₁ : U''
×_{U'} R' ⟶ U'` has `P`, then `s ∘ pr₁ : U'' ×_U R ⟶ U` factors through `V` and the morphism to `V`
has `P`. -/
@[stacks 04MX "descent to the open image"]
theorem descent_to_open_image {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.objects) (g' : U'' ⟶ U')
    (K : Precoverage Scheme.{u}) (P : MorphismProperty Scheme.{u})
    [P.IsStableUnderBaseChange] [P.IsLocalAtTarget K]
    (V : G.objects.left.Opens)
    (hV : (firstArrowSource G g).left ⟶ V.toScheme)
    (hV_fac : hV ≫ V.ι = (firstSourceMap G g).left)
    (_hV_range : Set.range (firstSourceMap G g).left = (V : Set G.objects.left))
    (hV_cover : Presieve.singleton hV ∈ K V.toScheme)
    (hP : P (secondSourceMap G g g').left) :
    ∃ hV' : (compositeArrowSource G g g').left ⟶ V.toScheme,
      hV' ≫ V.ι = (compositeSourceMap G g g').left ∧ P hV' := by
  let j : compositeArrowSource G g g' ⟶ firstArrowSource G g :=
    pullback.lift
      (pullback.fst (g' ≫ g) G.target ≫ g')
      (pullback.snd (g' ≫ g) G.target)
      ((Category.assoc _ _ _).trans pullback.condition)
  have hj : j ≫ firstSourceMap G g = compositeSourceMap G g g' := by
    dsimp [j, firstSourceMap, compositeSourceMap, firstArrowSource, compositeArrowSource]
    exact congrArg (fun f : compositeArrowSource G g g' ⟶ G.arrows ↦ f ≫ G.source)
      (pullback.lift_snd _ _ _)
  let hV' : (compositeArrowSource G g g').left ⟶ V.toScheme := j.left ≫ hV
  have hV'_fac : hV' ≫ V.ι = (compositeSourceMap G g g').left := by
    dsimp [hV']
    rw [Category.assoc, hV_fac]
    simpa only [Over.comp_left] using
      congrArg (fun f : compositeArrowSource G g g' ⟶ G.objects ↦ f.left) hj
  let D := doubleRestrictionDiagram G g g'
  have hPx : P ((Over.forget S).map
      (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g'))) :=
    MorphismProperty.of_isPullback (D.left_isPullback.map (Over.forget S))
      (by simpa only [Over.forget_map] using hP)
  have hright : IsPullback
      ((Over.forget S).map (pullback.snd (firstSourceMap G g) (compositeSourceMap G g g')))
      ((Over.forget S).map (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g')))
      hV' hV :=
    IsPullback.of_isLimit (PullbackCone.isLimitOfFactors _ _ V.ι hV' hV
      hV'_fac hV_fac _ (D.right_isPullback.map (Over.forget S)).isLimit)
  refine ⟨hV', hV'_fac, ?_⟩
  apply MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd (P := P) hV_cover
  rintro _ _ _ ⟨⟩
  exact mem_pullback_snd_of_isPullback P hright hPx

end AlgebraicGeometry
