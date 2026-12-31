/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/InvariantOpenRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.InvariantSubscheme.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.BaseChange

/-!
# Restricting a finite locally free groupoid to an invariant open

Let `(U, R, s, t, c)` be a groupoid scheme over `S` whose source map is finite locally free,
and let `g : U' ⟶ U` be an open immersion whose image is invariant: every arrow whose source
lies in the image has its target there too. Then the arrow scheme of the restriction of the
groupoid along `g` is the source preimage `s⁻¹(U')`, and the source and target maps of the
restriction are finite locally free. The arrow scheme of the restriction is affine as soon as
`U'` is.

## Main results

* `AlgebraicGeometry.GroupoidScheme.isPullback_restrictionArrowsToArrows_of_isInvariantSet`: the
  arrow scheme of the restriction is the fibre product of the source map with `g`.
* `AlgebraicGeometry.restrictionSource_isFiniteLocallyFree`: the source map of the canonical
  arrow scheme of the restriction is finite locally free.
* `AlgebraicGeometry.restriction_source_isFiniteLocallyFree` and
  `AlgebraicGeometry.restriction_target_isFiniteLocallyFree`: the same for the source and
  target maps of any groupoid scheme realizing the restriction, in particular for
  `AlgebraicGeometry.GroupoidScheme.restrict`.
* `AlgebraicGeometry.restriction_isAffine_arrows`: the arrow scheme of the restriction is
  affine when the scheme being restricted to is.
* `AlgebraicGeometry.forall_mem_range_of_isInvariantOpen`: an open immersion whose image is an
  invariant open of the objects has invariant image.

## References

* [Stacks Project, Tag 07S6](https://stacks.math.columbia.edu/tag/07S6)
* [Stacks Project, Tag 03BM](https://stacks.math.columbia.edu/tag/03BM)
* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
* [Stacks Project, Tag 02VB](https://stacks.math.columbia.edu/tag/02VB)
* [Stacks Project, Tag 04MV](https://stacks.math.columbia.edu/tag/04MV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids DCAG.Morphisms

universe u

namespace AlgebraicGeometry

/-! ### The arrow scheme of a restriction to an invariant open -/

variable {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects)

/-- If `V` is an invariant open of the objects and the image of `g` is `V`, then every arrow
whose source lies in the image of `g` has its target in the image of `g`. -/
theorem forall_mem_range_of_isInvariantOpen {V : G.objects.left.Opens}
    (hV : IsInvariantOpen G V) (hg : Set.range g.left = (V : Set G.objects.left))
    (r : G.arrows.left) (hr : G.source.left r ∈ Set.range g.left.base) :
    G.target.left r ∈ Set.range g.left := by
  rw [hg] at hr ⊢
  exact hV r hr

/-- If `g` is an open immersion with invariant image, the target of an arrow whose source lifts
along `g` lifts along `g`. -/
theorem GroupoidScheme.exists_lift_target_of_isInvariantSet [IsOpenImmersion g.left]
    (hg : IsInvariantSet G (Set.range g.left)) {T : Over S} (x : T ⟶ G.arrows) (y : T ⟶ U')
    (hxy : x ≫ G.source = y ≫ g) : ∃ z : T ⟶ U', z ≫ g = x ≫ G.target := by
  have hrange : Set.range (x ≫ G.target).left ⊆ Set.range g.left := by
    rintro _ ⟨τ, rfl⟩
    rw [Over.comp_left, Scheme.Hom.comp_apply]
    refine hg _ ⟨y.left τ, ?_⟩
    simpa [Over.comp_left, Scheme.Hom.comp_apply] using
      congrArg (fun k : T ⟶ G.objects ↦ k.left τ) hxy.symm
  refine ⟨Over.homMk (IsOpenImmersion.lift g.left (x ≫ G.target).left hrange) ?_,
    Over.OverMorphism.ext (by simp)⟩
  rw [← Over.w g, IsOpenImmersion.lift_fac_assoc]
  exact Over.w (x ≫ G.target)

/-- For an open immersion `g` with invariant image, the arrow scheme of the restriction along `g` is
the fibre product of the source map with `g`. -/
theorem GroupoidScheme.isPullback_restrictionArrowsToArrows_of_isInvariantSet
    [IsOpenImmersion g.left] (hg : IsInvariantSet G (Set.range g.left)) :
    IsPullback (restrictionArrowsToArrows G g) (restrictionSource G g) G.source g := by
  have : Mono g := Over.mono_of_mono_left g
  have h (s : PullbackCone G.source g) :=
    GroupoidScheme.exists_lift_target_of_isInvariantSet G g hg s.fst s.snd s.condition
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (GroupoidScheme.restriction_condition G g).symm
    (fun s ↦ GroupoidScheme.restrictionLift G g s.fst s.snd (h s).choose s.condition.symm
      (h s).choose_spec)
    (fun s ↦ GroupoidScheme.restrictionLift_arrows ..)
    (fun s ↦ GroupoidScheme.restrictionLift_source ..) fun s m hm₁ hm₂ ↦ ?_)
  refine GroupoidScheme.restriction_hom_ext G g m _ ?_ ((cancel_mono g).1 ?_) ?_
  · rw [hm₂, GroupoidScheme.restrictionLift_source]
  · rw [Category.assoc, ← GroupoidScheme.restriction_condition', reassoc_of% hm₁,
      GroupoidScheme.restrictionLift_target, (h s).choose_spec]
  · rw [hm₁, GroupoidScheme.restrictionLift_arrows]

/-! ### Finite local freeness and affineness of the restriction -/

/-- The source map of the arrow scheme of the restriction along an invariant open immersion is
finite locally free. -/
theorem restrictionSource_isFiniteLocallyFree [IsOpenImmersion g.left]
    [IsFiniteLocallyFree G.source.left]
    (hinv : ∀ r : G.arrows.left, G.source.left r ∈ Set.range g.left →
      G.target.left r ∈ Set.range g.left) :
    IsFiniteLocallyFree (restrictionSource G g).left :=
  MorphismProperty.of_isPullback (P := @IsFiniteLocallyFree)
    ((GroupoidScheme.isPullback_restrictionArrowsToArrows_of_isInvariantSet G g hinv).map
      (Over.forget S)) ‹_›

/-- The source map of any groupoid scheme realizing the restriction along an invariant open
immersion is finite locally free. -/
theorem restriction_source_isFiniteLocallyFree (R : GroupoidScheme.Restriction G g)
    [IsOpenImmersion g.left] [IsFiniteLocallyFree G.source.left]
    (hinv : ∀ r : G.arrows.left, G.source.left r ∈ Set.range g.left →
      G.target.left r ∈ Set.range g.left.base) :
    IsFiniteLocallyFree R.groupoid.source.left := by
  rw [R.source_eq, Over.comp_left, Over.comp_left,
    MorphismProperty.cancel_left_of_respectsIso (P := @IsFiniteLocallyFree),
    MorphismProperty.cancel_right_of_respectsIso (P := @IsFiniteLocallyFree)]
  exact restrictionSource_isFiniteLocallyFree G g hinv

/-- The target map of any groupoid scheme realizing the restriction along an invariant open
immersion is finite locally free. -/
theorem restriction_target_isFiniteLocallyFree (R : GroupoidScheme.Restriction G g)
    [IsOpenImmersion g.left] [IsFiniteLocallyFree G.source.left]
    (hinv : ∀ r : G.arrows.left, G.source.left r ∈ Set.range g.left →
      G.target.left r ∈ Set.range g.left.base) :
    IsFiniteLocallyFree R.groupoid.target.left := by
  have : IsIso R.groupoid.inverse.left := groupoidInverse_left_isIso R.groupoid
  rw [← R.groupoid.source_inverse]
  change IsFiniteLocallyFree (R.groupoid.inverse.left ≫ R.groupoid.source.left)
  rw [MorphismProperty.cancel_left_of_respectsIso (P := @IsFiniteLocallyFree) _ _]
  exact restriction_source_isFiniteLocallyFree G g R hinv

/-- The arrow scheme of a restriction along an invariant open immersion with affine source is
affine. -/
theorem restriction_isAffine_arrows (R : GroupoidScheme.Restriction G g)
    [IsOpenImmersion g.left] [IsFiniteLocallyFree G.source.left] [IsAffine U'.left]
    (hinv : ∀ r : G.arrows.left, G.source.left r ∈ Set.range g.left →
      G.target.left r ∈ Set.range g.left.base) :
    IsAffine R.groupoid.arrows.left := by
  have hobj : R.groupoid.objects.left = U'.left := congrArg Over.left R.objects_eq
  have : IsAffine R.groupoid.objects.left := by rw [hobj]; infer_instance
  have : IsAffineHom R.groupoid.source.left :=
    (restriction_source_isFiniteLocallyFree G g R hinv).toIsAffineHom
  exact isAffine_of_isAffineHom R.groupoid.source.left

end AlgebraicGeometry

end
