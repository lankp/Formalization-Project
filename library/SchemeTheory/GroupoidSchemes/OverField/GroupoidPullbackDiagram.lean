/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/GroupoidPullbackDiagram.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation

/-!
# The pullback diagram of a groupoid scheme

For a groupoid scheme, a pair of arrows with the same target can be changed into a composable
pair by sending `(α, β)` to `(α, α⁻¹ ∘ β)`.  This change of coordinates is an isomorphism, and
it fits into the standard commutative diagram whose two lower squares are cartesian.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.inverseCompSnd` composes the inverse of the first arrow of
  a pair with equal targets with its second arrow.
* `AlgebraicGeometry.GroupoidScheme.targetPullbackToComposable` is the change-of-coordinates
  morphism from pairs with equal target to composable pairs.

## Main results

* `AlgebraicGeometry.GroupoidScheme.targetPullbackToComposable_fst` and
  `AlgebraicGeometry.GroupoidScheme.targetPullbackToComposable_comp` give the two commutative
  triangles in the top left of the diagram.
* `AlgebraicGeometry.GroupoidScheme.targetPullbackToComposable_isIso` says that the two top
  rows are isomorphic through the displayed vertical maps.
* `DCAG.Groupoids.GroupoidScheme.comp_source_isPullback` gives a lower cartesian square.

## References

* [Stacks Project, Tag 03C6](https://stacks.math.columbia.edu/tag/03C6)
* [Stacks Project, Tag 04LG](https://stacks.math.columbia.edu/tag/04LG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

namespace AlgebraicGeometry.GroupoidScheme

universe u

/-- For two arrows with the same target, form the composite of the inverse of the first
arrow with the second arrow. -/
@[implicit_reducible]
noncomputable def inverseCompSnd {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S) :
    pullback G.target G.target ⟶ G.arrows :=
  pullback.lift (pullback.fst G.target G.target ≫ G.inverse)
      (pullback.snd G.target G.target)
      (by simp only [Category.assoc, G.source_inverse, pullback.condition]) ≫
    G.comp

/-- The vertical map in the top left of the diagram: it sends a pair `(α, β)` with equal
targets to the composable pair `(α, α⁻¹ ∘ β)`. -/
@[stacks 03C6 "the vertical comparison",
  implicit_reducible,
  stacks 04LG "the vertical map `(pr₀, c ∘ (i, 1))` of the displayed diagram"]
noncomputable def targetPullbackToComposable {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S) :
    pullback G.target G.target ⟶ pullback G.source G.target :=
  pullback.lift (pullback.fst G.target G.target) (inverseCompSnd G)
    (by
      simp only [inverseCompSnd, Category.assoc, G.target_comp,
        pullback.lift_fst_assoc, G.target_inverse])

/-- The comparison map preserves the first projection.  This is the lower of the two
commutative triangles in the top left of the diagram. -/
@[stacks 03C6 "commutativity with the first projection",
  stacks 04LG "commutativity: the left square between the two top rows taken with the first \
    projections"]
theorem targetPullbackToComposable_fst {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S) :
    targetPullbackToComposable G ≫ pullback.fst G.source G.target =
      pullback.fst G.target G.target :=
  pullback.lift_fst _ _ _

/-- Composing `x` with `b` is `b` when `x` is the identity over the target of `b`. -/
private theorem lift_comp_eq_of_eq_target_identity {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S) {T : Over S} (x b : T ⟶ G.arrows)
    (w : x ≫ G.source = b ≫ G.target) (hx : x = b ≫ G.target ≫ G.identity) :
    pullback.lift x b w ≫ G.comp = b := by
  subst hx
  exact G.left_identity T b w

/-- Composing a pair after the change of coordinates recovers its second member.  This is
the upper of the two commutative triangles in the top left of the diagram. -/
@[stacks 03C6 "commutativity with composition",
  stacks 04LG "commutativity: the left square between the two top rows taken with the second \
    projection on top and the composition along the bottom"]
theorem targetPullbackToComposable_comp {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S) :
    targetPullbackToComposable G ≫ G.comp = pullback.snd G.target G.target := by
  simp only [targetPullbackToComposable, inverseCompSnd]
  let P := pullback G.target G.target
  let a : P ⟶ G.arrows := pullback.fst G.target G.target
  let b : P ⟶ G.arrows := pullback.snd G.target G.target
  have wab : a ≫ G.target = b ≫ G.target := pullback.condition
  have wainv : a ≫ G.source = (a ≫ G.inverse) ≫ G.target := by
    simp only [Category.assoc, G.target_inverse]
  have winvb : (a ≫ G.inverse) ≫ G.source = b ≫ G.target := by
    simpa only [Category.assoc, G.source_inverse] using wab
  have wleft :
      (pullback.lift a (a ≫ G.inverse) wainv ≫ G.comp) ≫ G.source = b ≫ G.target := by
    simpa only [Category.assoc, G.source_comp, pullback.lift_snd_assoc,
      G.source_inverse] using wab
  have wright :
      a ≫ G.source = (pullback.lift (a ≫ G.inverse) b winvb ≫ G.comp) ≫ G.target := by
    simp only [Category.assoc, G.target_comp, pullback.lift_fst_assoc, G.target_inverse]
  rw [← G.assoc P a (a ≫ G.inverse) b wainv winvb wleft wright]
  exact lift_comp_eq_of_eq_target_identity G _ b _
    ((G.right_inverse P a wainv).trans (by rw [← Category.assoc, wab, Category.assoc]))

/-- The vertical comparison between pairs with the same target and composable pairs is an
isomorphism. -/
@[stacks 03C6 "the top rows are isomorphic",
  stacks 04LG "the two top rows are isomorphic via the vertical maps given"]
theorem targetPullbackToComposable_isIso {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S) :
    IsIso (targetPullbackToComposable G) := by
  have h : targetPullbackToComposable G = ((IsPullback.of_hasPullback _ _).isoIsPullback _ _
      (DCAG.Groupoids.GroupoidScheme.target_comp_isPullback G)).hom := by
    refine (DCAG.Groupoids.GroupoidScheme.target_comp_isPullback G).hom_ext ?_ ?_
    · rw [targetPullbackToComposable_fst, IsPullback.isoIsPullback_hom_fst]
    · rw [targetPullbackToComposable_comp, IsPullback.isoIsPullback_hom_snd]
  rw [h]
  infer_instance

add_to_stacks 04LG "cartesianness: the upper of the two lower left squares, the one taken \
    with the composition on top and the source along the bottom"
  DCAG.Groupoids.GroupoidScheme.comp_source_isPullback

end AlgebraicGeometry.GroupoidScheme

end
