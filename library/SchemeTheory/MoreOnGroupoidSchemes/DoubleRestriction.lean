/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/DoubleRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.GroupoidSchemes.Stabilizer.Compose
public import SchemeTheory.MoreOnGroupoidSchemes.IteratedRestriction

/-!
# Restricting a groupoid scheme twice

Let `(U, R, s, t, c)` be a groupoid scheme, `g : U' ⟶ U` and `g' : U'' ⟶ U'`, and `R'` the scheme of
arrows of the restriction along `g`.

## Main definitions

* `AlgebraicGeometry.doubleRestrictionDiagram`: the diagram with two cartesian squares

  ```
  U'' ×_{U'} R'  <---  (U' ×_U R) ×_U (U'' ×_U R)  --->  U'' ×_U R
       |                          |                          |
       U'       <---          U' ×_U R             --->       U
  ```

## References

* [Stacks Project, Tag 04MW](https://stacks.math.columbia.edu/tag/04MW)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- The fibre product `U' ×_{g, U, t} R`. -/
noncomputable abbrev firstArrowSource {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) : Over S :=
  pullback g G.target

/-- The morphism `s ∘ pr₁ : U' ×_{g, U, t} R ⟶ U`. -/
noncomputable abbrev firstSourceMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) : firstArrowSource G g ⟶ G.objects :=
  pullback.snd g G.target ≫ G.source

/-- The fibre product `U'' ×_{g ∘ g', U, t} R`. -/
noncomputable abbrev compositeArrowSource {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.objects) (g' : U'' ⟶ U') : Over S :=
  pullback (g' ≫ g) G.target

/-- The morphism `s ∘ pr₁ : U'' ×_{g ∘ g', U, t} R ⟶ U`. -/
noncomputable abbrev compositeSourceMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.objects) (g' : U'' ⟶ U') :
    compositeArrowSource G g g' ⟶ G.objects :=
  pullback.snd (g' ≫ g) G.target ≫ G.source

/-- The fibre product `(U' ×_{g, U, t} R) ×_U (U'' ×_{g ∘ g', U, t} R)` of the morphisms `s ∘ pr₁`:
pairs of arrows with the same source. -/
noncomputable abbrev commonSourcePairs {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.objects) (g' : U'' ⟶ U') : Over S :=
  pullback (firstSourceMap G g) (compositeSourceMap G g g')

/-- The fibre product `U'' ×_{g', U', t'} R'`, where `R'` is the scheme of arrows of the restriction
along `g`. -/
noncomputable abbrev secondArrowSource {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.objects) (g' : U'' ⟶ U') : Over S :=
  pullback g' (restrictionTarget G g)

/-- The morphism `s' ∘ pr₁ : U'' ×_{g', U', t'} R' ⟶ U'`. -/
noncomputable abbrev secondSourceMap {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.objects) (g' : U'' ⟶ U') :
    secondArrowSource G g g' ⟶ U' :=
  pullback.snd g' (restrictionTarget G g) ≫ restrictionSource G g

/-- The morphism `(r₀, r₁) ↦ r₁ ∘ r₀⁻¹` to `U'' ×_{U'} R'` with the two cartesian squares that it
defines. -/
structure DoubleRestrictionDiagram {S : Scheme.{u}} (G : GroupoidScheme S)
    {U' U'' : Over S} (g : U' ⟶ G.objects) (g' : U'' ⟶ U') where
  /-- The upper-left horizontal arrow. -/
  comparison : commonSourcePairs G g g' ⟶ secondArrowSource G g g'
  /-- Its `U''` component is the evident projection. -/
  comparison_fst :
    comparison ≫ pullback.fst g' (restrictionTarget G g) =
      pullback.snd (firstSourceMap G g) (compositeSourceMap G g g') ≫
        pullback.fst (g' ≫ g) G.target
  /-- Its source lift in the first restriction is the `U'` component of the
  first pair. -/
  comparison_source :
    comparison ≫ pullback.snd g' (restrictionTarget G g) ≫ restrictionSource G g =
      pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') ≫
        pullback.fst g G.target
  /-- The two arrows in the formula for the comparison are composable. -/
  comparison_composable :
    (pullback.snd (firstSourceMap G g) (compositeSourceMap G g g') ≫
        pullback.snd (g' ≫ g) G.target) ≫ G.source =
      (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') ≫
        pullback.snd g G.target ≫ G.inverse) ≫ G.target
  /-- On arrows of the original groupoid, the comparison sends `(r₀, r₁)` to
  `r₁ ∘ r₀⁻¹`. -/
  comparison_arrow :
    comparison ≫ pullback.snd g' (restrictionTarget G g) ≫
        restrictionArrowsToArrows G g =
      G.compose
        (pullback.snd (firstSourceMap G g) (compositeSourceMap G g g') ≫
          pullback.snd (g' ≫ g) G.target)
        (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') ≫
          pullback.snd g G.target ≫ G.inverse) comparison_composable
  /-- The left-hand square is cartesian. -/
  left_isPullback :
    IsPullback comparison
      (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g'))
      (secondSourceMap G g g') (pullback.fst g G.target)
  /-- The right-hand square is cartesian. -/
  right_isPullback :
    IsPullback
      (pullback.snd (firstSourceMap G g) (compositeSourceMap G g g'))
      (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g'))
      (compositeSourceMap G g g') (firstSourceMap G g)

/-- If `r₁ ∘ r₀ = r₁' ∘ r₀`, then `r₁ = r₁'`. -/
theorem _root_.DCAG.Groupoids.GroupoidScheme.eq_of_compose_eq {S : Scheme.{u}}
    (G : GroupoidScheme S) {T : Over S}
    {r₁ r₁' r₀ r₀' : T ⟶ G.arrows} {w : r₁ ≫ G.source = r₀ ≫ G.target}
    {w' : r₁' ≫ G.source = r₀' ≫ G.target} (h₀ : r₀ = r₀')
    (h : G.compose r₁ r₀ w = G.compose r₁' r₀' w') : r₁ = r₁' := by
  have := G.comp_source_isPullback.hom_ext h
    (by rw [pullback.lift_snd, pullback.lift_snd, h₀])
  simpa only [pullback.lift_fst] using congrArg (· ≫ pullback.fst G.source G.target) this

/-- For arrows `r` and `r₀` with the same source there is an arrow `r₁` with `r₁ ∘ r₀ = r`. -/
theorem _root_.DCAG.Groupoids.GroupoidScheme.exists_compose_eq {S : Scheme.{u}}
    (G : GroupoidScheme S) {T : Over S}
    (r r₀ : T ⟶ G.arrows) (h : r ≫ G.source = r₀ ≫ G.source) :
    ∃ (r₁ : T ⟶ G.arrows) (w : r₁ ≫ G.source = r₀ ≫ G.target), G.compose r₁ r₀ w = r := by
  obtain ⟨q, hq, hq₀⟩ := G.comp_source_isPullback.exists_lift r r₀ h
  have w : (q ≫ pullback.fst _ _) ≫ G.source = r₀ ≫ G.target := by
    rw [Category.assoc, pullback.condition, reassoc_of% hq₀]
  have hl : pullback.lift (q ≫ pullback.fst _ _) r₀ w = q :=
    pullback.hom_ext (pullback.lift_fst _ _ _) ((pullback.lift_snd _ _ _).trans hq₀.symm)
  exact ⟨_, w, (congrArg (· ≫ G.comp) hl).trans hq⟩

section Comparison

variable {S : Scheme.{u}} (G : GroupoidScheme S) {U' U'' : Over S} (g : U' ⟶ G.objects)
  (g' : U'' ⟶ U')

/-- For two arrows `r₀` and `r₁` with the same source, `r₁` and `r₀⁻¹` are composable. -/
theorem doubleRestrictionComparison_composable :
    (pullback.snd (firstSourceMap G g) (compositeSourceMap G g g') ≫
        pullback.snd (g' ≫ g) G.target) ≫ G.source =
      (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') ≫
        pullback.snd g G.target ≫ G.inverse) ≫ G.target := by
  simp only [Category.assoc, G.target_inverse]
  exact pullback.condition.symm

/-- The arrow `r₁ ∘ r₀⁻¹` of the restriction along `g`, for two arrows with the same source. -/
noncomputable def doubleRestrictionComparisonArrow :
    commonSourcePairs G g g' ⟶ restrictionArrows G g :=
  GroupoidScheme.restrictionArrowsLift g
    (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') ≫ pullback.fst g G.target)
    (pullback.snd (firstSourceMap G g) (compositeSourceMap G g g') ≫
      pullback.fst (g' ≫ g) G.target ≫ g')
    (G.compose _ _ (doubleRestrictionComparison_composable G g g'))
    (by
      rw [groupoidCompose_source, Category.assoc, Category.assoc, Category.assoc, G.source_inverse]
      exact congrArg (_ ≫ ·) pullback.condition)
    (by
      rw [groupoidCompose_target, Category.assoc, Category.assoc, Category.assoc]
      exact congrArg (_ ≫ ·) pullback.condition)

/-- The morphism `(r₀, r₁) ↦ r₁ ∘ r₀⁻¹` from `commonSourcePairs` to `U'' ×_{U'} R'`. -/
noncomputable def doubleRestrictionComparison :
    commonSourcePairs G g g' ⟶ secondArrowSource G g g' :=
  pullback.lift
    (pullback.snd (firstSourceMap G g) (compositeSourceMap G g g') ≫
      pullback.fst (g' ≫ g) G.target)
    (doubleRestrictionComparisonArrow G g g')
    ((Category.assoc _ _ _).trans (GroupoidScheme.restrictionArrowsLift_target _ _ _ _ _ _).symm)

/-- `doubleRestrictionComparison` respects the projections to `U''`. -/
theorem doubleRestrictionComparison_fst :
    doubleRestrictionComparison G g g' ≫ pullback.fst g' (restrictionTarget G g) =
      pullback.snd (firstSourceMap G g) (compositeSourceMap G g g') ≫
        pullback.fst (g' ≫ g) G.target :=
  pullback.lift_fst _ _ _

/-- `doubleRestrictionComparison` maps a pair to the arrow `r₁ ∘ r₀⁻¹` of the restriction. -/
theorem doubleRestrictionComparison_snd :
    doubleRestrictionComparison G g g' ≫ pullback.snd g' (restrictionTarget G g) =
      doubleRestrictionComparisonArrow G g g' :=
  pullback.lift_snd _ _ _

/-- The source of `r₁ ∘ r₀⁻¹` is the point of `U'`. -/
theorem doubleRestrictionComparison_source :
    doubleRestrictionComparison G g g' ≫ pullback.snd g' (restrictionTarget G g) ≫
        restrictionSource G g =
      pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') ≫ pullback.fst g G.target := by
  rw [reassoc_of% (doubleRestrictionComparison_snd G g g')]
  exact GroupoidScheme.restrictionArrowsLift_source _ _ _ _ _ _

/-- The arrow of `G` of `doubleRestrictionComparison` is `r₁ ∘ r₀⁻¹`. -/
theorem doubleRestrictionComparison_arrow :
    doubleRestrictionComparison G g g' ≫ pullback.snd g' (restrictionTarget G g) ≫
        restrictionArrowsToArrows G g =
      G.compose _ _ (doubleRestrictionComparison_composable G g g') := by
  rw [reassoc_of% (doubleRestrictionComparison_snd G g g')]
  exact GroupoidScheme.restrictionArrowsLift_arrow _ _ _ _ _ _

/-- A pair `(r₀, r₁)` is determined by `r₀`, the point of `U''` and the arrow `r₁ ∘ r₀⁻¹`. -/
private theorem commonSourcePairs_hom_ext {T : Over S} {x y : T ⟶ commonSourcePairs G g g'}
    (h : x ≫ doubleRestrictionComparison G g g' = y ≫ doubleRestrictionComparison G g g')
    (h₀ : x ≫ pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') =
      y ≫ pullback.fst (firstSourceMap G g) (compositeSourceMap G g g')) : x = y := by
  refine pullback.hom_ext h₀ (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, Category.assoc, ← doubleRestrictionComparison_fst, reassoc_of% h]
  · have ha := congrArg (· ≫ pullback.snd g' (restrictionTarget G g) ≫
      restrictionArrowsToArrows G g) h
    simp only [Category.assoc, doubleRestrictionComparison_arrow, groupoidCompose_pre] at ha
    simpa only [Category.assoc] using G.eq_of_compose_eq (by rw [reassoc_of% h₀]) ha

/-- Every point of `U'' ×_{U'} R'` and arrow `r₀` over the same point of `U'` come from a pair `(r₀,
r₁)`. -/
private theorem exists_lift_commonSourcePairs {T : Over S} (c : T ⟶ secondArrowSource G g g')
    (a : T ⟶ firstArrowSource G g) (h : c ≫ secondSourceMap G g g' = a ≫ pullback.fst g G.target) :
    ∃ x : T ⟶ commonSourcePairs G g g', x ≫ doubleRestrictionComparison G g g' = c ∧
      x ≫ pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') = a := by
  have hs : c ≫ pullback.snd g' (restrictionTarget G g) ≫ restrictionSource G g =
      a ≫ pullback.fst g G.target := h
  obtain ⟨r₁, w, hr⟩ := G.exists_compose_eq
    (c ≫ pullback.snd g' (restrictionTarget G g) ≫ restrictionArrowsToArrows G g)
    (a ≫ pullback.snd g G.target ≫ G.inverse) (by
      simp only [Category.assoc, G.source_inverse, ← GroupoidScheme.restriction_condition]
      rw [reassoc_of% hs, pullback.condition])
  have ht : (c ≫ pullback.fst g' (restrictionTarget G g)) ≫ g' ≫ g = r₁ ≫ G.target := by
    rw [← groupoidCompose_target G r₁ _ w, hr]
    simp only [Category.assoc, GroupoidScheme.restriction_condition', pullback.condition_assoc]
  have hw : a ≫ firstSourceMap G g = pullback.lift _ r₁ ht ≫ compositeSourceMap G g g' := by
    have h₁ : pullback.lift _ r₁ ht ≫ compositeSourceMap G g g' = r₁ ≫ G.source :=
      pullback.lift_snd_assoc _ _ _ _
    rw [h₁, w, Category.assoc, Category.assoc, G.target_inverse, firstSourceMap]
  let x : T ⟶ commonSourcePairs G g g' := pullback.lift a (pullback.lift _ r₁ ht) hw
  have hx₀ : x ≫ pullback.fst (firstSourceMap G g) (compositeSourceMap G g g') = a :=
    pullback.lift_fst _ _ _
  have hx₁ : x ≫ pullback.snd (firstSourceMap G g) (compositeSourceMap G g g') =
      pullback.lift _ r₁ ht := pullback.lift_snd _ _ _
  have hf : x ≫ doubleRestrictionComparison G g g' ≫ pullback.fst g' (restrictionTarget G g) =
      c ≫ pullback.fst g' (restrictionTarget G g) := by
    rw [doubleRestrictionComparison_fst, reassoc_of% hx₁, pullback.lift_fst]
  refine ⟨x, pullback.hom_ext ((Category.assoc _ _ _).trans hf)
    (GroupoidScheme.restriction_hom_ext G g _ _ ?_ ?_ ?_), hx₀⟩
  · simp only [Category.assoc, doubleRestrictionComparison_source, reassoc_of% hx₀, hs]
  · simp only [Category.assoc, ← pullback.condition, reassoc_of% hf]
  · simp only [Category.assoc, doubleRestrictionComparison_arrow, groupoidCompose_pre]
    refine (groupoidCompose_arrow_eq _ _ _ _ _ w ?_ ?_).trans hr
    · rw [reassoc_of% hx₁, pullback.lift_snd]
    · rw [reassoc_of% hx₀]

/-- The square of `doubleRestrictionComparison` and the projections to `U'` is cartesian. -/
theorem isPullback_doubleRestrictionComparison :
    IsPullback (doubleRestrictionComparison G g g')
      (pullback.fst (firstSourceMap G g) (compositeSourceMap G g g'))
      (secondSourceMap G g g') (pullback.fst g G.target) :=
  .mk' (doubleRestrictionComparison_source G g g') (fun _ _ _ ↦ commonSourcePairs_hom_ext G g g')
    fun _ ↦ exists_lift_commonSourcePairs G g g'

/-- Let `(U, R, s, t, c)` be a groupoid scheme, `g : U' ⟶ U` and `g' : U'' ⟶ U'`. Then
`(U' ×_U R) ×_U (U'' ×_U R)` is the base change of `U'' ×_{U'} R' ⟶ U'` along `U' ×_U R ⟶ U'`, by
`(r₀, r₁) ↦ r₁ ∘ r₀⁻¹`. -/
@[stacks 04MW]
noncomputable def doubleRestrictionDiagram : DoubleRestrictionDiagram G g g' where
  comparison := doubleRestrictionComparison G g g'
  comparison_fst := doubleRestrictionComparison_fst G g g'
  comparison_source := doubleRestrictionComparison_source G g g'
  comparison_composable := doubleRestrictionComparison_composable G g g'
  comparison_arrow := doubleRestrictionComparison_arrow G g g'
  left_isPullback := isPullback_doubleRestrictionComparison G g g'
  right_isPullback := (IsPullback.of_hasPullback _ _).flip

end Comparison

end AlgebraicGeometry
