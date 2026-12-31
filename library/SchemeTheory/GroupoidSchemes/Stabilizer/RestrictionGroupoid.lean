/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/RestrictionGroupoid.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Stabilizer.Evaluation
public import SchemeTheory.GroupoidSchemes.Stabilizer.Restriction

/-!
# Restricting a groupoid scheme

A groupoid scheme `G` can be restricted along an arbitrary morphism `g` to its scheme of
objects.  The restriction is again a groupoid scheme, with the arrow scheme of
`AlgebraicGeometry.restrictionArrows`, and it comes with a canonical morphism to `G` which on
generalized points is the full subgroupoid induced along `g`.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.Restriction` records the restricted groupoid, its
  structure maps, its canonical morphism to `G`, and the universal property.
* `AlgebraicGeometry.GroupoidScheme.restrict` constructs it.

## References

* [Stacks Project, Tag 02VB](https://stacks.math.columbia.edu/tag/02VB)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-- The data and universal property of the restriction of a groupoid scheme along a map to its
scheme of objects. -/
structure Restriction {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S) {U' : Over S}
    (g : U' ⟶ G.objects) where
  /-- The restricted groupoid scheme. -/
  groupoid : DCAG.Groupoids.GroupoidScheme S
  /-- Its scheme of objects is the domain of the restricting map. -/
  objects_eq : groupoid.objects = U'
  /-- Its scheme of arrows is the iterated fibre product of the source and target maps. -/
  arrows_eq : groupoid.arrows = restrictionArrows G g
  /-- Its source map is the projection to the lift of the source. -/
  source_eq : groupoid.source =
    eqToHom arrows_eq ≫ restrictionSource G g ≫ eqToHom objects_eq.symm
  /-- Its target map is the projection to the lift of the target. -/
  target_eq : groupoid.target =
    eqToHom arrows_eq ≫ restrictionTarget G g ≫ eqToHom objects_eq.symm
  /-- The canonical morphism from the restricted groupoid to the original one. -/
  hom : DCAG.Groupoids.GroupoidScheme.Hom groupoid G
  /-- The map on objects is the restricting map. -/
  mapObjects_eq : hom.mapObjects = eqToHom objects_eq ≫ g
  /-- The map on arrows is the canonical projection from the iterated fibre product. -/
  mapArrows_eq : hom.mapArrows = eqToHom arrows_eq ≫ restrictionArrowsToArrows G g
  /-- On every test scheme, the canonical functor identifies the restriction with the full
  groupoid induced on the objects mapping to the original groupoid. -/
  evaluation_fullyFaithful : ∀ T : Over S, Nonempty (hom.evaluation T).FullyFaithful

section Construction

variable {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects)

/-- Composable arrows of the restriction are composable in `G`. -/
private theorem restriction_composable {T : Over S} {a b : T ⟶ restrictionArrows G g}
    (w : a ≫ restrictionSource G g = b ≫ restrictionTarget G g) :
    (a ≫ restrictionArrowsToArrows G g) ≫ G.source =
      (b ≫ restrictionArrowsToArrows G g) ≫ G.target := by
  rw [Category.assoc, Category.assoc, ← restriction_condition, restriction_condition',
    reassoc_of% w]

/-- The identity section of the restriction. -/
private noncomputable def restrictionIdentity : U' ⟶ restrictionArrows G g :=
  restrictionLift G g (g ≫ G.identity) (𝟙 U') (𝟙 U') (by simp [G.source_identity])
    (by simp [G.target_identity])

/-- The inverse of the restriction. -/
private noncomputable def restrictionInverse : restrictionArrows G g ⟶ restrictionArrows G g :=
  restrictionLift G g (restrictionArrowsToArrows G g ≫ G.inverse) (restrictionTarget G g)
    (restrictionSource G g) (by simp [G.source_inverse]) (by simp [G.target_inverse])

/-- The composition of the restriction. -/
private noncomputable def restrictionComp :
    pullback (restrictionSource G g) (restrictionTarget G g) ⟶ restrictionArrows G g :=
  restrictionLift G g
    (pullback.lift _ _ (restriction_composable G g pullback.condition) ≫ G.comp)
    (pullback.snd _ _ ≫ restrictionSource G g) (pullback.fst _ _ ≫ restrictionTarget G g)
    (by rw [Category.assoc, Category.assoc, G.source_comp, pullback.lift_snd_assoc,
      restriction_condition, Category.assoc])
    (by rw [Category.assoc, Category.assoc, G.target_comp, pullback.lift_fst_assoc,
      ← restriction_condition', Category.assoc])

variable {T : Over S} (a b : T ⟶ restrictionArrows G g)
  (w : a ≫ restrictionSource G g = b ≫ restrictionTarget G g)

/-- The source of a composite of arrows of the restriction. -/
private theorem lift_restrictionComp_source :
    (pullback.lift a b w ≫ restrictionComp G g) ≫ restrictionSource G g =
      b ≫ restrictionSource G g := by
  rw [Category.assoc, restrictionComp, restrictionLift_source, pullback.lift_snd_assoc]

/-- The target of a composite of arrows of the restriction. -/
private theorem lift_restrictionComp_target :
    (pullback.lift a b w ≫ restrictionComp G g) ≫ restrictionTarget G g =
      a ≫ restrictionTarget G g := by
  rw [Category.assoc, restrictionComp, restrictionLift_target, pullback.lift_fst_assoc]

/-- The underlying arrow of a composite of arrows of the restriction. -/
private theorem lift_restrictionComp_arrows :
    (pullback.lift a b w ≫ restrictionComp G g) ≫ restrictionArrowsToArrows G g =
      pullback.lift _ _ (restriction_composable G g w) ≫ G.comp := by
  rw [Category.assoc, restrictionComp, restrictionLift_arrows, ← Category.assoc]
  refine congrArg (· ≫ G.comp) (pullback.hom_ext ?_ ?_)
  · rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc]
  · rw [Category.assoc, pullback.lift_snd, pullback.lift_snd, pullback.lift_snd_assoc]

variable {a b} in
/-- A composite of arrows of the restriction is `x` if it has the source and the target of `x` and
the composite of the underlying arrows is the underlying arrow of `x`. -/
private theorem lift_restrictionComp_eq {x : T ⟶ restrictionArrows G g}
    (hs : b ≫ restrictionSource G g = x ≫ restrictionSource G g)
    (ht : a ≫ restrictionTarget G g = x ≫ restrictionTarget G g)
    (h : ∀ w', pullback.lift (a ≫ restrictionArrowsToArrows G g)
      (b ≫ restrictionArrowsToArrows G g) w' ≫ G.comp = x ≫ restrictionArrowsToArrows G g) :
    pullback.lift a b w ≫ restrictionComp G g = x :=
  restriction_hom_ext G g _ _ ((lift_restrictionComp_source G g a b w).trans hs)
    ((lift_restrictionComp_target G g a b w).trans ht)
    ((lift_restrictionComp_arrows G g a b w).trans (h _))

/-- Composition in the restriction is associative. -/
private theorem restrictionComp_assoc (a b c : T ⟶ restrictionArrows G g)
    (hab : a ≫ restrictionSource G g = b ≫ restrictionTarget G g)
    (hbc : b ≫ restrictionSource G g = c ≫ restrictionTarget G g)
    (w₁ : (pullback.lift a b hab ≫ restrictionComp G g) ≫ restrictionSource G g =
      c ≫ restrictionTarget G g)
    (w₂ : a ≫ restrictionSource G g =
      (pullback.lift b c hbc ≫ restrictionComp G g) ≫ restrictionTarget G g) :
    pullback.lift (pullback.lift a b hab ≫ restrictionComp G g) c w₁ ≫ restrictionComp G g =
      pullback.lift a (pullback.lift b c hbc ≫ restrictionComp G g) w₂ ≫
        restrictionComp G g := by
  refine restriction_hom_ext G g _ _ ?_ ?_ ?_
  · simp only [lift_restrictionComp_source]
  · simp only [lift_restrictionComp_target]
  · simp only [lift_restrictionComp_arrows]
    exact G.assoc T _ _ _ (restriction_composable G g hab) (restriction_composable G g hbc)
      (by simpa only [Category.assoc, G.source_comp, pullback.lift_snd_assoc] using
        restriction_composable G g hbc)
      (by simpa only [Category.assoc, G.target_comp, pullback.lift_fst_assoc] using
        restriction_composable G g hab)

end Construction

/-- The groupoid scheme on the arrow scheme of a restriction. -/
private noncomputable def restrictionGroupoid {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects) :
    DCAG.Groupoids.GroupoidScheme S where
  objects := U'
  arrows := restrictionArrows G g
  source := restrictionSource G g
  target := restrictionTarget G g
  comp := restrictionComp G g
  identity := restrictionIdentity G g
  inverse := restrictionInverse G g
  source_identity := restrictionLift_source ..
  target_identity := restrictionLift_target ..
  source_inverse := restrictionLift_source ..
  target_inverse := restrictionLift_target ..
  source_comp := restrictionLift_source ..
  target_comp := restrictionLift_target ..
  left_identity T f w := lift_restrictionComp_eq G g w rfl (by simp [restrictionIdentity])
    fun _ ↦ by simpa [restrictionIdentity, restriction_condition'_assoc] using
      G.left_identity T (f ≫ restrictionArrowsToArrows G g) (by simp [G.source_identity])
  right_identity T f w := lift_restrictionComp_eq G g w (by simp [restrictionIdentity]) rfl
    fun _ ↦ by simpa [restrictionIdentity, restriction_condition_assoc] using
      G.right_identity T (f ≫ restrictionArrowsToArrows G g) (by simp [G.target_identity])
  left_inverse T f w := lift_restrictionComp_eq G g w (by simp [restrictionIdentity])
    (by simp [restrictionIdentity, restrictionInverse])
    fun _ ↦ by simpa [restrictionIdentity, restrictionInverse,
      restriction_condition_assoc] using
      G.left_inverse T (f ≫ restrictionArrowsToArrows G g) (by simp [G.source_inverse])
  right_inverse T f w := lift_restrictionComp_eq G g w
    (by simp [restrictionIdentity, restrictionInverse]) (by simp [restrictionIdentity])
    fun _ ↦ by simpa [restrictionIdentity, restrictionInverse,
      restriction_condition'_assoc] using
      G.right_inverse T (f ≫ restrictionArrowsToArrows G g) (by simp [G.target_inverse])
  assoc _ a b c hab hbc w₁ w₂ := restrictionComp_assoc G g a b c hab hbc w₁ w₂

/-- The morphism from the restriction of a groupoid scheme to the groupoid scheme. -/
private noncomputable def restrictionGroupoidHom {S : Scheme.{u}}
    (G : DCAG.Groupoids.GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects) :
    DCAG.Groupoids.GroupoidScheme.Hom (restrictionGroupoid G g) G where
  mapObjects := g
  mapArrows := restrictionArrowsToArrows G g
  map_source := (restriction_condition G g).symm
  map_target := restriction_condition' G g
  map_identity := by
    change g ≫ G.identity = restrictionIdentity G g ≫ restrictionArrowsToArrows G g
    rw [restrictionIdentity, restrictionLift_arrows]
  map_comp _ a b w _ := lift_restrictionComp_arrows G g a b w

/-- Restriction of a groupoid scheme along a morphism to its scheme of objects. -/
@[no_expose, stacks 02VB,
  stacks 02VC "the restriction R|_{U'} of a groupoid scheme to U', with its morphism to the",
  stacks 04MN "R' is the iterated fibre product of the displayed diagram and s', t' are its"]
noncomputable def restrict {S : Scheme.{u}} (G : DCAG.Groupoids.GroupoidScheme S)
    {U' : Over S} (g : U' ⟶ G.objects) : Restriction G g where
  groupoid := restrictionGroupoid G g
  objects_eq := rfl
  arrows_eq := rfl
  source_eq := ((Category.id_comp _).trans (Category.comp_id _)).symm
  target_eq := ((Category.id_comp _).trans (Category.comp_id _)).symm
  hom := restrictionGroupoidHom G g
  mapObjects_eq := (Category.id_comp _).symm
  mapArrows_eq := (Category.id_comp _).symm
  evaluation_fullyFaithful T := ⟨{
    preimage {x y} f :=
      ⟨restrictionLift G g f.arrow x y f.source_eq.symm f.target_eq.symm,
        restrictionLift_source .., restrictionLift_target ..⟩
    map_preimage {x y} f := DCAG.Groupoids.GroupoidScheme.EvaluationHom.ext
      (restrictionLift_arrows G g f.arrow x y f.source_eq.symm f.target_eq.symm)
    preimage_map {x y} f := DCAG.Groupoids.GroupoidScheme.EvaluationHom.ext <|
      let f' := ((restrictionGroupoidHom G g).evaluation T).map f
      have hs := f'.source_eq.symm
      have ht := f'.target_eq.symm
      restriction_hom_ext G g _ _
        ((restrictionLift_source G g f'.arrow x y hs ht).trans f.source_eq.symm)
        ((restrictionLift_target G g f'.arrow x y hs ht).trans f.target_eq.symm)
        (restrictionLift_arrows G g f'.arrow x y hs ht) }⟩

end AlgebraicGeometry.GroupoidScheme

end
