/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/OverField/GroupoidBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Pullback

/-!
# Base change of a groupoid scheme

A groupoid scheme can be pulled back along an arbitrary morphism of base schemes.  The
projections of the two pulled-back schemes are compatible with all the groupoid structure maps.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.HomOver` is a morphism of groupoid schemes lying over a
  morphism of their base schemes.
* `AlgebraicGeometry.GroupoidScheme.BaseChange` packages a groupoid scheme together with a
  cartesian projection to the original groupoid scheme.

## Main results

* `AlgebraicGeometry.GroupoidScheme.exists_baseChange` constructs the base change of a groupoid
  scheme.

## References

* [Stacks Project, Tag 0DT8](https://stacks.math.columbia.edu/tag/0DT8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

namespace AlgebraicGeometry.GroupoidScheme

universe u

/-- A morphism of groupoid schemes whose map on bases is `f`.

The functor `Over.map f` regards an object over `S'` as an object over `S`, so the two
displayed maps are morphisms in the same over category as the structure maps of `G`. -/
structure HomOver {S S' : Scheme.{u}} (f : S' ⟶ S)
    (G' : DCAG.Groupoids.GroupoidScheme S') (G : DCAG.Groupoids.GroupoidScheme S) where
  /-- The map on objects. -/
  mapObjects : (Over.map f).obj G'.objects ⟶ G.objects
  /-- The map on arrows. -/
  mapArrows : (Over.map f).obj G'.arrows ⟶ G.arrows
  map_source : mapArrows ≫ G.source = (Over.map f).map G'.source ≫ mapObjects
  map_target : mapArrows ≫ G.target = (Over.map f).map G'.target ≫ mapObjects
  map_identity : mapObjects ≫ G.identity = (Over.map f).map G'.identity ≫ mapArrows
  map_comp : ∀ (T : Over S') (a b : T ⟶ G'.arrows)
      (w : a ≫ G'.source = b ≫ G'.target)
      (w' : ((Over.map f).map a ≫ mapArrows) ≫ G.source =
        ((Over.map f).map b ≫ mapArrows) ≫ G.target),
    (Over.map f).map (G'.compose a b w) ≫ mapArrows =
      G.compose ((Over.map f).map a ≫ mapArrows)
        ((Over.map f).map b ≫ mapArrows) w'

/-- A base change of `G` along `f`, including its canonical projection.

The last two fields assert that its object and arrow schemes are the fibre products with
`S'`. -/
structure BaseChange {S S' : Scheme.{u}} (f : S' ⟶ S)
    (G : DCAG.Groupoids.GroupoidScheme S) where
  /-- The groupoid scheme over the new base. -/
  groupoid : DCAG.Groupoids.GroupoidScheme S'
  /-- The projection to the original groupoid scheme. -/
  projection : HomOver f groupoid G
  isPullback_objects : IsPullback projection.mapObjects.left groupoid.objects.hom G.objects.hom f
  isPullback_arrows : IsPullback projection.mapArrows.left groupoid.arrows.hom G.arrows.hom f

/-! ### Construction of the base change -/

section BaseChangeConstruction

variable {S S' : Scheme.{u}} (f : S' ⟶ S)

/-- The projection of a composite with a base-changed morphism. -/
private theorem map_comp_counit {X Y : Over S} {T : Over S'} (a : T ⟶ (Over.pullback f).obj X)
    (g : X ⟶ Y) :
    (Over.map f).map (a ≫ (Over.pullback f).map g) ≫ (Over.mapPullbackAdj f).counit.app Y =
      ((Over.map f).map a ≫ (Over.mapPullbackAdj f).counit.app X) ≫ g := by
  simpa only [Functor.map_comp, Functor.comp_map, Category.assoc, Functor.id_map] using
    congrArg ((Over.map f).map a ≫ ·) ((Over.mapPullbackAdj f).counit.naturality g)

/-- Two morphisms to a base change over `S'` agree if their projections agree. -/
private theorem hom_ext_of_map_comp_counit {X : Over S} {T : Over S'}
    {x y : T ⟶ (Over.pullback f).obj X}
    (h : (Over.map f).map x ≫ (Over.mapPullbackAdj f).counit.app X =
      (Over.map f).map y ≫ (Over.mapPullbackAdj f).counit.app X) : x = y :=
  ((Over.mapPullbackAdj f).homEquiv T X).symm.injective
    (by simpa only [Adjunction.homEquiv_counit] using h)

variable (G : DCAG.Groupoids.GroupoidScheme S)

/-- The projections of composable arrows of the base change are composable. -/
private theorem projection_composable {T : Over S'} (a b : T ⟶ (Over.pullback f).obj G.arrows)
    (w : a ≫ (Over.pullback f).map G.source = b ≫ (Over.pullback f).map G.target) :
    ((Over.map f).map a ≫ (Over.mapPullbackAdj f).counit.app G.arrows) ≫ G.source =
      ((Over.map f).map b ≫ (Over.mapPullbackAdj f).counit.app G.arrows) ≫ G.target := by
  rw [← map_comp_counit, w, map_comp_counit]

/-- The composition of the base change. -/
private noncomputable def baseChangeComp :
    pullback ((Over.pullback f).map G.source) ((Over.pullback f).map G.target) ⟶
      (Over.pullback f).obj G.arrows :=
  (PreservesPullback.iso (Over.pullback f) G.source G.target).inv ≫ (Over.pullback f).map G.comp

/-- The projection of a composite of arrows of the base change is the composite of the
projections. -/
private theorem map_lift_comp_counit {T : Over S'} (a b : T ⟶ (Over.pullback f).obj G.arrows)
    (w : a ≫ (Over.pullback f).map G.source = b ≫ (Over.pullback f).map G.target) :
    (Over.map f).map (pullback.lift a b w ≫ baseChangeComp f G) ≫
        (Over.mapPullbackAdj f).counit.app G.arrows =
      pullback.lift ((Over.map f).map a ≫ (Over.mapPullbackAdj f).counit.app G.arrows)
        ((Over.map f).map b ≫ (Over.mapPullbackAdj f).counit.app G.arrows)
        (projection_composable f G a b w) ≫ G.comp := by
  rw [baseChangeComp, ← Category.assoc, map_comp_counit]
  refine congrArg (· ≫ G.comp) (pullback.hom_ext ?_ ?_)
  · rw [← map_comp_counit, Category.assoc, PreservesPullback.iso_inv_fst, pullback.lift_fst,
      pullback.lift_fst]
  · rw [← map_comp_counit, Category.assoc, PreservesPullback.iso_inv_snd, pullback.lift_snd,
      pullback.lift_snd]

variable {f G} in
/-- A composite of arrows of the base change is `x` if the composite of the projections is the
projection of `x`. -/
private theorem lift_baseChangeComp_eq {T : Over S'} {a b x : T ⟶ (Over.pullback f).obj G.arrows}
    (w : a ≫ (Over.pullback f).map G.source = b ≫ (Over.pullback f).map G.target)
    {a' b' : (Over.map f).obj T ⟶ G.arrows}
    (ha : (Over.map f).map a ≫ (Over.mapPullbackAdj f).counit.app G.arrows = a')
    (hb : (Over.map f).map b ≫ (Over.mapPullbackAdj f).counit.app G.arrows = b')
    (h : ∀ w', pullback.lift a' b' w' ≫ G.comp =
      (Over.map f).map x ≫ (Over.mapPullbackAdj f).counit.app G.arrows) :
    pullback.lift a b w ≫ baseChangeComp f G = x := by
  subst ha hb
  exact hom_ext_of_map_comp_counit f ((map_lift_comp_counit f G a b w).trans (h _))

/-- The projection of a composite with two base-changed morphisms. -/
private theorem map_comp_comp_counit {X Y Z : Over S} {T : Over S'}
    (a : T ⟶ (Over.pullback f).obj X) (g : X ⟶ Y) (h : Y ⟶ Z) :
    (Over.map f).map (a ≫ (Over.pullback f).map g ≫ (Over.pullback f).map h) ≫
        (Over.mapPullbackAdj f).counit.app Z =
      ((Over.map f).map a ≫ (Over.mapPullbackAdj f).counit.app X) ≫ g ≫ h := by
  rw [← Functor.map_comp, map_comp_counit]

/-- Composition in the base change is associative. -/
private theorem baseChangeComp_assoc {T : Over S'} (a b c : T ⟶ (Over.pullback f).obj G.arrows)
    (wab : a ≫ (Over.pullback f).map G.source = b ≫ (Over.pullback f).map G.target)
    (wbc : b ≫ (Over.pullback f).map G.source = c ≫ (Over.pullback f).map G.target)
    (w₁ : (pullback.lift a b wab ≫ baseChangeComp f G) ≫ (Over.pullback f).map G.source =
      c ≫ (Over.pullback f).map G.target)
    (w₂ : a ≫ (Over.pullback f).map G.source =
      (pullback.lift b c wbc ≫ baseChangeComp f G) ≫ (Over.pullback f).map G.target) :
    pullback.lift (pullback.lift a b wab ≫ baseChangeComp f G) c w₁ ≫ baseChangeComp f G =
      pullback.lift a (pullback.lift b c wbc ≫ baseChangeComp f G) w₂ ≫ baseChangeComp f G := by
  refine lift_baseChangeComp_eq w₁ (map_lift_comp_counit f G a b wab) rfl fun _ ↦ ?_
  rw [map_lift_comp_counit f G a _ w₂]
  simp only [map_lift_comp_counit f G b c wbc]
  rw [G.assoc]

/-- The groupoid scheme obtained by base change of all structure maps. -/
private noncomputable def baseChangeGroupoid : DCAG.Groupoids.GroupoidScheme S' where
  objects := (Over.pullback f).obj G.objects
  arrows := (Over.pullback f).obj G.arrows
  source := (Over.pullback f).map G.source
  target := (Over.pullback f).map G.target
  comp := baseChangeComp f G
  identity := (Over.pullback f).map G.identity
  inverse := (Over.pullback f).map G.inverse
  source_identity := by rw [← Functor.map_comp, G.source_identity, CategoryTheory.Functor.map_id]
  target_identity := by rw [← Functor.map_comp, G.target_identity, CategoryTheory.Functor.map_id]
  source_inverse := by rw [← Functor.map_comp, G.source_inverse]
  target_inverse := by rw [← Functor.map_comp, G.target_inverse]
  source_comp := by
    rw [baseChangeComp, Category.assoc, ← Functor.map_comp, G.source_comp, Functor.map_comp,
      PreservesPullback.iso_inv_snd_assoc]
  target_comp := by
    rw [baseChangeComp, Category.assoc, ← Functor.map_comp, G.target_comp, Functor.map_comp,
      PreservesPullback.iso_inv_fst_assoc]
  left_identity _ a w := lift_baseChangeComp_eq w (map_comp_comp_counit f a _ _) rfl
    fun _ ↦ G.left_identity _ _ _
  right_identity _ a w := lift_baseChangeComp_eq w rfl (map_comp_comp_counit f a _ _)
    fun _ ↦ G.right_identity _ _ _
  left_inverse _ a w := lift_baseChangeComp_eq w (map_comp_counit f a _) rfl
    fun _ ↦ (G.left_inverse _ _ _).trans (map_comp_comp_counit f a _ _).symm
  right_inverse _ a w := lift_baseChangeComp_eq w rfl (map_comp_counit f a _)
    fun _ ↦ (G.right_inverse _ _ _).trans (map_comp_comp_counit f a _ _).symm
  assoc _ a b c wab wbc w₁ w₂ := baseChangeComp_assoc f G a b c wab wbc w₁ w₂

end BaseChangeConstruction

/-- Every groupoid scheme over `S` has a base change along `f : S' ⟶ S`. -/
@[stacks 0DT8]
theorem exists_baseChange {S S' : Scheme.{u}} (f : S' ⟶ S)
    (G : DCAG.Groupoids.GroupoidScheme S) : Nonempty (BaseChange f G) :=
  ⟨{
    groupoid := baseChangeGroupoid f G
    projection :=
      { mapObjects := (Over.mapPullbackAdj f).counit.app G.objects
        mapArrows := (Over.mapPullbackAdj f).counit.app G.arrows
        map_source := ((Over.mapPullbackAdj f).counit.naturality G.source).symm
        map_target := ((Over.mapPullbackAdj f).counit.naturality G.target).symm
        map_identity := ((Over.mapPullbackAdj f).counit.naturality G.identity).symm
        map_comp := fun _ a b w _ ↦ map_lift_comp_counit f G a b w }
    isPullback_objects := by
      simpa [baseChangeGroupoid] using IsPullback.of_hasPullback G.objects.hom f
    isPullback_arrows := by
      simpa [baseChangeGroupoid] using IsPullback.of_hasPullback G.arrows.hom f }⟩

end AlgebraicGeometry.GroupoidScheme

end
