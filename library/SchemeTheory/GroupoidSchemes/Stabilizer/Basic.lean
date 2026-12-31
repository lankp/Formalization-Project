/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.GroupoidSchemes.Stabilizer.Compose
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse

/-!
# The stabilizer group scheme of a groupoid scheme

The inverse image of the diagonal under the source-target morphism of a groupoid scheme is a
group scheme over its object scheme.  Its multiplication is induced by composition in the
groupoid.

## Main definitions

* `AlgebraicGeometry.stabilizerOverBase` is the pullback of the source-target morphism along
  the diagonal, viewed over the original base.
* `AlgebraicGeometry.stabilizer` is the same scheme viewed over the object scheme.
* `AlgebraicGeometry.stabilizerGroupStructure` equips the stabilizer with its canonical
  group-scheme structure.
* `AlgebraicGeometry.stabilizerMap` is the canonical morphism between the stabilizers induced
  by a morphism of groupoid schemes.

## References

* [Stacks Project, Tag 0235](https://stacks.math.columbia.edu/tag/0235)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CartesianMonoidalCategory MonoidalCategory MonObj
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- The source-target morphism `(target, source)` of a groupoid scheme. -/
noncomputable abbrev sourceTarget {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.arrows ⟶ G.objects ⊗ G.objects :=
  lift G.target G.source

/-- The diagonal of the object scheme, formed in schemes over the base. -/
noncomputable abbrev diagonal {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.objects ⟶ G.objects ⊗ G.objects :=
  lift (𝟙 G.objects) (𝟙 G.objects)

/-- On the fibre product of `(t, s)` with the diagonal, `t` is the second projection. -/
theorem pullback_lift_diagonal_fst {S : Scheme.{u}} {R U : Over S} (t s : R ⟶ U) :
    pullback.fst (lift t s) (lift (𝟙 U) (𝟙 U)) ≫ t = pullback.snd _ _ := by
  simpa using congrArg (· ≫ fst U U) (pullback.condition (f := lift t s) (g := lift (𝟙 U) (𝟙 U)))

/-- On the fibre product of `(t, s)` with the diagonal, `s` is the second projection. -/
theorem pullback_lift_diagonal_snd {S : Scheme.{u}} {R U : Over S} (t s : R ⟶ U) :
    pullback.fst (lift t s) (lift (𝟙 U) (𝟙 U)) ≫ s = pullback.snd _ _ := by
  simpa using congrArg (· ≫ snd U U) (pullback.condition (f := lift t s) (g := lift (𝟙 U) (𝟙 U)))

/-- A point `a` with `t a = x` and `s a = x` lies over the point `x` of the diagonal. -/
theorem comp_lift_eq_comp_diagonal {S : Scheme.{u}} {T R U : Over S} {t s : R ⟶ U} {a : T ⟶ R}
    {x : T ⟶ U} (ht : a ≫ t = x) (hs : a ≫ s = x) :
    a ≫ lift t s = x ≫ lift (𝟙 U) (𝟙 U) := by
  rw [comp_lift, comp_lift, ht, hs, Category.comp_id]

/-- The stabilizer scheme over the original base: the pullback of `(target, source)` along the
diagonal. -/
@[sga "3 V 10.2.1" "more general"]
noncomputable abbrev stabilizerOverBase {S : Scheme.{u}} (G : GroupoidScheme S) : Over S :=
  pullback (sourceTarget G) (diagonal G)

/-- The stabilizer scheme, regarded as a scheme over the object scheme. -/
noncomputable abbrev stabilizer {S : Scheme.{u}} (G : GroupoidScheme S) :
    Over G.objects.left :=
  Over.mk (pullback.snd (sourceTarget G) (diagonal G)).left

/-- The canonical projection from the stabilizer to the arrow scheme. -/
noncomputable abbrev stabilizerArrow {S : Scheme.{u}} (G : GroupoidScheme S) :
    (stabilizer G).left ⟶ G.arrows.left :=
  (pullback.fst (sourceTarget G) (diagonal G)).left

/-- The canonical morphism between the stabilizers induced by a morphism of groupoid schemes. -/
noncomputable def stabilizerMap {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) : stabilizerOverBase G' ⟶ stabilizerOverBase G :=
  pullback.lift
    (pullback.fst (sourceTarget G') (diagonal G') ≫ F.mapArrows)
    (pullback.snd (sourceTarget G') (diagonal G') ≫ F.mapObjects)
    (comp_lift_eq_comp_diagonal
      (by rw [Category.assoc, F.map_target, ← Category.assoc, pullback_lift_diagonal_fst])
      (by rw [Category.assoc, F.map_source, ← Category.assoc, pullback_lift_diagonal_snd]))

/-- The map of stabilizers followed by the projection to arrows is the map induced from the
arrow component of the groupoid morphism. -/
@[reassoc]
theorem stabilizerMap_fst {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) :
    stabilizerMap F ≫ pullback.fst (sourceTarget G) (diagonal G) =
      pullback.fst (sourceTarget G') (diagonal G') ≫ F.mapArrows :=
  pullback.lift_fst _ _ _

/-- The map of stabilizers followed by the projection to objects is the map induced from the
object component of the groupoid morphism. -/
@[reassoc]
theorem stabilizerMap_snd {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) :
    stabilizerMap F ≫ pullback.snd (sourceTarget G) (diagonal G) =
      pullback.snd (sourceTarget G') (diagonal G') ≫ F.mapObjects :=
  pullback.lift_snd _ _ _

/-- On underlying schemes, the map of stabilizers carries the arrow underlying a point of the
stabilizer of `G'` to the image of that arrow under the map on arrow schemes. -/
@[reassoc]
theorem stabilizerMap_left_comp_stabilizerArrow {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) :
    (stabilizerMap F).left ≫ stabilizerArrow G = stabilizerArrow G' ≫ F.mapArrows.left := by
  simpa only [Over.comp_left] using congrArg Over.Hom.left (stabilizerMap_fst F)

/-- On underlying schemes, the map of stabilizers lies over the map on object schemes. -/
@[reassoc]
theorem stabilizerMap_left_comp_hom {S : Scheme.{u}} {G G' : GroupoidScheme S}
    (F : GroupoidScheme.Hom G' G) :
    (stabilizerMap F).left ≫ (stabilizer G).hom =
      (stabilizer G').hom ≫ F.mapObjects.left := by
  exact congrArg Over.Hom.left (stabilizerMap_snd F)

/-- A generalized point of the stabilizer over `G.objects`, as a generalized point over the base. -/
private noncomputable def stabilizerPoint {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    (Over.map G.objects.hom).obj T ⟶ stabilizerOverBase G :=
  Over.homMk f.left (by
    rw [← Over.w (pullback.snd (sourceTarget G) (diagonal G)), ← Category.assoc]
    exact congrArg (· ≫ G.objects.hom) (Over.w f))

/-- The object of a generalized point of the stabilizer. -/
private lemma stabilizerPoint_snd {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    stabilizerPoint G f ≫ pullback.snd (sourceTarget G) (diagonal G) = Over.homMk T.hom :=
  Over.OverMorphism.ext (Over.w f)

/-- A generalized point of the stabilizer, regarded as a generalized arrow of the groupoid. -/
noncomputable def stabilizerArrowHom {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    (Over.map G.objects.hom).obj T ⟶ G.arrows :=
  Over.homMk (f.left ≫ stabilizerArrow G) (by
    rw [Category.assoc, Over.w (pullback.fst (sourceTarget G) (diagonal G)),
      ← Over.w (pullback.snd (sourceTarget G) (diagonal G)), ← Category.assoc]
    exact congrArg (· ≫ G.objects.hom) (Over.w f))

/-- The morphism of schemes underlying a generalized stabilizer arrow. -/
@[simp]
lemma stabilizerArrowHom_left {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    (stabilizerArrowHom G f).left = f.left ≫ stabilizerArrow G := rfl

/-- A generalized stabilizer arrow is the projection to the arrows of the generalized point. -/
private lemma stabilizerArrowHom_eq {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    stabilizerArrowHom G f =
      stabilizerPoint G f ≫ pullback.fst (sourceTarget G) (diagonal G) := by
  ext1
  rfl

/-- A generalized stabilizer arrow has source equal to its object over `G.objects`. -/
lemma stabilizerArrowHom_source {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    stabilizerArrowHom G f ≫ G.source = Over.homMk T.hom := by
  rw [stabilizerArrowHom_eq, Category.assoc, pullback_lift_diagonal_snd, stabilizerPoint_snd]

/-- A generalized stabilizer arrow has target equal to its object over `G.objects`. -/
lemma stabilizerArrowHom_target {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    stabilizerArrowHom G f ≫ G.target = Over.homMk T.hom := by
  rw [stabilizerArrowHom_eq, Category.assoc, pullback_lift_diagonal_fst, stabilizerPoint_snd]

/-- The generalized stabilizer arrow of a restricted generalized point is the restricted arrow. -/
lemma stabilizerArrowHom_comp {S : Scheme.{u}} (G : GroupoidScheme S)
    {T T' : Over G.objects.left} (k : T' ⟶ T) (f : T ⟶ stabilizer G) :
    stabilizerArrowHom G (k ≫ f) = (Over.map G.objects.hom).map k ≫ stabilizerArrowHom G f := by
  ext1
  rw [stabilizerArrowHom_left, Over.comp_left, Over.comp_left, stabilizerArrowHom_left,
    Over.map_map_left, Category.assoc]

/-- Two generalized stabilizer arrows over the same object are composable in the groupoid. -/
lemma stabilizerArrowHom_composable {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f g : T ⟶ stabilizer G) :
    stabilizerArrowHom G f ≫ G.source = stabilizerArrowHom G g ≫ G.target :=
  (stabilizerArrowHom_source G f).trans (stabilizerArrowHom_target G g).symm

/-- A generalized point of the stabilizer is determined by the generalized arrow it induces. -/
lemma stabilizerArrowHom_injective {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} {f g : T ⟶ stabilizer G}
    (h : stabilizerArrowHom G f = stabilizerArrowHom G g) : f = g := by
  have e : stabilizerPoint G f = stabilizerPoint G g :=
    pullback.hom_ext (by rwa [← stabilizerArrowHom_eq, ← stabilizerArrowHom_eq])
      ((stabilizerPoint_snd G f).trans (stabilizerPoint_snd G g).symm)
  exact Over.OverMorphism.ext (congrArg Over.Hom.left e :)

/-- The generalized point of the stabilizer given by an arrow whose source and target are the
structure map of the test object. -/
noncomputable def stabilizerLift {S : Scheme.{u}} (G : GroupoidScheme S) {T : Over G.objects.left}
    (a : (Over.map G.objects.hom).obj T ⟶ G.arrows) (hs : a ≫ G.source = Over.homMk T.hom)
    (ht : a ≫ G.target = Over.homMk T.hom) : T ⟶ stabilizer G :=
  Over.homMk (pullback.lift (f := sourceTarget G) (g := diagonal G) a (Over.homMk T.hom)
    (comp_lift_eq_comp_diagonal ht hs)).left (congrArg Over.Hom.left (pullback.lift_snd _ _ _))

/-- The generalized arrow of `stabilizerLift G a` is `a`. -/
lemma stabilizerArrowHom_stabilizerLift {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (a : (Over.map G.objects.hom).obj T ⟶ G.arrows)
    (hs : a ≫ G.source = Over.homMk T.hom) (ht : a ≫ G.target = Over.homMk T.hom) :
    stabilizerArrowHom G (stabilizerLift G a hs ht) = a := by
  ext1
  rw [stabilizerArrowHom_left]
  exact congrArg Over.Hom.left (pullback.lift_fst _ _ _)

/-- A group-object structure on the stabilizer whose multiplication is induced by composition
in the groupoid. -/
def IsStabilizerGroupStructure {S : Scheme.{u}} (G : GroupoidScheme S)
    (h : GrpObj (stabilizer G)) : Prop :=
  letI := h
  ∀ (T : Over G.objects.left) (f g : T ⟶ stabilizer G),
    stabilizerArrowHom G (lift f g ≫ μ[stabilizer G]) =
      G.compose (stabilizerArrowHom G f) (stabilizerArrowHom G g)
        (stabilizerArrowHom_composable G f g)

/-- Multiplication of the stabilizer: on generalized points it is composition in the
groupoid. -/
noncomputable def stabilizerMul {S : Scheme.{u}} (G : GroupoidScheme S) :
    (stabilizer G ⊗ stabilizer G) ⟶ stabilizer G :=
  stabilizerLift G (G.compose (stabilizerArrowHom G (fst (stabilizer G) (stabilizer G)))
      (stabilizerArrowHom G (snd (stabilizer G) (stabilizer G)))
      (stabilizerArrowHom_composable G _ _))
    ((groupoidCompose_source ..).trans (stabilizerArrowHom_source G _))
    ((groupoidCompose_target ..).trans (stabilizerArrowHom_target G _))

/-- The unit of the stabilizer: the identity arrow at an object. -/
noncomputable def stabilizerOne {S : Scheme.{u}} (G : GroupoidScheme S) :
    𝟙_ (Over G.objects.left) ⟶ stabilizer G :=
  stabilizerLift G (Over.homMk (𝟙 G.objects.left ≫ G.identity.left) (by simp))
    (Over.OverMorphism.ext (by simp [identity_left_comp_source_left]))
    (Over.OverMorphism.ext (by simp [identity_left_comp_target_left]))

/-- Inversion of the stabilizer: on generalized points it is inversion in the groupoid. -/
noncomputable def stabilizerInv {S : Scheme.{u}} (G : GroupoidScheme S) :
    stabilizer G ⟶ stabilizer G :=
  stabilizerLift G (stabilizerArrowHom G (𝟙 (stabilizer G)) ≫ G.inverse)
    (by rw [Category.assoc, G.source_inverse, stabilizerArrowHom_target])
    (by rw [Category.assoc, G.target_inverse, stabilizerArrowHom_source])

/-- The generalized arrow attached to a product of two generalized points of the stabilizer is
their groupoid composite. -/
private lemma stabilizerArrowHom_mul {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f g : T ⟶ stabilizer G) :
    stabilizerArrowHom G (lift f g ≫ stabilizerMul G) =
      G.compose (stabilizerArrowHom G f) (stabilizerArrowHom G g)
        (stabilizerArrowHom_composable G f g) := by
  rw [stabilizerArrowHom_comp, stabilizerMul, stabilizerArrowHom_stabilizerLift,
    groupoidCompose_pre]
  exact groupoidCompose_arrow_eq _ _ _ _ _ _ (by rw [← stabilizerArrowHom_comp, lift_fst])
    (by rw [← stabilizerArrowHom_comp, lift_snd])

/-- The generalized arrow attached to the unit of the stabilizer is the identity arrow. -/
lemma stabilizerArrowHom_stabilizerOne {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (k : T ⟶ 𝟙_ (Over G.objects.left)) :
    stabilizerArrowHom G (k ≫ stabilizerOne G) =
      Over.homMk T.hom ≫ G.identity := by
  rw [stabilizerArrowHom_comp, stabilizerOne, stabilizerArrowHom_stabilizerLift]
  ext1
  have hk : k.left ≫ 𝟙 G.objects.left = T.hom := Over.w k
  simp only [Over.comp_left, Over.map_map_left, Over.homMk_left, ← Category.assoc, hk]

/-- The generalized arrow attached to the inverse of a generalized point of the stabilizer is
the groupoid inverse. -/
private lemma stabilizerArrowHom_inv {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    stabilizerArrowHom G (f ≫ stabilizerInv G) =
      stabilizerArrowHom G f ≫ G.inverse := by
  rw [stabilizerArrowHom_comp, stabilizerInv, stabilizerArrowHom_stabilizerLift,
    ← Category.assoc, ← stabilizerArrowHom_comp, Category.comp_id]

/-- Multiplication of the stabilizer is associative on generalized points. -/
private lemma lift_stabilizerMul_assoc {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f g h : T ⟶ stabilizer G) :
    lift (lift f g ≫ stabilizerMul G) h ≫ stabilizerMul G =
      lift f (lift g h ≫ stabilizerMul G) ≫ stabilizerMul G := by
  apply stabilizerArrowHom_injective G
  simp only [stabilizerArrowHom_mul]
  exact G.assoc _ _ _ _ _ _ _ _

/-- The unit is a left identity on generalized points of the stabilizer. -/
private lemma lift_stabilizerOne_left {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (k : T ⟶ 𝟙_ (Over G.objects.left)) (f : T ⟶ stabilizer G) :
    lift (k ≫ stabilizerOne G) f ≫ stabilizerMul G = f := by
  apply stabilizerArrowHom_injective G
  rw [stabilizerArrowHom_mul]
  refine (groupoidCompose_arrow_eq _ _ _ _ _
    (by simp only [Category.assoc, G.source_identity, Category.comp_id]) ?_ rfl).trans
      (G.left_identity _ (stabilizerArrowHom G f) _)
  rw [stabilizerArrowHom_stabilizerOne, ← stabilizerArrowHom_target G f, Category.assoc]

/-- The unit is a right identity on generalized points of the stabilizer. -/
private lemma lift_stabilizerOne_right {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (k : T ⟶ 𝟙_ (Over G.objects.left)) (f : T ⟶ stabilizer G) :
    lift f (k ≫ stabilizerOne G) ≫ stabilizerMul G = f := by
  apply stabilizerArrowHom_injective G
  rw [stabilizerArrowHom_mul]
  refine (groupoidCompose_arrow_eq _ _ _ _ _
    (by simp only [Category.assoc, G.target_identity, Category.comp_id]) rfl ?_).trans
      (G.right_identity _ (stabilizerArrowHom G f) _)
  rw [stabilizerArrowHom_stabilizerOne, ← stabilizerArrowHom_source G f, Category.assoc]

/-- The inverse is a left inverse on generalized points of the stabilizer. -/
private lemma lift_stabilizerInv_left {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    lift (f ≫ stabilizerInv G) f ≫ stabilizerMul G = toUnit T ≫ stabilizerOne G := by
  apply stabilizerArrowHom_injective G
  rw [stabilizerArrowHom_mul, stabilizerArrowHom_stabilizerOne, ← stabilizerArrowHom_source G f,
    Category.assoc]
  exact (groupoidCompose_arrow_eq _ _ _ _ _ (by rw [Category.assoc, G.source_inverse])
    (stabilizerArrowHom_inv G f) rfl).trans (G.left_inverse _ (stabilizerArrowHom G f) _)

/-- The inverse is a right inverse on generalized points of the stabilizer. -/
private lemma lift_stabilizerInv_right {S : Scheme.{u}} (G : GroupoidScheme S)
    {T : Over G.objects.left} (f : T ⟶ stabilizer G) :
    lift f (f ≫ stabilizerInv G) ≫ stabilizerMul G = toUnit T ≫ stabilizerOne G := by
  apply stabilizerArrowHom_injective G
  rw [stabilizerArrowHom_mul, stabilizerArrowHom_stabilizerOne, ← stabilizerArrowHom_target G f,
    Category.assoc]
  exact (groupoidCompose_arrow_eq _ _ _ _ _ (by rw [Category.assoc, G.target_inverse])
    rfl (stabilizerArrowHom_inv G f)).trans (G.right_inverse _ (stabilizerArrowHom G f) _)

/-- The group-object structure on the stabilizer given by composition in the groupoid. -/
@[implicit_reducible]
private noncomputable def stabilizerGrpObj {S : Scheme.{u}} (G : GroupoidScheme S) :
    GrpObj (stabilizer G) where
  one := stabilizerOne G
  mul := stabilizerMul G
  inv := stabilizerInv G
  one_mul := by
    rw [← lift_comp_fst_snd (stabilizerOne G ▷ stabilizer G), whiskerRight_fst, whiskerRight_snd,
      lift_stabilizerOne_left, leftUnitor_hom]
  mul_one := by
    rw [← lift_comp_fst_snd (stabilizer G ◁ stabilizerOne G), whiskerLeft_fst, whiskerLeft_snd,
      lift_stabilizerOne_right, rightUnitor_hom]
  mul_assoc := by
    have h₁ : stabilizerMul G ▷ stabilizer G =
        lift (lift (fst _ _ ≫ fst _ _) (fst _ _ ≫ snd _ _) ≫ stabilizerMul G) (snd _ _) :=
      hom_ext _ _ (by rw [whiskerRight_fst, lift_fst, ← comp_lift, lift_fst_snd, Category.comp_id])
        (by rw [whiskerRight_snd, lift_snd])
    have h₂ : (α_ _ _ _).hom ≫ stabilizer G ◁ stabilizerMul G =
        lift (fst _ _ ≫ fst _ _) (lift (fst _ _ ≫ snd _ _) (snd _ _) ≫ stabilizerMul G) := by
      refine hom_ext _ _ (by simp) ?_
      rw [Category.assoc, whiskerLeft_snd, lift_snd, ← Category.assoc]
      exact congrArg (· ≫ stabilizerMul G) (hom_ext _ _ (by simp) (by simp))
    rw [h₁, lift_stabilizerMul_assoc, ← h₂, Category.assoc]
  left_inv := by simpa only [Category.id_comp] using lift_stabilizerInv_left G (𝟙 (stabilizer G))
  right_inv := by simpa only [Category.id_comp] using lift_stabilizerInv_right G (𝟙 (stabilizer G))

/-- **Stacks Project, Tag 0235.** The stabilizer of a groupoid scheme is canonically a group
scheme over its object scheme, with multiplication induced by groupoid composition. -/
@[no_expose, stacks 0235,
  stacks 0236 "the stabilizer group scheme of a groupoid scheme",
  sga "3 V 10.2.1" "X-group scheme"]
noncomputable def stabilizerGroupStructure {S : Scheme.{u}} (G : GroupoidScheme S) :
    { h : GrpObj (stabilizer G) // IsStabilizerGroupStructure G h } :=
  ⟨stabilizerGrpObj G, fun _ f g ↦ stabilizerArrowHom_mul G f g⟩

/-- The canonical group-object structure on the stabilizer. -/
noncomputable instance instGrpObjStabilizer {S : Scheme.{u}} (G : GroupoidScheme S) :
    GrpObj (stabilizer G) :=
  (stabilizerGroupStructure G).1

end AlgebraicGeometry

end
