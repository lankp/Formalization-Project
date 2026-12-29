/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Stabilizer/Equivariant/EquivariantScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.GroupoidSchemes.Pullback
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.GroupoidSchemes.Stabilizer.Compose
public import SchemeTheory.GroupoidSchemes.Stabilizer.OverPullbackLeft
public import SchemeTheory.GroupoidSchemes.FieldExtensionEvaluation
public import SchemeTheory.MoreOnGroupoidSchemes.GroupoidInverse

/-!
# Equivariant schemes for a groupoid scheme

For a groupoid scheme `G`, a scheme over its object scheme together with an isomorphism
between its two pullbacks to the arrow scheme is called an equivariant scheme.  The
isomorphism is required to be the identity on identity arrows and to satisfy the cocycle
condition on composable arrows.  This file sets up the two categories that the equivalence of
Tag 0APE compares, the calculus of the action of an equivariant scheme, and the equivariant
scheme attached to a groupoid scheme cartesian over `G`.

## Main definitions

* `AlgebraicGeometry.EquivariantScheme` packages a scheme over the object scheme and its
  normalized, cocyclic pullback isomorphism.
* `AlgebraicGeometry.EquivariantScheme.Hom` is an equivariant morphism.
* `AlgebraicGeometry.cartesianOverToEquivariant` is the equivariant scheme attached to a
  groupoid scheme cartesian over `G`.

## Main results

* `AlgebraicGeometry.EquivariantScheme.action_comp_hom`,
  `AlgebraicGeometry.EquivariantScheme.comp_action`,
  `AlgebraicGeometry.EquivariantScheme.action_arrow_eq` and
  `AlgebraicGeometry.EquivariantScheme.action_point_eq` are the calculus of the action of an
  equivariant scheme on generalized points: the action of an arrow lies over the source of
  that arrow, it commutes with change of test object, and it is unchanged when the acting
  arrow, respectively the point acted on, is replaced by an equal one.

## Implementation notes

The normalization and cocycle conditions are expressed on arbitrary generalized points.  This
is the internal categorical form of the two base-change equations of Tag 0APE and avoids
choosing comparison isomorphisms between iterated pullbacks.  The auxiliary category structures
on groupoid morphisms and cartesian objects make the two categories occurring in the statement
explicit.

## References

* [Stacks Project, Tag 0APE](https://stacks.math.columbia.edu/tag/0APE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

namespace GroupoidScheme.Hom

/-- Composition of morphisms of groupoid schemes. -/
def comp {S : Scheme.{u}} {G H K : GroupoidScheme S}
    (F : GroupoidScheme.Hom G H) (E : GroupoidScheme.Hom H K) :
    GroupoidScheme.Hom G K where
  mapObjects := F.mapObjects ≫ E.mapObjects
  mapArrows := F.mapArrows ≫ E.mapArrows
  map_source := by
    rw [Category.assoc, E.map_source, ← Category.assoc, F.map_source,
      Category.assoc]
  map_target := by
    rw [Category.assoc, E.map_target, ← Category.assoc, F.map_target,
      Category.assoc]
  map_identity := by
    rw [Category.assoc, E.map_identity, ← Category.assoc, F.map_identity,
      Category.assoc]
  map_comp := by
    intro T f g w w'
    have wh : (f ≫ F.mapArrows) ≫ H.source =
        (g ≫ F.mapArrows) ≫ H.target := by
      simp only [Category.assoc, F.map_source, F.map_target, reassoc_of% w]
    rw [← Category.assoc, F.map_comp T f g w wh]
    simpa only [Category.assoc] using
      E.map_comp T (f ≫ F.mapArrows) (g ≫ F.mapArrows) wh w'

end GroupoidScheme.Hom

/-- A scheme over the object scheme of `G`, equipped with a normalized
cocyclic isomorphism between its pullbacks along target and source. -/
structure EquivariantScheme {S : Scheme.{u}} (G : GroupoidScheme S) where
  /-- The scheme over the object scheme. -/
  obj : Over G.objects
  /-- The isomorphism `V ×_{U,t} R ≅ R ×_{s,U} V`. -/
  descentIso : pullback obj.hom G.target ≅ pullback G.source obj.hom
  /-- The isomorphism is over the arrow scheme. -/
  descentIso_over : descentIso.hom ≫ pullback.fst G.source obj.hom =
    pullback.snd obj.hom G.target
  /-- Pullback along the identity is the identity of `V`. -/
  identity : ∀ (T : Over S) (v : T ⟶ obj.left),
    pullback.lift v (v ≫ obj.hom ≫ G.identity) (by
      simpa only [Category.assoc, Category.comp_id] using
        congrArg (fun k ↦ v ≫ obj.hom ≫ k) G.target_identity.symm) ≫
        descentIso.hom ≫ pullback.snd G.source obj.hom = v
  /-- Pullback along composition is the composite of the two pullbacks. -/
  cocycle : ∀ (T : Over S) (v : T ⟶ obj.left) (f g : T ⟶ G.arrows)
      (wvf : v ≫ obj.hom = f ≫ G.target) (wfg : f ≫ G.source = g ≫ G.target),
    pullback.lift
          (pullback.lift v f wvf ≫ descentIso.hom ≫ pullback.snd G.source obj.hom)
          g (by
            calc
              (pullback.lift v f wvf ≫ descentIso.hom ≫
                    pullback.snd G.source obj.hom) ≫ obj.hom =
                  pullback.lift v f wvf ≫ descentIso.hom ≫
                    pullback.fst G.source obj.hom ≫ G.source := by
                      simpa only [Category.assoc] using congrArg
                        (fun k ↦ pullback.lift v f wvf ≫ descentIso.hom ≫ k)
                        (pullback.condition (f := G.source) (g := obj.hom)).symm
              _ = pullback.lift v f wvf ≫ pullback.snd obj.hom G.target ≫
                    G.source := by
                      simpa only [Category.assoc] using congrArg
                        (fun k ↦ pullback.lift v f wvf ≫ k ≫ G.source)
                        descentIso_over
              _ = f ≫ G.source := by
                rw [← Category.assoc, pullback.lift_snd]
              _ = g ≫ G.target := wfg) ≫
        descentIso.hom ≫ pullback.snd G.source obj.hom =
      pullback.lift v (G.compose f g wfg) (by
        simp only [GroupoidScheme.compose, Category.assoc, G.target_comp]
        rw [← Category.assoc, pullback.lift_fst, wvf]) ≫
        descentIso.hom ≫ pullback.snd G.source obj.hom

namespace EquivariantScheme

/-- The action of an equivariant scheme on a generalized arrow. -/
noncomputable def action {S : Scheme.{u}} {G : GroupoidScheme S} (V : EquivariantScheme G)
    {T : Over S} (v : T ⟶ V.obj.left) (f : T ⟶ G.arrows)
    (w : v ≫ V.obj.hom = f ≫ G.target) : T ⟶ V.obj.left :=
  pullback.lift v f w ≫ V.descentIso.hom ≫ pullback.snd G.source V.obj.hom

/-- An equivariant morphism is a map over the object scheme commuting with the
action of every generalized arrow. -/
@[ext]
structure Hom {S : Scheme.{u}} {G : GroupoidScheme S}
    (V W : EquivariantScheme G) where
  /-- The underlying map over the object scheme. -/
  hom : Over.Hom V.obj W.obj
  /-- Compatibility with the pullback isomorphisms. -/
  comm : ∀ (T : Over S) (v : T ⟶ V.obj.left) (f : T ⟶ G.arrows)
      (w : v ≫ V.obj.hom = f ≫ G.target),
    V.action v f w ≫ hom.left = W.action (v ≫ hom.left) f (by simpa using w)

/-- Two equivariant morphisms are equal when their underlying maps are equal. -/
theorem hom_ext {S : Scheme.{u}} {G : GroupoidScheme S}
    {V W : EquivariantScheme G} (f g : Hom V W) (h : f.hom = g.hom) : f = g := by
  cases f
  cases g
  cases h
  rfl

/-- The identity equivariant morphism. -/
def Hom.id {S : Scheme.{u}} {G : GroupoidScheme S} (V : EquivariantScheme G) : Hom V V where
  hom := Over.homMk (𝟙 V.obj.left)
  comm := by simp

/-- Composition of equivariant morphisms. -/
def Hom.comp {S : Scheme.{u}} {G : GroupoidScheme S} {V W Z : EquivariantScheme G}
    (f : Hom V W) (g : Hom W Z) : Hom V Z where
  hom := Over.homMk (f.hom.left ≫ g.hom.left) (by
    rw [Category.assoc, g.hom.w, f.hom.w])
  comm := by
    intro T v a w
    change V.action v a w ≫ (f.hom.left ≫ g.hom.left) =
      Z.action (v ≫ (f.hom.left ≫ g.hom.left)) a _
    rw [← Category.assoc, f.comm]
    simpa only [Category.assoc] using g.comm T (v ≫ f.hom.left) a (by
      rw [Category.assoc, f.hom.w, w])

/-- The identity and composition of equivariant morphisms, as a `CategoryStruct`. -/
noncomputable instance {S : Scheme.{u}} {G : GroupoidScheme S} :
    CategoryStruct (EquivariantScheme G) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp

/-- Equivariant schemes for `G` form a category. -/
noncomputable instance {S : Scheme.{u}} {G : GroupoidScheme S} :
    Category (EquivariantScheme G) where
  id_comp f := by
    apply hom_ext
    change (Hom.comp (Hom.id _) f).hom = f.hom
    apply Comma.hom_ext
    · exact Category.id_comp _
    · rfl
  comp_id f := by
    apply hom_ext
    change (Hom.comp f (Hom.id _)).hom = f.hom
    apply Comma.hom_ext
    · exact Category.comp_id _
    · rfl
  assoc f g h := by
    apply hom_ext
    change (Hom.comp (Hom.comp f g) h).hom = (Hom.comp f (Hom.comp g h)).hom
    apply Comma.hom_ext
    · exact Category.assoc _ _ _
    · rfl

end EquivariantScheme

/-- The action of an arrow on an object upstairs lies over the source of that arrow. -/
theorem EquivariantScheme.action_comp_hom {S : Scheme.{u}} {G : GroupoidScheme S}
    (V : EquivariantScheme G) {T : Over S} (v : T ⟶ V.obj.left)
    (f : T ⟶ G.arrows) (w : v ≫ V.obj.hom = f ≫ G.target) :
    V.action v f w ≫ V.obj.hom = f ≫ G.source := by
  unfold EquivariantScheme.action
  rw [Category.assoc, Category.assoc, ← pullback.condition, reassoc_of% V.descentIso_over,
    pullback.lift_snd_assoc]

/-- An identity arrow acts trivially. -/
theorem equivariant_action_identity {S : Scheme.{u}} {G : GroupoidScheme S}
    (V : EquivariantScheme G) {T : Over S} (v : T ⟶ V.obj.left) :
    V.action v (v ≫ V.obj.hom ≫ G.identity) (by
      simpa only [Category.assoc, Category.comp_id] using
        congrArg (fun k ↦ v ≫ V.obj.hom ≫ k) G.target_identity.symm) = v :=
  V.identity T v

/-- Acting by two composable arrows in succession is acting by their composite. -/
theorem equivariant_action_cocycle {S : Scheme.{u}} {G : GroupoidScheme S}
    (V : EquivariantScheme G) {T : Over S} (v : T ⟶ V.obj.left)
    (f g : T ⟶ G.arrows) (wvf : v ≫ V.obj.hom = f ≫ G.target)
    (wfg : f ≫ G.source = g ≫ G.target) :
    V.action (V.action v f wvf) g (by
      calc
        V.action v f wvf ≫ V.obj.hom = f ≫ G.source :=
          V.action_comp_hom v f wvf
        _ = g ≫ G.target := wfg) =
      V.action v (G.compose f g wfg) (by
        simp only [GroupoidScheme.compose, Category.assoc, G.target_comp]
        rw [← Category.assoc, pullback.lift_fst, wvf]) :=
  V.cocycle T v f g wvf wfg

/-- The action is unchanged when the acting arrow is replaced by an equal one.  The
composability witness appears in the type of an action, so this congruence rule is what
replaces a rewrite. -/
theorem EquivariantScheme.action_arrow_eq {S : Scheme.{u}} {G : GroupoidScheme S}
    (V : EquivariantScheme G) {T : Over S} (v : T ⟶ V.obj.left)
    (f g : T ⟶ G.arrows) (wf : v ≫ V.obj.hom = f ≫ G.target)
    (wg : v ≫ V.obj.hom = g ≫ G.target) (h : f = g) :
    V.action v f wf = V.action v g wg := by
  subst g
  congr 2

/-- The action is unchanged when the object acted on is replaced by an equal one.  The
composability witness appears in the type of an action, so this congruence rule is what
replaces a rewrite. -/
theorem EquivariantScheme.action_point_eq {S : Scheme.{u}} {G : GroupoidScheme S}
    (V : EquivariantScheme G) {T : Over S} {v w : T ⟶ V.obj.left}
    (f : T ⟶ G.arrows) (hv : v ≫ V.obj.hom = f ≫ G.target)
    (hw : w ≫ V.obj.hom = f ≫ G.target) (h : v = w) :
    V.action v f hv = V.action w f hw := by
  subst w
  congr 2

/-- Acting by an arrow and then by its inverse is trivial. -/
theorem equivariant_action_inverse {S : Scheme.{u}} {G : GroupoidScheme S}
    (V : EquivariantScheme G) {T : Over S} (v : T ⟶ V.obj.left)
    (f : T ⟶ G.arrows) (wf : v ≫ V.obj.hom = f ≫ G.target) :
    V.action (V.action v f wf) (f ≫ G.inverse) (by
      rw [V.action_comp_hom v f wf, Category.assoc, G.target_inverse]) = v := by
  let wfg : f ≫ G.source = (f ≫ G.inverse) ≫ G.target := by
    rw [Category.assoc, G.target_inverse]
  have hcomp : G.compose f (f ≫ G.inverse) wfg = f ≫ G.target ≫ G.identity := by
    simpa [GroupoidScheme.compose] using G.right_inverse T f wfg
  have wid : v ≫ V.obj.hom = f ≫ G.target ≫ G.identity ≫ G.target := by
    simpa [Category.assoc, G.target_identity] using wf
  have wcomp : v ≫ V.obj.hom =
      G.compose f (f ≫ G.inverse) wfg ≫ G.target :=
    wf.trans (groupoidCompose_target G f _ wfg).symm
  have wvId : v ≫ V.obj.hom =
      (v ≫ V.obj.hom ≫ G.identity) ≫ G.target := by
    simp [G.target_identity]
  calc
    V.action (V.action v f wf) (f ≫ G.inverse) _ =
        V.action v (G.compose f (f ≫ G.inverse) wfg) _ :=
          equivariant_action_cocycle V v f (f ≫ G.inverse) wf wfg
    _ = V.action v (f ≫ G.target ≫ G.identity) _ :=
          V.action_arrow_eq v _ _ wcomp wid hcomp
    _ = V.action v (v ≫ V.obj.hom ≫ G.identity) _ :=
          V.action_arrow_eq v _ _ wid wvId (by simp only [← Category.assoc, wf])
    _ = v := equivariant_action_identity V v

end AlgebraicGeometry

end
