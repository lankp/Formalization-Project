/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/PairGroupoidDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.Scheme.SingleMorphismAction
public import SchemeTheory.GroupoidSchemes.PairGroupoid
public import SchemeTheory.GroupoidSchemes.Stabilizer.Equivariant.EquivariantScheme

/-!
# Groupoid schemes cartesian over a pair groupoid, and descent data

Let `f : X ⟶ S` be a morphism of schemes. Groupoid schemes cartesian over the pair groupoid of
`f` (equivalently, by Tag 0APE, equivariant schemes for it) are equivalent to descent data
`AlgebraicGeometry.DescentDatum` relative to `f`; this is Tag 0APF with the base scheme of the
groupoid equal to the target of `f`. The first notion records the gluing data as an isomorphism
of two fibre products over the arrow scheme `X ×_S X` and states its cocycle law on generalized
points, the second as an isomorphism of two binary products formed in `Over S` and states its
cocycle law as a diagram on the triple product.

## Main definitions

* `AlgebraicGeometry.pairTargetPullbackIso` and `AlgebraicGeometry.pairSourcePullbackIso`
  identify the two fibre products of a scheme over `X` with the arrow scheme of the pair
  groupoid with the two binary products `V ×_S X` and `X ×_S V` formed in `Over S`.
* `AlgebraicGeometry.descentDatumToEquivariant` is the equivariant scheme of a descent datum.

## References

* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
* [Stacks Project, Tag 0APD](https://stacks.math.columbia.edu/tag/0APD)
* [Stacks Project, Tag 0APE](https://stacks.math.columbia.edu/tag/0APE)
* [Stacks Project, Tag 0APF](https://stacks.math.columbia.edu/tag/0APF)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- `A ×_{X,t} (X ×_S X) ≅ A ×_S X`. -/
def pairTargetPullbackIso {A : Over S} (g : A ⟶ Over.mk f) :
    pullback g (pairTarget f) ≅ A ⨯ Over.mk f where
  hom := prod.lift (pullback.fst g (pairTarget f))
    (pullback.snd g (pairTarget f) ≫ pairSource f)
  inv := pullback.lift prod.fst (pairArrowMk f (prod.fst ≫ g) prod.snd)
    (by rw [pairArrowMk_target])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, prod.lift_fst, Category.id_comp]
    · rw [Category.assoc, pullback.lift_snd, Category.id_comp, comp_pairArrowMk,
        prod.lift_snd, ← Category.assoc, prod.lift_fst, pullback.condition]
      exact pairArrowMk_eq f _
  inv_hom_id := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, pullback.lift_fst, Category.id_comp]
    · rw [Category.assoc, prod.lift_snd, ← Category.assoc, pullback.lift_snd,
        pairArrowMk_source, Category.id_comp]

/-- `(X ×_S X) ×_{s,X} A ≅ X ×_S A`. -/
def pairSourcePullbackIso {A : Over S} (g : A ⟶ Over.mk f) :
    pullback (pairSource f) g ≅ Over.mk f ⨯ A where
  hom := prod.lift (pullback.fst (pairSource f) g ≫ pairTarget f)
    (pullback.snd (pairSource f) g)
  inv := pullback.lift (pairArrowMk f prod.fst (prod.snd ≫ g)) prod.snd
    (by rw [pairArrowMk_source])
  hom_inv_id := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, Category.id_comp, comp_pairArrowMk,
        prod.lift_fst, ← Category.assoc, prod.lift_snd, ← pullback.condition]
      exact pairArrowMk_eq f _
    · rw [Category.assoc, pullback.lift_snd, prod.lift_snd, Category.id_comp]
  inv_hom_id := by
    apply prod.hom_ext
    · rw [Category.assoc, prod.lift_fst, ← Category.assoc, pullback.lift_fst,
        pairArrowMk_target, Category.id_comp]
    · rw [Category.assoc, prod.lift_snd, pullback.lift_snd, Category.id_comp]

/-- `pairTargetPullbackIso g` pairs the point of `A` with the source of the arrow. -/
lemma pairTargetPullbackIso_hom_eq {A : Over S} (g : A ⟶ Over.mk f) :
    (pairTargetPullbackIso g).hom = prod.lift (pullback.fst g (pairTarget f))
      (pullback.snd g (pairTarget f) ≫ pairSource f) := rfl

/-- The inverse of `pairSourcePullbackIso g` sends a pair `(x, v)` to the arrow from the image of
`v` to `x` and to `v`. -/
lemma pairSourcePullbackIso_inv_eq {A : Over S} (g : A ⟶ Over.mk f) :
    (pairSourcePullbackIso g).inv = pullback.lift
      (pairArrowMk f prod.fst (prod.snd ≫ g)) prod.snd
      (pairArrowMk_source f prod.fst (prod.snd ≫ g)) := rfl

/-- The comparison sends a pair to its point of `A`. -/
@[simp]
lemma pairTargetPullbackIso_hom_comp_fst {A : Over S} (g : A ⟶ Over.mk f) :
    (pairTargetPullbackIso g).hom ≫ prod.fst = pullback.fst g (pairTarget f) := by
  rw [pairTargetPullbackIso_hom_eq, prod.lift_fst]

/-- The comparison sends a pair to the source of its arrow. -/
@[simp]
lemma pairTargetPullbackIso_hom_comp_snd {A : Over S} (g : A ⟶ Over.mk f) :
    (pairTargetPullbackIso g).hom ≫ prod.snd =
      pullback.snd g (pairTarget f) ≫ pairSource f := by
  rw [pairTargetPullbackIso_hom_eq, prod.lift_snd]

/-- The comparison applied to a generalized point of the fibre product. -/
@[simp]
lemma pullbackLift_comp_pairTargetPullbackIso_hom {A T : Over S} (g : A ⟶ Over.mk f)
    (v : T ⟶ A) (a : T ⟶ pairArrows f) (w : v ≫ g = a ≫ pairTarget f) :
    pullback.lift v a w ≫ (pairTargetPullbackIso g).hom = prod.lift v (a ≫ pairSource f) := by
  rw [pairTargetPullbackIso_hom_eq, prod.comp_lift, pullback.lift_fst, ← Category.assoc,
    pullback.lift_snd]

/-- The inverse comparison recovers the point of `A`. -/
@[simp]
lemma pairSourcePullbackIso_inv_comp_snd {A : Over S} (g : A ⟶ Over.mk f) :
    (pairSourcePullbackIso g).inv ≫ pullback.snd (pairSource f) g = prod.snd := by
  rw [pairSourcePullbackIso_inv_eq, pullback.lift_snd]

/-- The inverse comparison builds the arrow out of the point of `X` and the point of `A`. -/
@[simp]
lemma pairSourcePullbackIso_inv_comp_fst {A : Over S} (g : A ⟶ Over.mk f) :
    (pairSourcePullbackIso g).inv ≫ pullback.fst (pairSource f) g =
      pairArrowMk f prod.fst (prod.snd ≫ g) := by
  rw [pairSourcePullbackIso_inv_eq, pullback.lift_fst]

end AlgebraicGeometry

namespace AlgebraicGeometry
variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- The gluing isomorphism of a descent datum, as an isomorphism of schemes over `S`. -/
abbrev DescentDatum.transitionIso (D : DescentDatum f) :
    (Over.map f).obj D.over ⨯ Over.mk f ≅ Over.mk f ⨯ (Over.map f).obj D.over :=
  D.gluingIso () ()

/-- The forward map of `DescentDatum.transitionIso` is the underlying morphism of the forward
transition map. -/
@[simp] lemma DescentDatum.transitionIso_hom (D : DescentDatum f) :
    D.transitionIso.hom = D.transition.hom.left := rfl

/-- The inverse of `DescentDatum.transitionIso` is the underlying morphism of the inverse
transition map. -/
@[simp] lemma DescentDatum.transitionIso_inv (D : DescentDatum f) :
    D.transitionIso.inv = D.transition.inv.left := rfl

/-- The descent isomorphism of the equivariant scheme attached to a descent datum. -/
def descentDatumDescentIso (D : DescentDatum f) :
    pullback (structureMap f D.over) (pairTarget f) ≅
      pullback (pairSource f) (structureMap f D.over) :=
  pairTargetPullbackIso (structureMap f D.over) ≪≫ D.transitionIso ≪≫
    (pairSourcePullbackIso (structureMap f D.over)).symm

/-- The descent isomorphism of a descent datum, evaluated at a generalized point: it computes
the action of the source of the arrow. -/
lemma descentDatumDescentIso_lift (D : DescentDatum f) {T : Over S}
    (v : T ⟶ (Over.map f).obj D.over) (a : T ⟶ pairArrows f)
    (w : v ≫ structureMap f D.over = a ≫ pairTarget f) :
    pullback.lift v a w ≫ (descentDatumDescentIso D).hom ≫
      pullback.snd (pairSource f) (structureMap f D.over) = D.act v (a ≫ pairSource f) := by
  simp only [descentDatumDescentIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    DescentDatum.transitionIso_hom]
  rw [← Category.assoc (pullback.lift v a w), pullbackLift_comp_pairTargetPullbackIso_hom,
    pairSourcePullbackIso_inv_comp_snd]
  rfl

/-- The descent isomorphism of a descent datum lies over the arrow scheme. -/
lemma descentDatumDescentIso_over (D : DescentDatum f) :
    (descentDatumDescentIso D).hom ≫ pullback.fst (pairSource f) (structureMap f D.over) =
      pullback.snd (structureMap f D.over) (pairTarget f) := by
  simp only [descentDatumDescentIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    DescentDatum.transitionIso_hom, pairSourcePullbackIso_inv_comp_fst]
  rw [comp_pairArrowMk, comp_pairArrowMk,
    D.transition_hom_left_comp_fst, D.transition_hom_left_comp_snd_structureMap,
    ← Category.assoc, pairTargetPullbackIso_hom_comp_fst,
    pairTargetPullbackIso_hom_comp_snd, pullback.condition]
  exact pairArrowMk_eq f _

end AlgebraicGeometry

namespace AlgebraicGeometry
variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- The equivariant scheme for the pair groupoid of `f` attached to a descent datum. -/
def descentDatumToEquivariant (D : DescentDatum f) : EquivariantScheme (pairGroupoid f) where
  obj := Over.mk (structureMap f D.over)
  descentIso := descentDatumDescentIso D
  descentIso_over := descentDatumDescentIso_over D
  identity := by
    intro T v
    refine (descentDatumDescentIso_lift D v _ _).trans ?_
    have hx : (v ≫ structureMap f D.over ≫ pairIdentity f) ≫ pairSource f =
        v ≫ structureMap f D.over := by
      rw [Category.assoc, Category.assoc, pairIdentity_source, Category.comp_id]
    exact (congrArg (D.act v) hx).trans (D.act_self v)
  cocycle := by
    intro T v a b wva wab
    refine (descentDatumDescentIso_lift D _ b _).trans ?_
    refine Eq.trans ?_ (descentDatumDescentIso_lift D v _ _).symm
    refine Eq.trans (congrArg (fun z ↦ D.act z (b ≫ pairSource f))
      (descentDatumDescentIso_lift D v a wva)) ?_
    refine Eq.trans (D.act_act v (a ≫ pairSource f) (b ≫ pairSource f)) ?_
    exact (congrArg (D.act v) (groupoidCompose_source (pairGroupoid f) a b wab)).symm

end AlgebraicGeometry

namespace AlgebraicGeometry
variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- The object scheme of the equivariant scheme attached to a descent datum is the base change of
the underlying scheme. -/
@[simp]
lemma descentDatumToEquivariant_obj (D : DescentDatum f) :
    (descentDatumToEquivariant D).obj = Over.mk (structureMap f D.over) := rfl

end AlgebraicGeometry

end

end
