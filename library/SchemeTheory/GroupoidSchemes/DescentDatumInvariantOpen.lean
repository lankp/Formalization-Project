/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/DescentDatumInvariantOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Descent.Scheme.TransitionSwap
public import SchemeTheory.GroupoidSchemes.PairGroupoidDescent
public import SchemeTheory.GroupoidSchemes.Stabilizer.ConstructingInvariantOpens
public import SchemeTheory.GroupoidSchemes.Stabilizer.Equivariant.ActionGroupoid

/-!
# Invariant opens of the groupoid of a descent datum are invariant opens of the datum

Let `f : X ⟶ S` be a morphism of schemes and let `D` be a descent datum relative to `f`, with
underlying scheme `V` over `X` and gluing isomorphism `φ : V ×_S X ≅ X ×_S V`. An open of `V` is
invariant under the groupoid scheme `G' = (V, V ×_{X,t} (X ×_S X), s', t', c')` attached to `D`
exactly when it is invariant under `φ`.

## Main definitions

* `AlgebraicGeometry.descentDatumGroupoidArrowsIso` identifies the scheme of arrows of the
  groupoid of a descent datum with the literal fibre product `V ×_S X`.

## Main results

* `AlgebraicGeometry.descentDatumGroupoid_target_left_apply` and
  `AlgebraicGeometry.descentDatumGroupoid_source_left_apply` compute the target and the source
  of an arrow of `G'` on points: along
  `AlgebraicGeometry.descentDatumGroupoidArrowsIso` the target is the first projection of
  `V ×_S X` and the source is the second projection of `X ×_S V` after applying `φ`.
* `AlgebraicGeometry.isTransitionInvariant_of_isInvariantOpen`: an open of `V` invariant
  under the groupoid of `D` is invariant under the gluing isomorphism of `D`.

## References

* [Stacks Project, Tag 0APK](https://stacks.math.columbia.edu/tag/0APK)
* [Stacks Project, Tag 0AP4](https://stacks.math.columbia.edu/tag/0AP4)
* [Stacks Project, Tag 0APB](https://stacks.math.columbia.edu/tag/0APB)
* [Stacks Project, Tag 03BC](https://stacks.math.columbia.edu/tag/03BC)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids

universe u

namespace AlgebraicGeometry

variable {S X : Scheme.{u}} {f : X ⟶ S} (D : DescentDatum f)

/-! ### The arrow scheme of the groupoid of a descent datum -/

/-- The arrow scheme of the groupoid of a descent datum is `V ×_S X`.  The scheme
underlying the fibre product `V ×_{X,t} (X ×_S X)` of `CategoryTheory.Over S` is the literal
fibre product `V ×_S X`: the comparison is
`AlgebraicGeometry.pairTargetPullbackIso` followed by
`CategoryTheory.Over.prodLeftIsoPullback`. -/
def descentDatumGroupoidArrowsIso :
    (pullback (structureMap f D.over) (pairTarget f)).left ≅ pullback (D.over.hom ≫ f) f :=
  (Over.forget S).mapIso (pairTargetPullbackIso (structureMap f D.over)) ≪≫
    Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)

/-- `AlgebraicGeometry.descentDatumGroupoidArrowsIso` is the composite of the two
comparisons. -/
lemma descentDatumGroupoidArrowsIso_hom :
    (descentDatumGroupoidArrowsIso D).hom =
      (pairTargetPullbackIso (structureMap f D.over)).hom.left ≫
        (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).hom := rfl

/-! ### The source and target maps of the groupoid, on the fibre product -/

/-- The target map of the groupoid of a descent datum is the first projection of `V ×_S X`,
read through `AlgebraicGeometry.descentDatumGroupoidArrowsIso`. -/
lemma descentDatumGroupoidArrowsIso_hom_comp_fst :
    (descentDatumGroupoidArrowsIso D).hom ≫ pullback.fst (D.over.hom ≫ f) f =
      (pullback.fst (structureMap f D.over) (pairTarget f)).left := by
  rw [descentDatumGroupoidArrowsIso_hom, Category.assoc, D.prodLeftIso_hom_pullbackFst,
    ← Over.comp_left, pairTargetPullbackIso_hom_comp_fst]

/-- The target map of the groupoid of a descent datum, transported to `V ×_S X`: it is the
first projection. -/
lemma descentDatumGroupoid_target_left :
    (equivariantActionGroupoid (descentDatumToEquivariant D)).target.left =
      (descentDatumGroupoidArrowsIso D).hom ≫ pullback.fst (D.over.hom ≫ f) f :=
  (descentDatumGroupoidArrowsIso_hom_comp_fst D).symm

/-- The source map of the groupoid of a descent datum is the gluing isomorphism.  Read
through `AlgebraicGeometry.descentDatumGroupoidArrowsIso`, it is `φ` followed by the projection
of `X ×_S V` to `V`. -/
lemma descentDatumGroupoid_source_left :
    (equivariantActionGroupoid (descentDatumToEquivariant D)).source.left =
      (descentDatumGroupoidArrowsIso D).hom ≫ D.transitionPullbackIso.hom ≫
        pullback.snd f (D.over.hom ≫ f) := by
  have hsrc :
      (pullback.lift (pullback.fst (structureMap f D.over) (pairTarget f))
          (pullback.snd (structureMap f D.over) (pairTarget f)) pullback.condition ≫
        (descentDatumDescentIso D).hom ≫
          pullback.snd (pairSource f) (structureMap f D.over)) =
      (pairTargetPullbackIso (structureMap f D.over)).hom ≫ D.transition.hom.left ≫
        prod.snd := by
    rw [pullback.lift_fst_snd, Category.id_comp]
    simp only [descentDatumDescentIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
      DescentDatum.transitionIso_hom, pairSourcePullbackIso_inv_comp_snd]
  have hΦ : D.transitionPullbackIso.hom =
      (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).inv ≫
        D.transition.hom.left.left ≫
          (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom := rfl
  refine (congrArg Over.Hom.left hsrc).trans ?_
  rw [descentDatumGroupoidArrowsIso_hom, hΦ, Category.assoc, Category.assoc,
    Iso.hom_inv_id_assoc]
  simp only [Over.comp_left, Category.assoc, D.prodLeftIso_hom_pullbackSnd]

/-- The target of an arrow of the groupoid of a descent datum, on points: it is the point of
`V` of the corresponding point of `V ×_S X`. -/
lemma descentDatumGroupoid_target_left_apply
    (r : (pullback (structureMap f D.over) (pairTarget f)).left) :
    (equivariantActionGroupoid (descentDatumToEquivariant D)).target.left.base r =
      pullback.fst (D.over.hom ≫ f) f ((descentDatumGroupoidArrowsIso D).hom r) := by
  rw [descentDatumGroupoid_target_left]
  exact Scheme.Hom.comp_apply _ _ r

/-- The source of an arrow of the groupoid of a descent datum, on points: it is the point of
`V` obtained by applying the gluing isomorphism to the corresponding point of `V ×_S X`. -/
lemma descentDatumGroupoid_source_left_apply
    (r : (pullback (structureMap f D.over) (pairTarget f)).left) :
    (equivariantActionGroupoid (descentDatumToEquivariant D)).source.left.base r =
      pullback.snd f (D.over.hom ≫ f)
        (D.transitionPullbackIso.hom ((descentDatumGroupoidArrowsIso D).hom r)) := by
  rw [descentDatumGroupoid_source_left]
  exact (Scheme.Hom.comp_apply _ _ r).trans (Scheme.Hom.comp_apply _ _ _)

/-! ### Invariance of an open: the two notions agree -/

/-- If a subset `E` of `V` is invariant under the groupoid of a descent datum, then the gluing
isomorphism carries every point of `E ×_S X` into `X ×_S E`. -/
theorem snd_transitionPullbackIso_hom_mem_of_isInvariantSet {E : Set D.over.left}
    (hE : IsInvariantSet (equivariantActionGroupoid (descentDatumToEquivariant D)) E)
    {y : ↥(pullback (D.over.hom ≫ f) f)} (hy : pullback.fst (D.over.hom ≫ f) f y ∈ E) :
    pullback.snd f (D.over.hom ≫ f) (D.transitionPullbackIso.hom y) ∈ E := by
  have hr := Set.ext_iff.1 (GroupoidScheme.source_preimage_eq_target_preimage _ hE)
    ((descentDatumGroupoidArrowsIso D).inv y)
  have h := Scheme.inv_hom_apply (descentDatumGroupoidArrowsIso D) y
  have ht := (descentDatumGroupoid_target_left_apply D _).trans
    (congrArg (pullback.fst (D.over.hom ≫ f) f) h)
  have hs := (descentDatumGroupoid_source_left_apply D _).trans
    (congrArg (fun z ↦ pullback.snd f (D.over.hom ≫ f) (D.transitionPullbackIso.hom z)) h)
  exact (congrArg (· ∈ E) hs).mp (hr.2 ((congrArg (· ∈ E) ht).mpr hy))

/-- An open invariant under the groupoid of a descent datum is invariant under the gluing
isomorphism. -/
theorem isTransitionInvariant_of_isInvariantOpen (W : D.over.left.Opens)
    (hW : IsInvariantOpen (equivariantActionGroupoid (descentDatumToEquivariant D)) W) :
    D.IsTransitionInvariant W :=
  D.isTransitionInvariant_of_le W fun _ ⟨_, hy, h⟩ ↦
    h ▸ snd_transitionPullbackIso_hom_mem_of_isInvariantSet D hW hy

end AlgebraicGeometry

end
