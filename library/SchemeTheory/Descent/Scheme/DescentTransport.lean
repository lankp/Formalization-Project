/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/DescentTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import Preliminaries.CommutativeAlgebra.Algebra.DirectLimit.IsDirectedColimit
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import SchemeTheory.Descent.OpenSubsetFpqc
public import SchemeTheory.Descent.Topologies.StandardCoveringDisjointUnion
public import SchemeTheory.EtaleCohomology.Topologies.StandardRefinement
public import SchemeTheory.LimitsOfSchemes.General.Approximation
public import SchemeTheory.MoreOnMorphisms.Descent.SeparatedQuasiFiniteSchemeDescent
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering

/-!
# Descent data as operations on points

Let `p : V ⟶ X` be a morphism. A descent transport moves a point `a : T ⟶ V` to a point of `V` over
a given `b : T ⟶ X`.

## Main definitions

* `AlgebraicGeometry.DescentTransport`: such an operation.
* `AlgebraicGeometry.transportDescentData`: the descent datum given by it.
* `AlgebraicGeometry.DescentTransport.mapRightAdjoint`: its image under a right adjoint.

## Main results

* `AlgebraicGeometry.exists_effectiveTransport`: a descent transport for a separated and locally
  quasi-finite morphism locally of finite type is effective along a surjective, flat and
  quasi-compact morphism.

## References

* [Stacks Project, Tag 023V](https://stacks.math.columbia.edu/tag/023V)
* [Stacks Project, Tag 02W8](https://stacks.math.columbia.edu/tag/02W8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Groupoids Opposite

universe u

namespace AlgebraicGeometry

namespace DescentDatum.Descended

variable {X B : Scheme.{u}} {f : X ⟶ B} {D : DescentDatum f}

/-- A point of a product over `B` as a point of the fibre product. -/
lemma prodLift_left_comp_prodLeftIsoPullback {A A' : Over B} {T : Over B} (v : T ⟶ A)
    (x : T ⟶ A') (h : v.left ≫ A.hom = x.left ≫ A'.hom) :
    (prod.lift v x).left ≫ (Over.prodLeftIsoPullback A A').hom =
      pullback.lift v.left x.left h := by
  refine pullback.hom_ext ?_ ?_ <;>
    simp only [Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.prodLeftIsoPullback_hom_snd,
      pullback.lift_fst, pullback.lift_snd, ← Over.comp_left, prod.lift_fst, prod.lift_snd]

/-- The morphism to a descended scheme is invariant under the action of the points of `X`. -/
lemma proj_act (Q : D.Descended) {T : Over B} (v : T ⟶ (Over.map f).obj D.over)
    (x : T ⟶ Over.mk f) : (D.act v x).left ≫ Q.proj = v.left ≫ Q.proj := by
  have hvx : v.left ≫ ((Over.map f).obj D.over).hom = x.left ≫ (Over.mk f).hom :=
    (Over.w v).trans (Over.w x).symm
  have hiso : D.transitionPullbackIso.hom =
      (Over.prodLeftIsoPullback ((Over.map f).obj D.over) (Over.mk f)).inv ≫
        (D.transition.hom.left).left ≫
        (Over.prodLeftIsoPullback (Over.mk f) ((Over.map f).obj D.over)).hom := by
    rfl
  have h := congrArg (pullback.lift v.left x.left hvx ≫ ·) Q.proj_invariant
  simp only [hiso, Category.assoc] at h
  rw [← Category.assoc (pullback.lift v.left x.left hvx),
    ← prodLift_left_comp_prodLeftIsoPullback v x hvx] at h
  simp only [Category.assoc, Iso.hom_inv_id_assoc] at h
  have hl : (D.act v x).left = (prod.lift v x).left ≫ (D.transition.hom.left).left ≫
      (prod.snd : Over.mk f ⨯ (Over.map f).obj D.over ⟶ _).left := by
    rw [DescentDatum.act, gluingAction]
    simp only [Over.comp_left]
  have hr : v.left = (prod.lift v x).left ≫
      (prod.fst : (Over.map f).obj D.over ⨯ Over.mk f ⟶ _).left := by
    rw [← Over.comp_left, prod.lift_fst]
  rw [hl, hr, ← Over.prodLeftIsoPullback_hom_snd, ← Over.prodLeftIsoPullback_hom_fst]
  simp only [Category.assoc] at h ⊢
  exact h

end DescentDatum.Descended

/-- An operation that moves a point `a : T ⟶ V` to a point of `V` over `b : T ⟶ X`. It fixes `a` if
`b` is the image of `a`, moving twice is moving once, and it is natural in `T`. -/
structure DescentTransport {C : Type*} [Category C] {V X : C} (p : V ⟶ X) where
  /-- The point `a` moved to a point over `b`. -/
  move : ∀ {T : C}, (T ⟶ V) → (T ⟶ X) → (T ⟶ V)
  /-- It lies over `b`. -/
  base : ∀ {T : C} (a : T ⟶ V) (b : T ⟶ X), move a b ≫ p = b
  /-- A point is fixed by its image in `X`. -/
  refl : ∀ {T : C} (a : T ⟶ V), move a (a ≫ p) = a
  /-- Moving twice is moving once. -/
  trans : ∀ {T : C} (a : T ⟶ V) (b c : T ⟶ X), move (move a b) c = move a c
  /-- The operation is natural in `T`. -/
  naturality : ∀ {T T' : C} (f : T' ⟶ T) (a : T ⟶ V) (b : T ⟶ X),
    f ≫ move a b = move (f ≫ a) (f ≫ b)

/-- The isomorphism `V ⨯ X ≅ X ⨯ V` that sends `(a, b)` to `(a ≫ p, d.move a b)`. -/
noncomputable def transportGluing {C : Type*} [Category C] [HasBinaryProducts C]
    {V X : C} {p : V ⟶ X} (d : DescentTransport p) : V ⨯ X ≅ X ⨯ V where
  hom := prod.lift (prod.fst ≫ p) (d.move prod.fst prod.snd)
  inv := prod.lift (d.move prod.snd prod.fst) (prod.snd ≫ p)
  hom_inv_id := by
    apply prod.hom_ext
    · simp only [Category.assoc, prod.lift_fst, d.naturality, prod.lift_snd]
      rw [d.trans, d.refl]
      simp
    · simp [d.base]
  inv_hom_id := by
    apply prod.hom_ext
    · simp [d.base]
    · simp only [Category.assoc, prod.lift_snd, d.naturality, prod.lift_fst]
      rw [d.trans, d.refl]
      simp

/-- The descent datum relative to `f` with gluing isomorphism `transportGluing d`. -/
noncomputable def transportDescentData {B X : Scheme.{u}} (f : X ⟶ B)
    (W : Over X) (d : DescentTransport (structureMap f W)) :
    AlgebraicGeometry.DescentData (fun _ : Unit ↦ f) where
  obj _ := W
  gluing _ _ := Over.isoMk (transportGluing d) (by
    apply prod.hom_ext <;> simp [transportGluing, d.base])
  cocycle _ _ _ := by
    apply prod.hom_ext
    · apply prod.hom_ext <;>
        simp [transportGluing, prodMapLastTwo, prodMapFirstThird,
          d.base, d.naturality]
    · simp [transportGluing, prodMapLastTwo, prodMapFirstThird,
        d.base, d.naturality, d.trans]

/-- The descent transport for `F.map p` given by one for `p`, for a right adjoint `F`. -/
noncomputable def DescentTransport.mapRightAdjoint
    {C D : Type*} [Category C] [Category D] {L : D ⥤ C} {F : C ⥤ D}
    (adj : L ⊣ F) {V X : C} {p : V ⟶ X} (d : DescentTransport p) :
    DescentTransport (F.map p) where
  move {T} a b := adj.homEquiv T V
    (d.move ((adj.homEquiv T V).symm a) ((adj.homEquiv T X).symm b))
  base a b := by
    rw [← adj.homEquiv_naturality_right, d.base, Equiv.apply_symm_apply]
  refl a := by
    rw [adj.homEquiv_naturality_right_symm, d.refl, Equiv.apply_symm_apply]
  trans a b c := by simp only [Equiv.symm_apply_apply, d.trans]
  naturality f a b := by
    rw [← adj.homEquiv_naturality_left, d.naturality,
      adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm]

/-- The descent transport `d.mapRightAdjoint adj` on the images of points under `F` is the image of
`d`. -/
lemma DescentTransport.mapRightAdjoint_move_map
    {C D : Type*} [Category C] [Category D] {L : D ⥤ C} {F : C ⥤ D}
    (adj : L ⊣ F) {V X : C} {p : V ⟶ X} (d : DescentTransport p)
    {T : C} (a : T ⟶ V) (b : T ⟶ X) :
    (d.mapRightAdjoint adj).move (F.map a) (F.map b) = F.map (d.move a b) := by
  simp only [DescentTransport.mapRightAdjoint, Adjunction.homEquiv_symm_apply]
  change adj.homEquiv _ _ (d.move
    ((F ⋙ L).map a ≫ adj.counit.app V) ((F ⋙ L).map b ≫ adj.counit.app X)) = _
  rw [adj.counit.naturality a, adj.counit.naturality b]
  simp only [Functor.id_map, ← d.naturality, Adjunction.homEquiv_apply,
    Functor.map_comp, ← Category.assoc, adj.right_triangle_components, Category.id_comp]

/-- The action of the points of `X` for the descent datum of a descent transport is the
transport. -/
lemma transportDescentData_act {B X : Scheme.{u}} (f : X ⟶ B) (W : Over X)
    (d : DescentTransport (structureMap f W)) {T : Over B}
    (v : T ⟶ (Over.map f).obj W) (x : T ⟶ Over.mk f) :
    DescentDatum.act (transportDescentData f W d) v x = d.move v x := by
  change prod.lift v x ≫
    prod.lift (prod.fst ≫ structureMap f W) (d.move prod.fst prod.snd) ≫ prod.snd = d.move v x
  rw [prod.lift_snd, d.naturality, prod.lift_fst, prod.lift_snd]

/-- Let `f : X ⟶ B` be surjective, flat and quasi-compact, and let `p : R ⟶ X` be separated, locally
quasi-finite and locally of finite type, with a descent transport. Then `R` is the base change of a
scheme `Y` over `B`, and the morphism `R ⟶ Y` is invariant under the transport. See also
[SGA, 3 X 5.4]. -/
lemma exists_effectiveTransport {S : Scheme.{u}} {R X B : Over S}
    (p : R ⟶ X) (f : X ⟶ B)
    (d : DescentTransport (Over.homMk p : Over.mk (p ≫ f) ⟶ Over.mk f))
    [Surjective f.left] [Flat f.left] [QuasiCompact f.left]
    [IsSeparated p.left] [LocallyOfFiniteType p.left] [LocallyQuasiFinite p.left] :
    ∃ (Y : Over S) (j : Y ⟶ B) (r : R ⟶ Y), IsPullback r p j f ∧
      ∀ {T : Over B} (a : T ⟶ Over.mk (p ≫ f)) (b : T ⟶ Over.mk f),
        (d.move a b).left ≫ r = a.left ≫ r := by
  let E := Over.iteratedSliceEquiv B
  let d' : DescentTransport (structureMap f.left (Over.mk p.left)) :=
    d.mapRightAdjoint E.symm.toAdjunction
  obtain ⟨Q⟩ := DescentDatum.nonempty_descended_of_isEffective
    (DescentDatum.isEffective_of_isSeparated_of_locallyQuasiFinite
      (transportDescentData f.left (Over.mk p.left) d')
      (show IsSeparated p.left from inferInstance)
      (show LocallyQuasiFinite p.left from inferInstance)
      (show LocallyOfFiniteType p.left from inferInstance))
  have hw : Q.proj ≫ Q.base.hom = p.left ≫ f.left := Q.isPullback.w.symm
  let r : R ⟶ (Over.map B.hom).obj Q.base := Over.homMk Q.proj (by
    change Q.proj ≫ Q.base.hom ≫ B.hom = R.hom
    rw [← Category.assoc, hw]
    exact (Category.assoc _ _ _).trans ((congrArg (p.left ≫ ·) (Over.w f)).trans (Over.w p)))
  let j : (Over.map B.hom).obj Q.base ⟶ B := Over.homMk Q.base.hom
  refine ⟨_, j, r, .of_map (Over.forget S) (Over.OverMorphism.ext hw) Q.isPullback.flip,
    fun {T} a b ↦ Over.OverMorphism.ext ?_⟩
  have h := Q.proj_act (E.functor.map a) (E.functor.map b)
  have hact := transportDescentData_act f.left (Over.mk p.left) d'
    (E.functor.map a) (E.functor.map b)
  have hmap : d'.move (E.functor.map a) (E.functor.map b) = E.functor.map (d.move a b) :=
    DescentTransport.mapRightAdjoint_move_map E.symm.toAdjunction d a b
  exact (congrArg (fun q ↦ q.left ≫ Q.proj) (hact.trans hmap)).symm.trans h

end AlgebraicGeometry
