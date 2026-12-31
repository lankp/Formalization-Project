/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Descent.LocalOnSourceTopologies.CanonicalDatum
public import SchemeTheory.Descent.PullbackFullyFaithful.DescentIso
public import SchemeTheory.Descent.Scheme.SingleMorphism

/-!
# Effectivity for a morphism and for the family consisting of it

Effectivity of a descent datum for a single morphism `f : X ⟶ S` can be defined by the pullback of
trivial descent data or by the canonical descent data of the family with the one member `f`.  The
two functors which assign to a scheme over `S` a descent datum are isomorphic, so the two notions
agree.

## Main definitions

* `AlgebraicGeometry.DescentData.canonicalFunctorIso`: the isomorphism of the two functors.

## Main results

* `AlgebraicGeometry.DescentData.isFamilyEffective_iff_isEffective`: the two notions agree.

## Implementation notes

`CanonicalDatum.datum` and `CanonicalDatum.functor` are locally `implicit_reducible`: the statements
compose with projections of the fibre products which are their components.

## References

* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
-/

@[expose] public section

noncomputable section

universe u

namespace AlgebraicGeometry.DescentData

open CategoryTheory Limits

attribute [local implicit_reducible] CanonicalDatum.datum CanonicalDatum.functor

variable {S X : Scheme.{u}} {f : X ⟶ S}

/-- The action of a descent datum relative to the identity of `S` is the first projection. -/
lemma actOn_id (D : DescentData (fun _ : Unit ↦ 𝟙 S)) :
    D.actOn = pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) := by
  have hsnd : pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) ≫ (D.obj ()).hom =
      pullback.snd ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) := by
    simpa using pullback.condition (f := (D.obj ()).hom ≫ 𝟙 S) (g := 𝟙 S)
  have key : pullback.lift (pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S))
      (pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) ≫ (D.obj ()).hom)
      (Category.assoc _ _ _).symm = 𝟙 _ :=
    pullback.hom_ext ((pullback.lift_fst _ _ _).trans (Category.id_comp _).symm)
      ((pullback.lift_snd _ _ _).trans (hsnd.trans (Category.id_comp _).symm))
  calc D.actOn
      = pullback.lift (pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S))
          (pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) ≫ (D.obj ()).hom)
          (Category.assoc _ _ _).symm ≫ D.actOn := by rw [key, Category.id_comp]
    _ = pullback.fst ((D.obj ()).hom ≫ 𝟙 S) (𝟙 S) := D.act_self _

variable (f) in
/-- The canonical descent datum of a scheme over `S` relative to the family with the one member
`f`. -/
abbrev canonicalSingletonFamilyDatum (U : Over S) : DescentDatum f :=
  (canonicalFamilyDescentFunctor (fun _ : Unit ↦ f)).functor.obj U

/-- The action of the canonical descent datum of `U`, followed by the projection to `U`, is the
first projection followed by the projection to `U`. -/
lemma canonicalSingletonFamilyDatum_actOn_comp_fst (U : Over S) :
    (canonicalSingletonFamilyDatum f U).actOn ≫ pullback.fst U.hom f =
      pullback.fst (((canonicalSingletonFamilyDatum f U).obj ()).hom ≫ f) f ≫
        pullback.fst U.hom f := by
  have h := (canonicalFamilyDescentFunctor (fun _ : Unit ↦ f)).gluing U () ()
  simp only [eqToHom_refl, Over.id_left, Category.id_comp] at h
  simpa only [DescentData.actOn, Category.assoc] using h

/-- The pullback along `f` of a descent datum relative to `𝟙 S` is the canonical descent datum of
its underlying scheme over `S`. -/
def pulledBackTrivialDatumIso (P : PullbackFunctor (𝟙 S) f (𝟙 S) f (by simp))
    (T : DescentData (fun _ : Unit ↦ 𝟙 S)) :
    P.functor.obj T ≅ canonicalSingletonFamilyDatum f (T.obj ()) := by
  refine isoOfActOn (P.objIso T) ?_
  have hE : (canonicalSingletonFamilyDatum f (T.obj ())).actOn ≫ pullback.snd (T.obj ()).hom f =
      pullback.snd (((canonicalSingletonFamilyDatum f (T.obj ())).obj ()).hom ≫ f) f :=
    (canonicalSingletonFamilyDatum f (T.obj ())).actOn_hom
  apply pullback.hom_ext
  · rw [Category.assoc, P.actOn_objIso_fst T, actOn_id T, P.sourceMap_fst T, Category.assoc,
      canonicalSingletonFamilyDatum_actOn_comp_fst, actOnMap_fst_assoc]
  · rw [Category.assoc, P.objIso_hom_left_snd T, actOn_hom, Category.assoc, hE, actOnMap_snd]

/-- The two functors from schemes over `S` to descent data for `f` are isomorphic. -/
def canonicalFunctorIso (f : X ⟶ S) :
    canonicalFunctor f ≅ (canonicalFamilyDescentFunctor (fun _ : Unit ↦ f)).functor :=
  NatIso.ofComponents
    (fun U ↦ pulledBackTrivialDatumIso (pullbackFunctor (𝟙 S) f (𝟙 S) f (by simp))
      ((trivialFunctor S).obj U))
    fun g ↦ hom_ext fun _ ↦
      ((pullbackFunctor (𝟙 S) f (𝟙 S) f (by simp)).map ((trivialFunctor S).map g)).symm

/-- A descent datum for a morphism is effective if and only if it is effective for the family
with this one member. -/
theorem isFamilyEffective_iff_isEffective (D : DescentDatum f) :
    D.IsFamilyEffective ↔ D.IsEffective := by
  constructor
  · rintro ⟨U, ⟨e⟩⟩
    exact ⟨U, ⟨(canonicalFunctorIso f).app U ≪≫ e⟩⟩
  · rintro ⟨U, ⟨e⟩⟩
    exact ⟨U, ⟨((canonicalFunctorIso f).app U).symm ≪≫ e⟩⟩

/-- An effective descent datum for a morphism is effective for the family with this one member. -/
theorem isFamilyEffective_of_isEffective {D : DescentDatum f} (h : D.IsEffective) :
    D.IsFamilyEffective :=
  (isFamilyEffective_iff_isEffective D).2 h

/-- A descent datum for a morphism which is effective for the family with this one member is
effective. -/
theorem isEffective_of_isFamilyEffective {D : DescentDatum f} (h : D.IsFamilyEffective) :
    D.IsEffective :=
  (isFamilyEffective_iff_isEffective D).1 h

end AlgebraicGeometry.DescentData

end

end
