/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/DescentDataReindex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Descent.LocalOnSourceTopologies.CanonicalDatum

/-!
# Reindexing descent data

A descent datum relative to a family `f i : X i ⟶ S` gives one relative to `f (e j)` for every map
`e` of index types.  Effectivity is preserved, and for a bijection `e` it is reflected.

## Main definitions

* `AlgebraicGeometry.DescentData.reindexFunctor`: reindexing as a functor.

## Main results

* `AlgebraicGeometry.DescentData.isFamilyEffective_reindex`,
  `AlgebraicGeometry.DescentData.isFamilyEffective_of_reindex`: effectivity under reindexing.
* `AlgebraicGeometry.DescentData.ofArrows_const_eq_singleton`: a constant nonempty family generates
  the presieve of its one morphism.

## References

* [Stacks Project, Tag 0245](https://stacks.math.columbia.edu/tag/0245)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
-/

@[expose] public section

noncomputable section

universe u v w

namespace AlgebraicGeometry.DescentData

open CategoryTheory CategoryTheory.Limits

variable {ι : Type v} {J : Type w} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}

/-- The descent datum relative to `f (e j)` given by one relative to `f i` and a map `e` of index
types. -/
def reindex (e : J → ι) (D : DescentData f) : DescentData (fun j ↦ f (e j)) where
  obj j := D.obj (e j)
  gluing j j' := D.gluing (e j) (e j')
  cocycle j j' j'' := D.cocycle (e j) (e j') (e j'')

/-- The components of `D.reindex e`. -/
@[simp]
lemma reindex_obj (e : J → ι) (D : DescentData f) (j : J) :
    (D.reindex e).obj j = D.obj (e j) := rfl

/-- The gluing isomorphisms of `D.reindex e`. -/
@[simp]
lemma reindex_gluing (e : J → ι) (D : DescentData f) (j j' : J) :
    (D.reindex e).gluing j j' = D.gluing (e j) (e j') := rfl

/-- Reindexing descent data along a map of index types, as a functor. -/
@[simps]
def reindexFunctor (e : J → ι) : DescentData f ⥤ DescentData (fun j ↦ f (e j)) where
  obj D := D.reindex e
  map φ := { hom := fun j ↦ φ.hom (e j), comm := fun j j' ↦ φ.comm (e j) (e j') }
  map_id _ := hom_ext fun _ ↦ rfl
  map_comp _ _ := hom_ext fun _ ↦ rfl

/-- A constant nonempty family generates the presieve consisting of its one morphism. -/
lemma ofArrows_const_eq_singleton {J : Type w} [Nonempty J] {S X : Scheme.{u}} (f : X ⟶ S) :
    CategoryTheory.Presieve.ofArrows (fun _ : J ↦ X) (fun _ ↦ f) =
      CategoryTheory.Presieve.singleton f := by
  funext Y
  ext g
  constructor
  · rintro ⟨_⟩
    exact Presieve.singleton.mk
  · rintro ⟨_⟩
    exact Presieve.ofArrows.mk (Classical.arbitrary J)

/-- Reindexing carries canonical descent data to canonical descent data. -/
def reindexCanonicalIso (e : J → ι) (W : Over S) :
    ((canonicalFamilyDescentFunctor f).functor.obj W).reindex e ≅
      (canonicalFamilyDescentFunctor (fun j ↦ f (e j))).functor.obj W :=
  Iso.refl _

/-- The reindexing of an effective descent datum is effective. -/
theorem isFamilyEffective_reindex (e : J → ι) {D : DescentData f} (h : D.IsFamilyEffective) :
    (D.reindex e).IsFamilyEffective := by
  obtain ⟨W, ⟨i⟩⟩ := h
  exact ⟨W, ⟨(reindexCanonicalIso e W).symm ≪≫ (reindexFunctor e).mapIso i⟩⟩

/-- A descent datum whose reindexing along a bijection is effective is effective. -/
theorem isFamilyEffective_of_reindex (e : J ≃ ι) {D : DescentData f}
    (h : (D.reindex e).IsFamilyEffective) : D.IsFamilyEffective := by
  have key : ∀ g : ι ≃ ι, g = Equiv.refl ι →
      (D.reindex g).IsFamilyEffective → D.IsFamilyEffective := by
    rintro _ rfl
    exact id
  exact key (e.symm.trans e) e.symm_trans_self (isFamilyEffective_reindex e.symm h)

end AlgebraicGeometry.DescentData

end

end
