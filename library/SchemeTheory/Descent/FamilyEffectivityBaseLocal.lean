/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/FamilyEffectivityBaseLocal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Descent.CanonicalDatumAlongRefinement

/-!
# Charts of a descent datum relative to a family

A chart of a descent datum relative to a family `f i : X i ⟶ S` is a scheme over `S` with
projections from the components of the datum which exhibit these as its base changes and are
preserved by the gluing isomorphisms.  A descent datum with a chart is effective.

## Main definitions

* `AlgebraicGeometry.DescentData.srcGluingMap`, `AlgebraicGeometry.DescentData.tgtGluingMap`: the
  maps between the sources and the targets of the gluing isomorphisms induced by morphisms of the
  components.
* `AlgebraicGeometry.DescentData.Chart`: a chart of a descent datum.

## Main results

* `AlgebraicGeometry.DescentData.comm_iff_gluingPullback`: the compatibility of morphisms of the
  components with the gluing isomorphisms, in terms of fibre products.
* `AlgebraicGeometry.DescentData.Chart.isFamilyEffective`: a descent datum with a chart is
  effective.

## References

* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
* [Stacks Project, Tag 02VU](https://stacks.math.columbia.edu/tag/02VU)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace DescentData

variable {ι : Type v} {S : Scheme.{u}} {X : ι → Scheme.{u}} {f : ∀ i, X i ⟶ S}
  {D E : DescentData f}

/-- The map between the sources of the gluing isomorphisms induced by morphisms of the
components. -/
def srcGluingMap (u : ∀ i, D.obj i ⟶ E.obj i) (i j : ι) :
    pullback ((D.obj i).hom ≫ f i) (f j) ⟶ pullback ((E.obj i).hom ≫ f i) (f j) :=
  pullback.map _ _ _ _ (u i).left (𝟙 (X j)) (𝟙 S) (by simp) (by simp)

/-- The map between the targets of the gluing isomorphisms induced by morphisms of the
components. -/
def tgtGluingMap (u : ∀ i, D.obj i ⟶ E.obj i) (i j : ι) :
    pullback (f i) ((D.obj j).hom ≫ f j) ⟶ pullback (f i) ((E.obj j).hom ≫ f j) :=
  pullback.map _ _ _ _ (𝟙 (X i)) (u j).left (𝟙 S) (by simp) (by simp)

/-- The first projection of `srcGluingMap`. -/
@[reassoc (attr := simp)]
lemma srcGluingMap_fst (u : ∀ i, D.obj i ⟶ E.obj i) (i j : ι) :
    srcGluingMap u i j ≫ pullback.fst _ _ = pullback.fst _ _ ≫ (u i).left :=
  pullback.lift_fst _ _ _

/-- The second projection of `srcGluingMap`. -/
@[reassoc (attr := simp)]
lemma srcGluingMap_snd (u : ∀ i, D.obj i ⟶ E.obj i) (i j : ι) :
    srcGluingMap u i j ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The first projection of `tgtGluingMap`. -/
@[reassoc (attr := simp)]
lemma tgtGluingMap_fst (u : ∀ i, D.obj i ⟶ E.obj i) (i j : ι) :
    tgtGluingMap u i j ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The second projection of `tgtGluingMap`. -/
@[reassoc (attr := simp)]
lemma tgtGluingMap_snd (u : ∀ i, D.obj i ⟶ E.obj i) (i j : ι) :
    tgtGluingMap u i j ≫ pullback.snd _ _ = pullback.snd _ _ ≫ (u j).left :=
  pullback.lift_snd _ _ _

/-- The underlying morphism of a map of products in `Over S`, in terms of fibre products. -/
private lemma prodMapLeft_eq {A B A' B' : Over S} (p : A ⟶ A') (q : B ⟶ B') :
    (Over.prodLeftIsoPullback A B).inv ≫ (prod.map p q).left ≫
        (Over.prodLeftIsoPullback A' B').hom =
      pullback.map A.hom B.hom A'.hom B'.hom p.left q.left (𝟙 S) (by simp) (by simp) := by
  apply pullback.hom_ext
  · simp only [Category.assoc, Over.prodLeftIsoPullback_hom_fst, pullback.lift_fst]
    rw [← Over.comp_left, prod.map_fst, Over.comp_left]
    simp
  · simp only [Category.assoc, Over.prodLeftIsoPullback_hom_snd, pullback.lift_snd]
    rw [← Over.comp_left, prod.map_snd, Over.comp_left]
    simp

/-- The gluing isomorphism on fibre products, in terms of that on products in `Over S`. -/
private lemma gluingPullbackIso_hom_eq (D : DescentData f) (i j : ι) :
    (D.gluingPullbackIso i j).hom =
      (Over.prodLeftIsoPullback ((Over.map (f i)).obj (D.obj i)) (Over.mk (f j))).inv ≫
        (D.gluing i j).hom.left.left ≫
          (Over.prodLeftIsoPullback (Over.mk (f i)) ((Over.map (f j)).obj (D.obj j))).hom := by
  simp only [DescentData.gluingPullbackIso, DescentData.gluingIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Over.forget_map]

/-- The compatibility of morphisms of the components with the gluing isomorphisms holds on fibre
products if and only if it holds on products in `Over S`. -/
lemma comm_iff_gluingPullback (u : ∀ i, D.obj i ⟶ E.obj i) (i j : ι) :
    (srcGluingMap u i j ≫ (E.gluingPullbackIso i j).hom =
        (D.gluingPullbackIso i j).hom ≫ tgtGluingMap u i j) ↔
      prod.map ((Over.map (f i)).map (u i)) (𝟙 (Over.mk (f j))) ≫ (E.gluing i j).hom.left =
        (D.gluing i j).hom.left ≫
          prod.map (𝟙 (Over.mk (f i))) ((Over.map (f j)).map (u j)) := by
  have hs : srcGluingMap u i j = _ :=
    (prodMapLeft_eq ((Over.map (f i)).map (u i)) (𝟙 (Over.mk (f j)))).symm
  have ht : tgtGluingMap u i j = _ :=
    (prodMapLeft_eq (𝟙 (Over.mk (f i))) ((Over.map (f j)).map (u j))).symm
  rw [hs, ht, gluingPullbackIso_hom_eq, gluingPullbackIso_hom_eq]
  simp [Over.OverMorphism.ext_iff]

/-- A morphism of descent data commutes with the gluing isomorphisms on fibre products. -/
lemma gluingPullback_naturality (φ : D ⟶ E) (i j : ι) :
    srcGluingMap φ.hom i j ≫ (E.gluingPullbackIso i j).hom =
      (D.gluingPullbackIso i j).hom ≫ tgtGluingMap φ.hom i j :=
  (comm_iff_gluingPullback φ.hom i j).mpr (φ.comm i j)

section Chart

attribute [local implicit_reducible] CanonicalDatum.datum CanonicalDatum.functor

/-- A chart of a descent datum relative to a family: a scheme over the base with projections from
the components, which exhibit them as its base changes and are preserved by the gluing
isomorphisms. -/
structure Chart (D : DescentData f) where
  /-- The scheme over the base. -/
  base : Over S
  /-- The projection of the `i`-th component of the datum onto it. -/
  proj (i : ι) : (D.obj i).left ⟶ base.left
  /-- The `i`-th component of the datum is the base change of `base` along the `i`-th member of
  the family. -/
  isPullback (i : ι) : IsPullback (proj i) (D.obj i).hom base.hom (f i)
  /-- The gluing isomorphisms of the datum preserve the projection. -/
  compat (i j : ι) :
    (D.gluingPullbackIso i j).hom ≫
        pullback.snd (f i) ((D.obj j).hom ≫ f j) ≫ proj j =
      pullback.fst ((D.obj i).hom ≫ f i) (f j) ≫ proj i

namespace Chart

variable (C : D.Chart)

/-- The isomorphism of the `i`-th component with the base change of the scheme of a chart. -/
def objIso (i : ι) : D.obj i ≅ (Over.pullback (f i)).obj C.base :=
  Over.isoMk (C.isPullback i).isoPullback (by
    simpa only [Over.pullback_obj_hom] using (C.isPullback i).isoPullback_hom_snd)

/-- The isomorphism `C.objIso i` followed by the first projection is `C.proj i`. -/
@[reassoc]
lemma objIso_hom_left_fst (i : ι) :
    (C.objIso i).hom.left ≫ pullback.fst C.base.hom (f i) = C.proj i :=
  (C.isPullback i).isoPullback_hom_fst

include C in
/-- A descent datum with a chart is effective. -/
theorem isFamilyEffective : D.IsFamilyEffective :=
  ⟨C.base, ⟨(D.isoCanonicalDatum C.base C.objIso fun i j ↦ by
    simpa only [C.objIso_hom_left_fst] using C.compat i j).symm⟩⟩

end Chart

end Chart

end DescentData

end AlgebraicGeometry

end

end
