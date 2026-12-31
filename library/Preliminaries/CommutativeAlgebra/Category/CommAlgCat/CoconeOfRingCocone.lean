/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/CommAlgCat/CoconeOfRingCocone.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits

/-!
# Filtered colimits of commutative algebras and of their rings

## Main definitions

* `DCAG.CommAlgCat.algebraOfRingCocone`: the algebra structure on the vertex of a cocone of rings
  under a filtered diagram of `A`-algebras.
* `DCAG.CommAlgCat.commAlgCoconeOfRingCocone`: the cocone of algebras.

## Main results

* `DCAG.CommAlgCat.forget₂CommRingCat_preservesFilteredColimits`: the forgetful functor to
  commutative rings preserves filtered colimits, for index categories of any size.
* `DCAG.CommAlgCat.forget_preservesFilteredColimitsOfSize`: the forgetful functor to types preserves
  the filtered colimits over index categories no larger than the algebras.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w a

namespace DCAG.CommAlgCat

/-- The algebra structure on the vertex of a cocone of rings under a diagram of algebras,
transported along the leg at a chosen index. -/
abbrev algebraOfRingCocone {A : Type u} [CommRing A]
    {J : Type v} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{a} A}
    (c : Cocone (F ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a})) (j : J) :
    Algebra A c.pt :=
  (c.ι.app j).hom.comp (algebraMap A (F.obj j)) |>.toAlgebra

/-- A cocone of commutative rings under a diagram of algebras over a filtered index category is
a cocone of algebras, for the algebra structure transported along the leg at a chosen index. -/
def commAlgCoconeOfRingCocone {A : Type u} [CommRing A]
    {J : Type v} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{a} A}
    (c : Cocone (F ⋙ forget₂ (CommAlgCat.{a} A) CommRingCat.{a})) (j : J) : Cocone F where
  pt :=
    letI : Algebra A c.pt := algebraOfRingCocone c j
    CommAlgCat.of A c.pt
  ι.app k := by
    letI : Algebra A c.pt := algebraOfRingCocone c j
    refine CommAlgCat.ofHom { __ := (c.ι.app k).hom, commutes' r := ?_ }
    simp [RingHom.algebraMap_toAlgebra', ← c.w (IsFiltered.leftToMax j k),
      ← c.w (IsFiltered.rightToMax j k)]
  ι.naturality k k' f := by
    ext
    exact c.ι.naturality_apply f _

/-- Forgetting the algebra structure of a colimit cocone of algebras over a filtered index
category gives a colimit cocone of commutative rings. -/
noncomputable def isColimitForgetToCommRing {A : Type u} [CommRing A]
    {J : Type v} [Category.{w} J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{a} A} {c : Cocone F} (hc : IsColimit c) :
    IsColimit ((forget₂ (CommAlgCat.{a} A) CommRingCat.{a}).mapCocone c) where
  desc s := (forget₂ (CommAlgCat.{a} A) CommRingCat.{a}).map
    (hc.desc (commAlgCoconeOfRingCocone s IsFiltered.nonempty.some))
  fac s k := congrArg (forget₂ (CommAlgCat.{a} A) CommRingCat.{a}).map
    (hc.fac (commAlgCoconeOfRingCocone s IsFiltered.nonempty.some) k)
  uniq s m hm := by
    let : Algebra A s.pt := algebraOfRingCocone s IsFiltered.nonempty.some
    let m' : c.pt ⟶ (commAlgCoconeOfRingCocone s IsFiltered.nonempty.some).pt :=
      CommAlgCat.ofHom
      { __ := m.hom
        commutes' r := by
          change m.hom (algebraMap A c.pt r) =
            s.ι.app IsFiltered.nonempty.some
              (algebraMap A (F.obj IsFiltered.nonempty.some) r)
          have hh := ConcreteCategory.congr_hom (hm IsFiltered.nonempty.some)
            (algebraMap A (F.obj IsFiltered.nonempty.some) r)
          calc
            m.hom (algebraMap A c.pt r) =
                m.hom ((c.ι.app IsFiltered.nonempty.some).hom
                  (algebraMap A (F.obj IsFiltered.nonempty.some) r)) :=
              congrArg m.hom ((c.ι.app IsFiltered.nonempty.some).hom.commutes r).symm
            _ = s.ι.app IsFiltered.nonempty.some
                  (algebraMap A (F.obj IsFiltered.nonempty.some) r) := by simpa using hh }
    have heq : m' = hc.desc (commAlgCoconeOfRingCocone s IsFiltered.nonempty.some) :=
      hc.uniq _ m' fun k ↦ (forget₂ (CommAlgCat.{a} A) CommRingCat.{a}).map_injective (hm k)
    have hm' : (forget₂ (CommAlgCat.{a} A) CommRingCat.{a}).map m' = m := by ext x; rfl
    exact hm'.symm.trans (congrArg _ heq)

/-- The forgetful functor from commutative `A`-algebras to commutative rings preserves filtered
colimits, with no size relation between the index category and the algebras. -/
instance forget₂CommRingCat_preservesFilteredColimits {A : Type u} [CommRing A] :
    PreservesFilteredColimitsOfSize.{w, v} (forget₂ (CommAlgCat.{a} A) CommRingCat.{a}) where
  preserves_filtered_colimits _ _ _ := ⟨fun {_} ↦ ⟨fun hc ↦ ⟨isColimitForgetToCommRing hc⟩⟩⟩

/-- The forgetful functor from commutative `A`-algebras to types preserves the filtered colimits
indexed by a category no larger than the algebras. -/
instance forget_preservesFilteredColimitsOfSize {A : Type u} [CommRing A]
    [UnivLE.{v, a}] [UnivLE.{w, a}] :
    PreservesFilteredColimitsOfSize.{w, v} (forget (CommAlgCat.{a} A)) := by
  have h : PreservesFilteredColimitsOfSize.{a, a} (forget (CommAlgCat.{a} A)) := by
    rw [← HasForget₂.forget_comp (C := CommAlgCat.{a} A) (D := CommRingCat.{a})]
    infer_instance
  exact preservesFilteredColimitsOfSize_of_univLE.{a, a, w, v} (forget (CommAlgCat.{a} A))

end DCAG.CommAlgCat
