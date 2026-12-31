/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelationSize.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Schemes.Points.FieldValued
public import SchemeTheory.GroupoidSchemes.Relations.PreRelations
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# A big fppf site contains the scheme of a relation on one of its objects

A big fppf site contains the source of every monomorphism to one of its schemes, and the fibre
products of its schemes.  Hence it contains `R` for every relation `R ⟶ U ×_S U` on one of its
schemes `U`.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_of_mono`
* `AlgebraicGeometry.BigFppfSite.contains_prod_left`
* `DCAG.Groupoids.contains_left_of_mono`

## References

* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

namespace BigFppfSite

/-- A big fppf site contains the source of a monomorphism to one of its schemes ([Stacks, Tag
000R]). -/
theorem contains_of_mono (B : BigFppfSite.{u}) {X Y : Scheme.{u}} (f : X ⟶ Y) [Mono f]
    (hY : B.Contains Y) : B.Contains X :=
  Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit f hY

/-- A big fppf site contains `U ×_S V` if it contains `U` and `V`. -/
theorem contains_prod_left (B : BigFppfSite.{u}) {S : Scheme.{u}} (U V : Over S)
    (hU : B.Contains U.left) (hV : B.Contains V.left) :
    B.Contains (U ⨯ V : Over S).left := by
  have h : IsPullback (prod.fst (X := U) (Y := V)).left (prod.snd (X := U) (Y := V)).left
      U.hom V.hom :=
    Over.isPullback_of_binaryFan_isLimit
      (BinaryFan.mk (prod.fst (X := U) (Y := V)) prod.snd) (prodIsProd U V)
  exact (Scheme.size_congr h.isoPullback).trans_lt (Scheme.size_pullback_lt _ _ hU hV)

end BigFppfSite

end AlgebraicGeometry

namespace DCAG.Groupoids

variable {S : Scheme.{u}}

/-- A big fppf site contains `R` if `R ⟶ U ×_S U` is a monomorphism and the site contains `U`. -/
theorem contains_left_of_mono (B : BigFppfSite.{u}) {R U : Over S} (j : PreRelation R U)
    [Mono j] (hU : B.Contains U.left) : B.Contains R.left :=
  B.contains_of_mono j.left (B.contains_prod_left U U hU hU)

/-- A big fppf site contains `R` if `R ⟶ U ×_S U` is an étale equivalence relation and the site
contains `U`. -/
theorem contains_left_of_isEtaleEquivalenceRelation (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) (U : BigFppfOver B S hS) {R : Over S}
    (j : PreRelation R ((Over.post B.inclusion).obj U)) [IsEtaleEquivalenceRelation j] :
    B.Contains R.left :=
  have : Mono j :=
    ((isEquivalenceRelation_iff_mono_and_isPreEquivalenceRelation j).mp inferInstance).1
  contains_left_of_mono B j U.left.2

end DCAG.Groupoids
