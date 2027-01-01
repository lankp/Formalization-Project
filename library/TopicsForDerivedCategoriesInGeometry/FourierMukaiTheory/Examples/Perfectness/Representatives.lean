/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.BaseSpace.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
import TopicsForDerivedCategoriesInGeometry.Perfectness.NonVacuity

/-!
# Pushforward and pullback along points: the spectrum of a field

Let `i : Spec k ⟶ X` represent a point of a quasi-separated algebraic space.  Then `Ri_*` preserves
`D^b_qc` ([GL26, Lemma 3.1]), and `Li^*E` is bounded if `E ⊗^L Ri_*𝒪` is ([GL26, Lemma 3.3]).  The
hypotheses hold for the spectrum of a field, and those of the second statement for the zero object.

## Main results

* `DCAG.Examples.dbqc_push_representative_nonVacuity`: non-vacuity of `dbqc_push_representative`.
* `DCAG.Examples.dbqc_pull_representative_of_dbqc_tensorObj_push_nonVacuity`: non-vacuity of
  `dbqc_pull_representative_of_dbqc_tensorObj_push`.

## References

* [GL26] Lemmas 3.1 and 3.3.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
  Opposite
open scoped ZeroObject
open DCAG.Perfectness
open DCAG.AlgebraicSpace DCAG.RelativelyQuasiPerfect

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 3.1, non-vacuity**: over the spectrum of a field `k`, the base space is quasi-compact
and quasi-separated, it has a representative, and `0 ∈ D^b_qc(Spec k)`; so all hypotheses of
`dbqc_push_representative` hold at once. -/
theorem dbqc_push_representative_nonVacuity (k : Type u) [Field k] (B : BigFppfSite.{u})
    (hk : B.Contains (Spec (.of k)))
    :
    IsQuasiCompactSpace B _ hk (AlgebraicSpace.baseSpace B _ hk).1 ∧
      IsQuasiSeparatedSpace (AlgebraicSpace.baseSpace B _ hk) ∧
      Nonempty (Representative (AlgebraicSpace.baseSpace B _ hk)) ∧
      ∀ x : Representative (AlgebraicSpace.baseSpace B _ hk), Dbqc x.space 0 :=
  ⟨baseSpace_qcqs.1, baseSpace_qcqs.2, ⟨baseRepresentative k B hk⟩,
    fun _ ↦ dbqc_of_isZero (isZero_zero _)⟩

/-- **Lemma 3.3, non-vacuity**: for every representative `x` of a point of `X`, the zero object
satisfies the hypotheses of `dbqc_pull_representative_of_dbqc_tensorObj_push` (`0 ∈ D_qc(X)` and
`0 ⊗^L Ri_*𝒪 ∈ D^b_qc(X)`). -/
theorem dbqc_pull_representative_of_dbqc_tensorObj_push_nonVacuity {X : AlgebraicSpaces B S hS} (x :
    Representative X) :
    Dqc X 0 ∧ Dbqc X (tensorObj 0 ((push x.hom).obj (structureDerived x.space))) :=
  ⟨dqc_of_isZero (isZero_zero _), dbqc_of_isZero (isZero_tensorObj_left (isZero_zero _) _)⟩

end DCAG.Examples
