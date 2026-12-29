/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Coherence
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.FlatDescent

/-!
# The right adjoint `𝟙^×` for the identity of an algebraic space

Guisado Villalgordo–Lank (GL26), **Lemma 5.3** (`lem:quasi-perfect_bounded`), claim (3)
(`isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj`,
`library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/Bounded.lean`) assumes that `Y`
is Noetherian and that `f^× 𝒪_X` has coherent cohomology.  This file proves the second hypothesis
for `f = 𝟙` on a Noetherian algebraic space; with `E = 0` all hypotheses hold at once
(`DCAG.Examples.isPseudoCoherent_sheafHomObj_upperTimes_structureQcObj_nonVacuity`).

## Main definitions

* `pushQcIdIso`: `R𝟙_* ≅ 𝟭` on `D_qc(X)`.
* `upperTimesIdIso`: `𝟙^× ≅ 𝟭` on `D_qc(X)`.

## Main results

* `upperTimes_id_structureSheaf_coh`: `𝟙^× 𝒪_X` has coherent cohomology on a Noetherian
  algebraic space `X`.

## Implementation notes

* `𝟙^× ≅ 𝟭` on `D_qc(X)`, by uniqueness of right adjoints from `R𝟙_* ≅ 𝟭`
  (`upperTimesIdIso`);
* so `𝟙^× 𝒪_X ≅ 𝒪_X[0]`, whose cohomology is `𝒪_X` in degree `0` and `0` elsewhere; `𝒪_X` is
  coherent on a locally Noetherian algebraic space (Stacks 07UB, AxiomMath's instance
  `isCoherent_structureSheaf`) (`upperTimes_id_structureSheaf_coh`).

## References

* GL26, Lemma 5.3 (`lem:quasi-perfect_bounded`).
* Stacks Project, tag 07UB.

## Tags

quasi-perfect, pseudo-coherent, upper cross functor, Noetherian algebraic space
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open ZeroObject DCAG.AlgebraicSpace DCAG.Duality DCAG.RelativelyPerfect
open DCAG.IntegralTransform (structureQcObj)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `R𝟙_* ≅ 𝟭` on `D_qc(X)` (`pullPushData.pushId`, restricted to the full subcategory). -/
def pushQcIdIso (X : AlgebraicSpaces B S hS) (hqc : IsQuasiCompact B S hS (𝟙 X : X ⟶ X).hom)
    (hqs : IsQuasiSeparated B S hS (𝟙 X : X ⟶ X).hom) :
    AlgebraicSpace.pushQc (𝟙 X) hqc hqs ≅ 𝟭 _ :=
  NatIso.ofComponents
    (fun E ↦ ObjectProperty.isoMk _ (((BaseChange.pullPushData B S hS).pushId X).app E.obj))
    (fun φ ↦ ObjectProperty.hom_ext _
      (((BaseChange.pullPushData B S hS).pushId X).hom.naturality φ.hom))

/-- **`𝟙^× ≅ 𝟭`** on `D_qc(X)`: uniqueness of right adjoints of `R𝟙_* ≅ 𝟭`. -/
def upperTimesIdIso (X : AlgebraicSpaces B S hS)
    (hf : IsQcqsHom (𝟙 X)) : upperTimes (𝟙 X) hf ≅ 𝟭 _ :=
  (upperTimesAdj (𝟙 X) hf).rightAdjointUniq
    (Adjunction.id.ofNatIsoLeft (pushQcIdIso X hf.qc hf.qs).symm)

/-- **`𝟙^× 𝒪_X` has coherent cohomology** on a Noetherian algebraic space `X`. -/
theorem upperTimes_id_structureSheaf_coh
    (X : AlgebraicSpaces B S hS) (hf : IsQcqsHom (𝟙 X))
    (hN : AlgebraicSpace.IsNoetherianSpace X) :
    DerivedCategoryB.derivedCategoryB (coh X)
      ((upperTimes (𝟙 X) hf).obj
        (structureQcObj X)).obj := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :=
    ⟨hN.2.2⟩
  let O := structureQcObj X
  let e : ((upperTimes (𝟙 X) hf).obj O).obj ≅ O.obj :=
    (AlgebraicSpace.Dqc X).ι.mapIso ((upperTimesIdIso X hf).app O)
  intro n
  refine coh_iff.2 ⟨((upperTimes (𝟙 X) hf).obj O).property n, ?_⟩
  have hc : SheafOfModules.IsCoherentOnSite
      ((DerivedCategory.homologyFunctor _ n).obj O.obj) := by
    by_cases hn : n = 0
    · subst hn
      have hU := (isCoherent_structureSheaf B S hS X.1 X.2).toIsCoherentOnSite
      exact DCAG.SheafOfModules.isCoherentOnSite_of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm hU
    · rcases lt_or_gt_of_ne hn with h | h
      · exact DCAG.SheafOfModules.isCoherentOnSite_zero (DerivedCategory.isZero_of_isGE _ 0 n h
          (hX := DerivedCategory.instIsGEObjSingleFunctor _ _))
      · exact DCAG.SheafOfModules.isCoherentOnSite_zero (DerivedCategory.isZero_of_isLE _ 0 n h
          (hX := DerivedCategory.instIsLEObjSingleFunctor _ _))
  exact DCAG.SheafOfModules.isCoherentOnSite_of_iso ((DerivedCategory.homologyFunctor _ n).mapIso
    e.symm) hc

end DCAG.RelativelyQuasiPerfect
