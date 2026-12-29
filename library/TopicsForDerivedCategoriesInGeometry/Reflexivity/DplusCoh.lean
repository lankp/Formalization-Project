/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStructureSheaf
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherence.EtaleLocal
public import TopicsForDerivedCategoriesInGeometry.Duality.ProperShriek
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.QcBridge
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded

/-!
# Objects with bounded below coherent cohomology

Two facts about `D^+_coh(X)` (`AlgebraicSpace.DplusCoh`) on an algebraic space `X`, used for GL26
Lemma 8.5 (`lem:involution_for_f_perfect`) and Proposition 9.3.

## Main results

* `dplusCoh_of_iso`: `D^+_coh(X)` is closed under isomorphism.
* `structureQcObj_mem_dplusCoh`: `𝒪_X[0] ∈ D^+_coh(X)` for `X` Noetherian (AxiomMath's
  `isCoherent_structureSheaf`, Stacks 07UB).

## References

* [GL26]; Stacks Project, Tag 07UB.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Reflexivity

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D^+_coh(X)` is closed under isomorphism. -/
theorem dplusCoh_of_iso {X : AlgebraicSpaces B S hS} {E F : D B S hS X} (e : E ≅ F)
    (h : DplusCoh X E) : DplusCoh X F := by
  obtain ⟨⟨a, ha⟩, hc⟩ := h
  refine ⟨⟨a, fun i hi ↦ (ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩,
    fun n ↦ coh_iff.2 ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (coh_iff.1 (hc n)).1,
      DCAG.SheafOfModules.isCoherentOnSite_of_iso ((DerivedCategory.homologyFunctor _ n).mapIso e)
        (coh_iff.1 (hc n)).2⟩⟩

/-- `𝒪_X[0]` lies in `D^+_coh(X)` on a Noetherian algebraic space (AxiomMath's
`isCoherent_structureSheaf`, Stacks 07UB, for `H⁰`; the other cohomology sheaves vanish). -/
theorem structureQcObj_mem_dplusCoh
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) :
    DplusCoh X (IntegralTransform.structureQcObj X).obj := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :=
    ⟨hX.2.2⟩
  refine ⟨⟨0, fun n hn ↦ DerivedCategory.isZero_of_isGE _ 0 n hn
    (hX := DerivedCategory.instIsGEObjSingleFunctor _ _)⟩,
    fun n ↦ coh_iff.2 ⟨(IntegralTransform.structureQcObj X).property n, ?_⟩⟩
  by_cases hn : n = 0
  · subst hn
    exact DCAG.SheafOfModules.isCoherentOnSite_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
      (isCoherent_structureSheaf B S hS X.1 X.2).toIsCoherentOnSite
  · rcases lt_or_gt_of_ne hn with h | h
    · exact DCAG.SheafOfModules.isCoherentOnSite_zero (DerivedCategory.isZero_of_isGE _ 0 n h
        (hX := DerivedCategory.instIsGEObjSingleFunctor _ _))
    · exact DCAG.SheafOfModules.isCoherentOnSite_zero (DerivedCategory.isZero_of_isLE _ 0 n h
        (hX := DerivedCategory.instIsLEObjSingleFunctor _ _))

end DCAG.Reflexivity
