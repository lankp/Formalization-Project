/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Coherence.EtaleLocal
import FourierMukai.BaseChange.Properness.PreservesPerfect
import FourierMukai.Duality.ProperShriek
import FourierMukai.Reflexivity.QcBridge
import FourierMukai.RelativelyQuasiPerfect.Bounded
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentStructureSheaf

/-!
# Objects with bounded below coherent cohomology

Two facts about `D^+_coh(X)` (`Coherence.DplusCoh`) on an algebraic space `X`, used for GL26
Lemma 8.5 (`lem:involution_for_f_perfect`) and Proposition 9.3.

## Main results

* `dplusCoh_of_iso`: `D^+_coh(X)` is closed under isomorphism.
* `structureQcObj_mem_dplusCoh`: `𝒪_X[0] ∈ D^+_coh(X)` for `X` Noetherian (AxiomMath's
  `isCoherent_structureSheaf`, Stacks 07UB).

## References

* [GL26]; Stacks Project, Tag 07UB.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace RelativeFM.Spaces.Reflexive

open RelativeFM.Spaces RelativeFM.Spaces.Statements RelativeFM.Spaces.Duality
  RelativeFM.Spaces.Coherence

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- `D^+_coh(X)` is closed under isomorphism. -/
theorem dplusCoh_of_iso {X : AlgebraicSpaces B S hS} {E F : D B S hS X} (e : E ≅ F)
    (h : DplusCoh X E) : DplusCoh X F := by
  obtain ⟨⟨a, ha⟩, hc⟩ := h
  refine ⟨⟨a, fun i hi => (ha i hi).of_iso ((DerivedCategory.homologyFunctor _ i).mapIso e.symm)⟩,
    fun n => ⟨SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((DerivedCategory.homologyFunctor _ n).mapIso e) (hc n).1,
      Stacks.SheafOfModules.isCoherentOnSite_of_iso ((DerivedCategory.homologyFunctor _ n).mapIso e)
        (hc n).2⟩⟩

/-- `𝒪_X[0]` lies in `D^+_coh(X)` on a Noetherian algebraic space (AxiomMath's
`isCoherent_structureSheaf`, Stacks 07UB, for `H⁰`; the other cohomology sheaves vanish). -/
theorem structureQcObj_mem_dplusCoh (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace hZ X) :
    DplusCoh X (QuasiPerfectRest.structureQcObj X).obj := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} => IsLocallyNoetherian V)) :=
    ⟨hX.2.2⟩
  refine ⟨⟨0, fun n hn => DerivedCategory.isZero_of_isGE _ 0 n hn
    (hX := DerivedCategory.instIsGEObjSingleFunctor _ _)⟩,
    fun n => ⟨(QuasiPerfectRest.structureQcObj X).property n, ?_⟩⟩
  by_cases hn : n = 0
  · subst hn
    exact Stacks.SheafOfModules.isCoherentOnSite_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
      (isCoherent_structureSheaf B S hS X.1 X.2).toIsCoherentOnSite
  · rcases lt_or_gt_of_ne hn with h | h
    · exact Stacks.SheafOfModules.isCoherentOnSite_zero (DerivedCategory.isZero_of_isGE _ 0 n h
        (hX := DerivedCategory.instIsGEObjSingleFunctor _ _))
    · exact Stacks.SheafOfModules.isCoherentOnSite_zero (DerivedCategory.isZero_of_isLE _ 0 n h
        (hX := DerivedCategory.instIsLEObjSingleFunctor _ _))

end RelativeFM.Spaces.Reflexive
