/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechToCohomology/AffineCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen

/-!
# Module-valued and abelian-group-valued cohomology of a sheaf of modules vanish together

The higher derived functors of `SheafOfModules.evaluation`, with values in modules over the ring of
sections, vanish exactly when the groups `Hgroup` do.  So a criterion for the vanishing of `Hgroup`
gives the acyclicity that `DCAG.Cohomology.CechAcyclic.isIso_cechCohomologyToCohomology_app` asks of
the finite intersections of a covering.

## Main results

* `isZero_rightDerived_evaluation_iff_isZero_Hgroup`

## References

* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
universe u

namespace DCAG.Cohomology.CechAcyclic

variable {X : Type u} [TopologicalSpace X]
  (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [EnoughInjectives (SheafOfModules.{u} O)]

/-- **Module-valued and abelian-group-valued cohomology vanish together.** The right derived
functors of `SheafOfModules.evaluation` over `V`, with values in modules over `O(V)`, vanish at `F`
exactly when the right derived functors `Hgroup` of the underlying abelian-group-valued sections do.
-/
theorem isZero_rightDerived_evaluation_iff_isZero_Hgroup (V : Opens X) (n : ℕ)
    (F : SheafOfModules.{u} O) :
    IsZero (((SheafOfModules.evaluation.{u} O (op V)).rightDerived n).obj F) ↔
      IsZero (Hgroup O V n F) := by
  constructor
  · exact fun h ↦ IsZero.of_iso
      (Functor.map_isZero (forget₂ (ModuleCat.{u} (O.obj.obj (op V))) AddCommGrpCat.{u}) h)
      ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso O V n).app F).symm
  · intro h
    have hforget : IsZero ((forget₂ (ModuleCat.{u} (O.obj.obj (op V))) AddCommGrpCat.{u}).obj
        (((SheafOfModules.evaluation.{u} O (op V)).rightDerived n).obj F)) :=
      h.of_iso ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso O V n).app F)
    exact (IsZero.iff_id_eq_zero _).2 (Functor.map_injective
      (forget₂ (ModuleCat.{u} (O.obj.obj (op V))) AddCommGrpCat.{u}) (hforget.eq_of_tgt _ _))

end DCAG.Cohomology.CechAcyclic

end
