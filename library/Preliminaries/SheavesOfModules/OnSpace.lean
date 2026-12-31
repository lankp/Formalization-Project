/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LocallyFiniteFreeSummand/OnSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Defs
public import Preliminaries.SheavesOfModules.LocallyFree

/-!
# Finite locally free modules are locally summands of finite free ones

## Main results

* `DCAG.SheafOfModules.OnSpace.isLocallyFiniteFreeSummand_of_isFiniteLocallyFree`: a finite locally
  free sheaf of modules on a ringed space is locally a direct summand of a finite free one.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace DCAG.SheafOfModules.OnSpace

variable (X : AlgebraicGeometry.RingedSpace.{u, u})

/-- A finite locally free sheaf of modules is locally a direct summand of a finite free one. -/
theorem isLocallyFiniteFreeSummand_of_isFiniteLocallyFree
    (E : SheafOfModules.{u} (structureSheafRing X))
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} E] :
    IsLocallyFiniteFreeSummand X E := by
  classical
  obtain ⟨q, hq, hqfin⟩ :=
    AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.exists_isFiniteLocallyFreeData (M := E)
  let _ : q.IsLocallyFreeData := hq
  let _ : q.IsFiniteType := hqfin
  intro x
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp
    ((Opens.coversTop_iff X.carrier q.X).mp q.coversTop ▸ Opens.mem_top x)
  let U : TopologicalSpace.Opens X.carrier := q.X i
  let G := q.generators i
  let _ : IsIso G.π := hq.isIso i
  let _ : G.IsFiniteType := hqfin.isFiniteType i
  let _ : Fintype G.I := Fintype.ofFinite G.I
  let n : ℕ := Fintype.card G.I
  let e : G.I ≃ ULift.{u} (Fin n) := (Fintype.equivFin G.I).trans Equiv.ulift.symm
  let eFree : SheafOfModules.free (R := (structureSheafRing X).over U) G.I ≅
      SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n)) :=
    (SheafOfModules.freeFunctor (R := (structureSheafRing X).over U)).mapIso (Equiv.toIso e)
  let eStart : SheafOfModules.free (R := (structureSheafRing X).over U) G.I ≅ E.over U :=
    asIso G.π
  let eTot : E.over U ≅
      SheafOfModules.free (R := (structureSheafRing X).over U) (ULift.{u} (Fin n)) :=
    eStart.symm.trans eFree
  exact ⟨U, hi, n, ⟨⟨eTot.hom, eTot.inv, eTot.hom_inv_id⟩⟩⟩

end DCAG.SheafOfModules.OnSpace
