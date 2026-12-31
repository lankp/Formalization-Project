/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/KFlatPullbackCyclesInput.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the statement without an auxiliary
notion.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.CohomologyOnSites.KFlat.CyclesOfAnAcyclicKFlatComplex
public import Preliminaries.CohomologyOnSites.KFlat.KFlatComplexesDefinition
public import Preliminaries.ModulesOnSites.RingedTopos
public import Preliminaries.ModulesOnSites.Sheaf.FlatRetract
public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicKFlat
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# The cycles of an acyclic K-flat complex

## Main results

* `DCAG.SheafOfModules.KFlatCycles.isFlat_cycles_of_kFlat_of_acyclic`: the cycles of an acyclic
  K-flat complex of flat modules are flat.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe v u w

/-- The cycles of an acyclic K-flat complex of flat modules are flat. -/
theorem DCAG.SheafOfModules.KFlatCycles.isFlat_cycles_of_kFlat_of_acyclic
    {X : AlgebraicGeometry.RingedTopos.{v, u, w}} [HasSheafify X.J AddCommGrpCat.{w}]
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    {M : CochainComplex (_root_.SheafOfModules.{w} (ringSheaf X.O)) ℤ}
    (hK : DCAG.SheafOfModules.KFlat X.O M) (hM : M.Acyclic)
    (hflat : ∀ i : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (M.X i))
    (n : ℤ) :
    AlgebraicGeometry.SheafOfModules.IsFlat.{v, u, w, w} (O := X.O) (M.cycles n) :=
  FlatRetract.isFlat_of_iso X.O
    (IsLimit.conePointUniqueUpToIso (kernelIsKernel (M.d n (n + 1)))
      (M.cyclesIsKernel n (n + 1) (by simp)))
    (isFlat_kernel_d_of_kFlat_of_acyclic X.O M hK hM hflat n)

end
