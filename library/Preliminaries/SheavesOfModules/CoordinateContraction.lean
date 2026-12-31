/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Koszul/Sheaf/CoordinateContraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerStalk
public import Preliminaries.ModulesOnSites.Sheaf.FreePowerSheafify
public import Preliminaries.SheavesOfModules.Differential
public import Preliminaries.SheavesOfModules.FreeBasis

/-!
# The coordinates of a finite free sheaf of modules

## Main definitions

* `DCAG.SheafOfModules.coordExteriorFunctional`: the `j`-th coordinate of the sections of a finite
  free sheaf of modules, as a linear form.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Sheaf Opposite PresheafOfModules

universe v u w

namespace DCAG.SheafOfModules

open SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  {Osharp : Sheaf J CommRingCat.{w}}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {ι : Type w} [DecidableEq ι] [Finite ι]

/-- The `j`-th coordinate of the sections of a finite free sheaf of modules, as a linear form. -/
def coordExteriorFunctional (j : ι) :
    ExteriorFunctional.{v, u, w, w}
      (_root_.SheafOfModules.free (R := toRingCat J Osharp) ι).val where
  dual V := (freeCoordBasis (toRingCat J Osharp).property V).coord j
  naturality {V W} f m :=
    (Module.Basis.repr_map_of_map_basis
      (freeCoordBasis (toRingCat J Osharp).property V)
      (freeCoordBasis (toRingCat J Osharp).property W)
      ((_root_.SheafOfModules.free (R := toRingCat J Osharp) ι).val.restrictₛₗ f)
      (fun i ↦ freeCoordBasis_map (toRingCat J Osharp).property f i) m j).symm

/-- The form `coordExteriorFunctional j` sends a section to its `j`-th coordinate in the basis
`DCAG.SheafOfModules.freeCoordBasis`. -/
theorem coordExteriorFunctional_dual_apply (j : ι) (V : Cᵒᵖ)
    (m : ((_root_.SheafOfModules.free (R := toRingCat J Osharp) ι).val.obj V : Type w)) :
    (coordExteriorFunctional (Osharp := Osharp) j).dual V m =
      (freeCoordBasis (toRingCat J Osharp).property V).repr m j :=
  rfl

end DCAG.SheafOfModules

end
