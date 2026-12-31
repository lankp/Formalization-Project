/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic

/-!
# Tensor powers of a coherent sheaf of modules

## Main results

* `DCAG.SheafOfModules.isCoherent_tensorPower_succ`, `DCAG.SheafOfModules.isCoherent_tensorPower`:
  the tensor powers of positive degree of a coherent sheaf of modules on a ringed space are
  coherent, for `SheafOfModules.tensorPower` and for the pieces of a tensor algebra.

## References

* [Stacks Project, Tag 01CE](https://stacks.math.columbia.edu/tag/01CE)
* [Stacks Project, Tag 01CK](https://stacks.math.columbia.edu/tag/01CK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf AlgebraicGeometry
  TopologicalSpace

universe u

namespace DCAG.SheafOfModules

variable {X : AlgebraicGeometry.RingedSpace.{u, u}}
  (F : _root_.SheafOfModules.{u} (structureSheafRing X))

/-- The tensor powers of positive degree of a coherent sheaf of modules on a ringed space are
coherent. -/
theorem isCoherent_tensorPower_succ [_root_.SheafOfModules.IsCoherent F] (m : ℕ) :
    _root_.SheafOfModules.IsCoherent
      (_root_.SheafOfModules.tensorPower (Opens.grothendieckTopology X.carrier)
        (Osharp := X.sheaf) F (m + 1)) := by
  induction m with
  | zero => assumption
  | succ k ih =>
    have hF : _root_.SheafOfModules.IsCoherent
        (R := structureSheafRing X) F := by
      assumption
    have hT : _root_.SheafOfModules.IsCoherent
        (R := structureSheafRing X)
        (_root_.SheafOfModules.tensorPower (Opens.grothendieckTopology X.carrier)
          (Osharp := X.sheaf) F (k + 1)) := ih
    exact AlgebraicGeometry.SheafOfModules.tensorSheaf_isCoherent X F
      (_root_.SheafOfModules.tensorPower (Opens.grothendieckTopology X.carrier)
        (Osharp := X.sheaf) F (k + 1))

/-- The pieces of positive degree of the tensor algebra of a coherent sheaf of modules on a ringed
space are coherent. -/
@[stacks 01CK "tensor powers of a coherent module, in positive degree"]
theorem isCoherent_tensorPower [_root_.SheafOfModules.IsCoherent F]
    (A : _root_.SheafOfModules.TensorExteriorSymmetricAlgebras
      (Opens.grothendieckTopology X.carrier) F) (n : ℕ) (hn : 0 < n) :
    _root_.SheafOfModules.IsCoherent (A.tensor.piece (n : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by lia⟩
  exact (coherentModules (structureSheafRing X)).prop_of_iso
    (A.tensorPieceIso (m + 1)).symm (isCoherent_tensorPower_succ F m)

end DCAG.SheafOfModules

end
