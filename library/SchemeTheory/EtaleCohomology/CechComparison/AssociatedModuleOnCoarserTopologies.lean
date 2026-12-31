/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/CechComparison/
AssociatedModuleOnCoarserTopologies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import SchemeTheory.Descent.QuasiCoherent.Zariski
public import SchemeTheory.Descent.Topologies.AssociatedModuleOnSite
public import SchemeTheory.EtaleCohomology.FpqcTopology.QuasicoherentFpqcSheaf
import SchemeTheory.ProEtaleCohomology.Spaces.ProetaleComparison

/-!
# The sheaf of a quasi-coherent module for topologies coarser than the fpqc topology

## References

* [Stacks Project, Tag 03OG](https://stacks.math.columbia.edu/tag/03OG)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace DCAG.EtaleCohomology

variable (S : Scheme.{u}) (F : S.Modules) [F.IsQuasicoherent]

/-- For a quasi-coherent `𝒪_S`-module `F`, the presheaf `(f : T ⟶ S) ↦ Γ(T, f^*F)` is a sheaf for
every topology that is coarser than the fpqc topology. -/
theorem isSheaf_associatedPresheaf_of_le {J : GrothendieckTopology Scheme.{u}}
    (hJ : J ≤ Scheme.fpqcTopology.{u}) :
    Presheaf.IsSheaf (J.over S) (DCAG.Sites.associatedPresheaf S F (𝟭 (Over S))) :=
  (isSheaf_fpqcAssociatedPresheafOfModules S F).of_le (GrothendieckTopology.over_mono hJ S)

end DCAG.EtaleCohomology
