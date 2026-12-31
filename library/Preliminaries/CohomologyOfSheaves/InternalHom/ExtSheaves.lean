/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/ExtSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.FilteredComplexSpectralSequence.HypercohomologySpectralSequence
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphism
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Ext sheaves on a ringed space

Let `K` and `L` be objects of the derived category of a ringed space `(X, O_X)`. The Ext sheaves are
the cohomology sheaves `Ext^n(K, L) = H^n(RSheafHom(K, L))`. They are the sheafifications of the
presheaves `U ↦ H^n(U, RSheafHom(K, L))`.

## Main definitions

* `DCAG.SheafOfModules.derivedSheafExt`: the Ext sheaves.

## References

* [Stacks Project, Tag 0BQP](https://stacks.math.columbia.edu/tag/0BQP)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 0BKM](https://stacks.math.columbia.edu/tag/0BKM)
* [Stacks Project, Tag 0BKJ](https://stacks.math.columbia.edu/tag/0BKJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)
  [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The sheaves of modules on a ringed space form a Grothendieck abelian category. -/
local instance isGrothendieckAbelian_structureSheafModules :
    IsGrothendieckAbelian.{u} (StructureSheafModules Rc) :=
  _root_.SheafOfModules.isGrothendieckAbelianU.{u, u, u} (structureSheaf Rc)

/-! ### The Ext sheaves -/

/-- The Ext sheaf `Ext^n(K, L)`, the cohomology sheaf of degree `n` of `RSheafHom(K, L)`. It is
reducible since it only abbreviates a cohomology sheaf. See also [SGA 4, Expose V, 6.0]. -/
@[stacks 0BQP, ega "0 12.3.1" "more general"]
abbrev derivedSheafExt (K L : DerivedCategory (StructureSheafModules Rc)) (n : ℤ) :
    StructureSheafModules Rc :=
  (DerivedCategory.homologyFunctor (StructureSheafModules Rc) n).obj
    (((derivedSheafHom Rc).obj (op K)).obj L)

end DCAG.SheafOfModules

end
