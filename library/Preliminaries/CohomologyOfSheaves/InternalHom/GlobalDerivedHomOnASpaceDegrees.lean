/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/GlobalDerivedHomOnASpaceDegrees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.GlobalDerivedHomOnASpace
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens

/-!
# The cohomology of the global derived Hom

## Main definitions

* `DCAG.SheafOfModules.globalDerivedHomHomologyEquiv`: for objects `K` and `L` of the derived
  category of a ringed space, the isomorphism `H^p(RHom_X(K, L)) ≅ Hom(K, L[p])`.

## References

* [Stacks Project, Tag 0B6A](https://stacks.math.columbia.edu/tag/0B6A)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology.SiteModules
open scoped DCAG.Topology.SheafTensorAdditiveOnOpens

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- For objects `K`, `L` of `D(O_X)` and an integer `p`, the group `H^p(RHom_X(K, L))` is
`Ext^p(K, L) = Hom(K, L[p])`. -/
@[stacks 0B6A "the cohomology"]
def globalDerivedHomHomologyEquiv (K L : DerivedCategory (StructureSheafModules Rc)) (p : ℤ) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} p).obj
        ((RingedSite.underlyingDerivedGroup (ringedSite Rc)).obj
          (((globalDerivedHom Rc).obj (op K)).obj L)) : Type u) ≃+ (K ⟶ L⟦p⟧) :=
  RingedSite.globalDerivedHomModulesDegreeEquiv (ringedSite Rc) K L p

end DCAG.SheafOfModules

end
