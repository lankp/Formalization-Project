/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/GlobalDerivedHomOnASpaceDegrees.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.InternalHom.GlobalDerivedHomOnASpace
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHomShift
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomology of the global derived hom on a ringed space, in every degree

Let `(X, O_X)` be a ringed space and let `K`, `L` be objects of `D(O_X)`. The global derived hom
`RHom_X(K, L) = RΓ(X, RSheafHom(K, L))` of `DCAG.SheafOfModules.globalDerivedHom` is an object
of `D(Γ(X, O_X))`, and by Stacks 08DK its cohomology is

`H^0(RHom_X(K, L)) = Hom_{D(O_X)}(K, L)`, `H^p(RHom_X(K, L)) = Ext^p_{D(O_X)}(K, L)`,

where `Ext^p_{D(O_X)}(K, L) = Hom_{D(O_X)}(K, L[p])`. This file states both identifications for
an arbitrary ringed space, with no hypothesis beyond the space and its structure sheaf.

## Main results

* `DCAG.SheafOfModules.globalDerivedHomHomologyEquiv`: `H^p(RHom_X(K, L)) = Hom(K, L[p])` for
  every integer `p`.

## Implementation notes

The statements of
`Preliminaries.CohomologyOfSheaves.InternalHom.GlobalDerivedHomOnASpace` carry, as instance
arguments, the existence of sheafification and the comparison of local bijectivity for abelian
sheaves on `Opens X`, the additivity of `- ⊗_{O_X} -` in each variable, and the existence of the
total tensor complexes. None of these is an assumption on the ringed space: the site `Opens X`
is essentially small, which gives the first two, and the last three are the instances
`DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive`,
`DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive` and
`DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor`, which instance search
cannot reach unaided because of a universe equation `max ?v u =?= u`, and which are therefore
opened as scoped instances here. So the statements below are unconditional.

The degree-`p` identification is the ringed-site statement
`AlgebraicGeometry.RingedSite.globalDerivedHomModulesDegreeEquiv` (Stacks 0B6E, proved by moving
the degree into the covariant variable of `RSheafHom`) at the ringed site of `(X, O_X)`; the
cohomology is read on the underlying complex of abelian groups, as Stacks 08DK states it.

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

/-- **The cohomology of the global derived hom of a ringed space in every degree**, with no
hypothesis: for every integer `p`, `H^p(RHom_X(K, L))`, read on its underlying complex of abelian
groups, is the group `Ext^p_{D(O_X)}(K, L) = Hom_{D(O_X)}(K, L[p])`. -/
@[stacks 0B6A "H^p(RHom_X(K, L)) = Ext^p_{D(O_X)}(K, L) = Hom_{D(O_X)}(K, L[p]) for every \
p ∈ ℤ, for an arbitrary ringed space"]
def globalDerivedHomHomologyEquiv (K L : DerivedCategory (StructureSheafModules Rc)) (p : ℤ) :
    ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} p).obj
        ((RingedSite.underlyingDerivedGroup (ringedSite Rc)).obj
          (((globalDerivedHom Rc).obj (op K)).obj L)) : Type u) ≃+ (K ⟶ L⟦p⟧) :=
  RingedSite.globalDerivedHomModulesDegreeEquiv (ringedSite Rc) K L p

end DCAG.SheafOfModules

end
