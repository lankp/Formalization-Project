/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/GlobalDerivedHomOnASpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplexQuasiIso
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalDerivedHom
import Preliminaries.Tags.StacksAttribute

/-!
# The global derived hom on a ringed space

Let `(X, O_X)` be a ringed space and let `K`, `L` be objects of the derived category `D(O_X)`.
Taking derived global sections of the derived internal Hom gives the *global derived hom*

`RHom_X(K, L) = RΓ(X, RSheafHom(K, L))`,

an object of the derived category `D(Γ(X, O_X))` of modules over the ring of global sections of the
structure sheaf, whose degree-zero cohomology is the group of morphisms `K ⟶ L` in `D(O_X)`.

## Main definitions

* `DCAG.SheafOfModules.globalDerivedHom`: the bifunctor `RHom_X(-, -)` valued in `D(Γ(X, O_X))`.

## References

* [Stacks Project, Tag 0B6A](https://stacks.math.columbia.edu/tag/0B6A)
* [Stacks Project, Tag 0B6E](https://stacks.math.columbia.edu/tag/0B6E)
* [Stacks Project, Tag 08DK](https://stacks.math.columbia.edu/tag/08DK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.Cohomology.SiteModules

namespace DCAG.SheafOfModules

universe u

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} (Rc : TopCat.Sheaf CommRingCat.{u} X)

/-- The global derived hom `RHom_X(K, L) = RΓ(X, RSheafHom(K, L))` of a ringed space: the derived
internal Hom of two objects of `D(O_X)`, followed by derived global sections valued in modules over
the ring `Γ(X, O_X)` of global sections of the structure sheaf. -/
@[stacks 0B6A "the global derived hom RHom_X(K, L) = RΓ(X, RSheafHom(K, L)) in D(Γ(X, O_X)) \
of a ringed space"]
def globalDerivedHom :
    (DerivedCategory (StructureSheafModules Rc))ᵒᵖ ⥤
      DerivedCategory (StructureSheafModules Rc) ⥤
        DerivedCategory (ModuleCat.{u} (GlobalSectionRing (structureSheaf Rc))) :=
  RingedSite.globalDerivedHomModules (ringedSite Rc)

end DCAG.SheafOfModules

end
