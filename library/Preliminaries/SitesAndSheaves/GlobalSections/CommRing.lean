/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/CommRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.Grp.AB
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The ring of global regular functions on a ringed site is commutative

## Main definitions

* `AlgebraicGeometry.RingedSite.globalSectionsCommRing`: the commutative ring structure on the
  global sections of the structure sheaf.

## Implementation notes

The structure is a definition, not an instance, since a second path to the ring structure of
`RingCat.sectionsSubring` would compete with the one used by the categories of modules. It extends
that ring structure.

## References

* [Stacks Project, Tag 03AD](https://stacks.math.columbia.edu/tag/03AD)
* [Stacks Project, Tag 071H](https://stacks.math.columbia.edu/tag/071H)
-/

@[expose] public section

open CategoryTheory
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u v w

namespace AlgebraicGeometry.RingedSite

/-- The ring of global regular functions of a ringed site is commutative. -/
@[instance_reducible]
noncomputable def globalSectionsCommRing (X : RingedSite.{u, v, w}) :
    CommRing ↥(RingCat.sectionsSubring (ringSheaf X.O).obj) :=
  letI inst : Ring ↥(RingCat.sectionsSubring (ringSheaf X.O).obj) := inferInstance
  { inst with
    mul_comm := fun a b ↦ Subtype.ext (funext fun U ↦
      mul_comm (G := ToType (X.O.obj.obj U)) (a.1 U) (b.1 U)) }

end AlgebraicGeometry.RingedSite
