/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LargeModuleUniverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Generator
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Spaces
public import Mathlib.Topology.Sheaves.Sheaf
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Sheafification of abelian groups in a larger universe

## References

* [Stacks Project, Tag 0DWR](https://stacks.math.columbia.edu/tag/0DWR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe w v u v₁ u₁

namespace DCAG.LargeModuleUniverse

/-- Presheaves on a space in universe `u` of abelian groups in a universe above `u` have a
sheafification. -/
instance hasSheafify (Y : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{max u v} := by
  have : PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{max u v}) :=
    preservesFilteredColimitsOfSize_shrink.{u, v, u, v} _
  infer_instance

/-- For abelian groups in a universe above that of the space, the morphisms that become isomorphisms
after sheafification are the locally bijective ones. -/
instance wEqualsLocallyBijective (Y : TopCat.{u}) :
    (Opens.grothendieckTopology Y).WEqualsLocallyBijective AddCommGrpCat.{max u v} := by
  have hsm : EssentiallySmall.{max u v} (Opens Y) := inferInstance
  have h : ((equivSmallModel.{max u v} (Opens Y)).inverse.inducedTopology
      (Opens.grothendieckTopology Y)).WEqualsLocallyBijective AddCommGrpCat.{max u v} :=
    inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall _

end DCAG.LargeModuleUniverse
