/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/FlasqueSoft.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Sheaves.Flasque
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CompactSubset.SubsetSectionsOfCoeff
public import Preliminaries.DerivedCategories.DerivedCategory.AcyclicObjects
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.Limits.DescendOpens
public import Preliminaries.SheavesOnSpaces.Limits.PullbackSections
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.Topology.Spectral.ConstructibleProfinite
public import Preliminaries.Topology.Spectral.QuasiCompactOpenInter

/-!
# Injective abelian sheaves are flasque

## Main results

* `DCAG.Topology.isFlasque_of_injective`: an injective sheaf of abelian groups is flasque.

## References

* [Stacks Project, Tag 01EA](https://stacks.math.columbia.edu/tag/01EA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open scoped AlgebraicGeometry

namespace DCAG.Topology

universe w w' v u

noncomputable section

variable {X : TopCat.{u}}

/-- An injective sheaf of abelian groups is flasque ([Stacks, Tag 01EA]). See also
[SGA 4, Expose V, 4.6]. -/
theorem isFlasque_of_injective (F : X.Sheaf AddCommGrpCat.{v}) [Injective F] :
    TopCat.Sheaf.IsFlasque F :=
  ⟨fun {_ _} i ↦ (AddCommGrpCat.epi_iff_surjective _).2
    (DCAG.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective
      F (leOfHom i.unop))⟩

end

end DCAG.Topology

end
