/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Injectives/Sheaf/AbelianSheavesOnSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.Topology.Sheaves.Sheaf

/-!
# Injective abelian sheaves on a topological space

## Main results

* `DCAG.Injectives.abelianSheaf_enoughInjectives`: the category of abelian sheaves on a topological
  space has enough injectives.

## References

* [Stacks Project, Tag 01DG](https://stacks.math.columbia.edu/tag/01DG)
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open scoped ZeroObject

universe u v

namespace DCAG.Injectives

/-- The category of abelian sheaves on a topological space has enough injectives. -/
@[stacks 01DG "enough injectives"]
instance abelianSheaf_enoughInjectives (X : TopCat.{u}) :
    EnoughInjectives (TopCat.Sheaf AddCommGrpCat.{max u v} X) := by
  let : Limits.PreservesLimits (forget AddCommGrpCat.{max u v}) :=
    AddCommGrpCat.forget_preservesLimits
  let : ∀ U : Opens X, Small.{u} ((Opens.grothendieckTopology X).Cover U)ᵒᵖ :=
    fun _ ↦ inferInstance
  let J := Opens.grothendieckTopology X
  let : HasSheafify J AddCommGrpCat.{max u v} :=
    hasSheafifyEssentiallySmallSite J AddCommGrpCat
  let : Abelian (TopCat.Sheaf AddCommGrpCat.{max u v} X) := sheafIsAbelian
  exact @IsGrothendieckAbelian.enoughInjectives.{max u v, max u v, max (u + 1) (v + 1)}
    _ _ _ (Sheaf.isGrothendieckAbelian_of_essentiallySmall J AddCommGrpCat)

end DCAG.Injectives
