/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# The support of a sheaf of modules

## Main definitions

* `SheafOfModules.supp`: the set of points at which the stalk of a sheaf of modules is not zero.

## Main results

* `SheafOfModules.mem_supp_iff_nontrivial_stalk`: a point is in the support if and only if the stalk
  is nontrivial.
* `SheafOfModules.supp_eq_of_iso`: isomorphic modules on a scheme have the same support.

## References

* [Stacks Project, Tag 056J](https://stacks.math.columbia.edu/tag/056J)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace SheafOfModules

/-- The support of a sheaf of modules is the set of points at which its stalk has a nonzero element.
-/
noncomputable def supp {X : TopCat.{u}} {R : TopCat.Sheaf RingCat.{u} X}
    (F : SheafOfModules.{u} R) : Set X :=
  {x | ∃ a : (show TopCat.Presheaf Ab.{u} X from F.val.presheaf).stalk x, a ≠ 0}

/-- A point is in the support of a sheaf of modules if and only if the stalk is nontrivial. -/
@[stacks 056J "support_by_stalk"]
lemma mem_supp_iff_nontrivial_stalk {X : TopCat.{u}}
    {R : TopCat.Sheaf RingCat.{u} X} (F : SheafOfModules.{u} R) (x : X) :
    x ∈ supp F ↔
      Nontrivial ((show TopCat.Presheaf Ab.{u} X from F.val.presheaf).stalk x) :=
  (nontrivial_iff_exists_ne (0 : _)).symm

/-- Isomorphic modules on a scheme have the same support. -/
lemma supp_eq_of_iso {X : AlgebraicGeometry.Scheme.{u}} {M N : X.Modules} (e : M ≅ N) :
    supp M = supp N := by
  ext x
  refine ((mem_supp_iff_nontrivial_stalk M x).trans ?_).trans
    (mem_supp_iff_nontrivial_stalk N x).symm
  exact Equiv.nontrivial_congr ((AlgebraicGeometry.Scheme.Modules.toPresheaf X ⋙
    TopCat.Presheaf.stalkFunctor Ab.{u} x).mapIso e).addCommGroupIsoToAddEquiv.toEquiv

end SheafOfModules
