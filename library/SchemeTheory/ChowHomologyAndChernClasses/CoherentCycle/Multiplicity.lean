/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/CoherentCycle/Multiplicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic

/-!
# The multiplicity of a coherent sheaf at a point

Let `X` be a scheme locally of finite type over the base scheme `S` of chapter 42 of the Stacks
Project and let `F` be a coherent `𝒪_X`-module whose support has delta-dimension at most `k`.
This file records what the multiplicity `DCAG.Chow.sheafMultiplicity` of `F` detects.

The stalk of `F` at a point of delta-dimension exactly `k` has finite length, so the
multiplicity there is the honest length of that stalk; it is strictly positive exactly on the
support, and vanishes off it. These are the facts that let a multiplicity be multiplied,
compared with zero, and used to decide membership in a support.

## Main results

* `DCAG.Chow.sheafMultiplicity_pos_of_mem_supp` — the multiplicity is positive on the support
  wherever the stalk has finite length.

## Implementation notes

The finiteness of the length at a point of relative dimension `k` splits into the two cases of
Stacks 02QW: on the support the point is the generic point of an irreducible component, where
`DCAG.Chow.isFiniteLength_stalk_of_isGenericPoint_component_supp` applies, and off the support
the stalk vanishes.

## References

* [Stacks Project, Tag 02QW](https://stacks.math.columbia.edu/tag/02QW)
* [Stacks Project, Tag 02QX](https://stacks.math.columbia.edu/tag/02QX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

variable {X : Scheme.{u}}

/-- A point lies in the support of a sheaf of modules exactly when its stalk has positive length. -/
private theorem mem_supp_iff_length_pos (F : X.Modules) (x : X) :
    x ∈ SheafOfModules.supp F ↔
      0 < Module.length (R := X.presheaf.stalk x) (M := F.presheaf.stalk x) :=
  (SheafOfModules.mem_supp_iff_nontrivial_stalk F x).trans
    (Module.length_pos_iff (R := X.presheaf.stalk x) (M := F.presheaf.stalk x)).symm

/-- On the support of a sheaf of modules the multiplicity is strictly positive, provided the
stalk there has finite length: the stalk is nonzero, so its length is nonzero, and finiteness
makes the cast to an integer faithful. -/
theorem sheafMultiplicity_pos_of_mem_supp (F : X.Modules) {x : X}
    (hlen : IsFiniteLength (X.presheaf.stalk x) (F.presheaf.stalk x))
    (hx : x ∈ SheafOfModules.supp F) : 0 < sheafMultiplicity F x := by
  have := ENat.toNat_pos ((mem_supp_iff_length_pos F x).mp hx).ne'
    (Module.length_ne_top_iff.mpr hlen)
  simpa [sheafMultiplicity] using Int.ofNat_lt.mpr this

end DCAG.Chow
