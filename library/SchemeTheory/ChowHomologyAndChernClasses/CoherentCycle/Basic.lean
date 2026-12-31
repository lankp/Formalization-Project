/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/CoherentCycle/Basic.lean
StacksFrontier/AlgebraicGeometry/Chow/CoherentCycle/Multiplicity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.RingTheory.Length
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# The multiplicity of a module at a point

The multiplicity of a module at a point of a scheme is the length of its stalk. It is zero outside
the support, and positive at the points of the support where the stalk has finite length.

## Main definitions

* `DCAG.Chow.sheafMultiplicity`: the length of the stalk of a sheaf of modules at a point, as an
  integer.

## Main results

* `DCAG.Chow.sheafMultiplicity_eq_zero_of_notMem_supp`: away from the support of a sheaf of modules
  its multiplicity vanishes: the stalk is zero.
* `DCAG.Chow.sheafMultiplicity_pos_of_mem_supp`: on the support of a sheaf of modules the
  multiplicity is strictly positive, provided the stalk there has finite length: the stalk is
  nonzero.

## References

* [Stacks Project, Tag 02QX](https://stacks.math.columbia.edu/tag/02QX)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace

namespace DCAG.Chow

variable {X : Scheme.{u}}

/-- The length of the stalk of a sheaf of modules at a point, as an integer. -/
@[stacks 02QX "part (1): multiplicity"]
def sheafMultiplicity (F : X.Modules) (x : X) : ℤ :=
  (Module.length (X.presheaf.stalk x) (F.presheaf.stalk x)).toNat

/-- Away from the support of a sheaf of modules its multiplicity vanishes: the stalk is zero. -/
theorem sheafMultiplicity_eq_zero_of_notMem_supp (F : X.Modules) {x : X}
    (hx : x ∉ SheafOfModules.supp F) : sheafMultiplicity F x = 0 := by
  have : Subsingleton (F.presheaf.stalk x) :=
    not_nontrivial_iff_subsingleton.mp fun hn ↦
      hx ((SheafOfModules.mem_supp_iff_nontrivial_stalk F x).mpr hn)
  simp [sheafMultiplicity]

end DCAG.Chow

namespace DCAG.Chow

variable {X : Scheme.{u}}

/-- A point lies in the support of a sheaf of modules exactly when its stalk has positive length. -/
private theorem mem_supp_iff_length_pos (F : X.Modules) (x : X) :
    x ∈ SheafOfModules.supp F ↔
      0 < Module.length (R := X.presheaf.stalk x) (M := F.presheaf.stalk x) :=
  (SheafOfModules.mem_supp_iff_nontrivial_stalk F x).trans
    (Module.length_pos_iff (R := X.presheaf.stalk x) (M := F.presheaf.stalk x)).symm

/-- On the support of a sheaf of modules the multiplicity is strictly positive, provided the stalk
there has finite length: the stalk is nonzero. -/
theorem sheafMultiplicity_pos_of_mem_supp (F : X.Modules) {x : X}
    (hlen : IsFiniteLength (X.presheaf.stalk x) (F.presheaf.stalk x))
    (hx : x ∈ SheafOfModules.supp F) : 0 < sheafMultiplicity F x := by
  have := ENat.toNat_pos ((mem_supp_iff_length_pos F x).mp hx).ne'
    (Module.length_ne_top_iff.mpr hlen)
  simpa [sheafMultiplicity] using Int.ofNat_lt.mpr this

end DCAG.Chow
