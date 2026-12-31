/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/UniformUpperBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Preliminaries.Tags.StacksAttribute

/-!
# Objects of the derived category with cohomology bounded above

## Main definitions

* `DCAG.DerivedCategory.IsBoundedAboveBy`: the cohomology of an object is zero in degrees `> b`.

## Main results

* `DCAG.DerivedCategory.isBoundedAboveBy_iff_isLE`: this means that the object lies in `D^{≤ b}`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DCAG.DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- The cohomology of the object `E` of the derived category is zero in degrees `> b`. -/
def IsBoundedAboveBy (E : DerivedCategory A) (b : ℤ) : Prop :=
  ∀ n : ℤ, b < n → IsZero ((DerivedCategory.homologyFunctor A n).obj E)

/-- The cohomology of `E` is zero in degrees `> b` if and only if `E` lies in `D^{≤ b}`. -/
theorem isBoundedAboveBy_iff_isLE (E : DerivedCategory A) (b : ℤ) :
    IsBoundedAboveBy E b ↔ E.IsLE b :=
  (DerivedCategory.isLE_iff E b).symm

end DCAG.DerivedCategory

end
