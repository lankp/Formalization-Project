/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/UniformUpperBounds.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Preliminaries.Tags.StacksAttribute

/-!
# Uniform upper bounds on the cohomology of a family of objects of a derived category

An object of the derived category of an abelian category is bounded above by an integer `b` when
its cohomology vanishes in every degree above `b`. A *family* of objects is uniformly bounded
above when one `b` does this for every member of the family at once.

This file holds those predicates together with the two ways a bound propagates along a
distinguished triangle, and the resulting induction principle: a family indexed by the natural
numbers whose successive terms sit in distinguished triangles with uniformly bounded third
vertices is itself uniformly bounded above.

## Main definitions

* `DCAG.DerivedCategory.IsBoundedAboveBy`: cohomology vanishing above a given degree.

## Main results

* `DCAG.DerivedCategory.isBoundedAboveBy_iff_isLE`: being bounded above by `b` is lying in
  the aisle `D^{≤ b}` of the canonical t-structure.

## Implementation notes

The bound is phrased with a strict inequality `b < n`, so that `IsBoundedAboveBy E b` says the
cohomology of `E` is concentrated in degrees at most `b`, matching the way the source states an
upper bound. Uniform boundedness is one integer together with vanishing for every member of the
family, rather than a family of individually bounded-above assertions: the latter is implied by
the former and is strictly weaker, and it is the former that the applications need.

The two triangle lemmas are not symmetric in the three vertices. A bound `b` on the second and
third vertices gives only the bound `b + 1` on the first, because the cohomology of the first
vertex in degree `n` is caught between that of the third in degree `n - 1` and that of the
second in degree `n`; that case is not needed here and is omitted.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace DCAG.DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- An object of the derived category is *bounded above by `b`* when its cohomology vanishes in
every degree strictly above `b`. -/
def IsBoundedAboveBy (E : DerivedCategory A) (b : ℤ) : Prop :=
  ∀ n : ℤ, b < n → IsZero ((DerivedCategory.homologyFunctor A n).obj E)

/-- **A bound above is membership in the aisle of the canonical t-structure.** An object of the
derived category is bounded above by `b` exactly when it lies in `D^{≤ b}`. -/
theorem isBoundedAboveBy_iff_isLE (E : DerivedCategory A) (b : ℤ) :
    IsBoundedAboveBy E b ↔ E.IsLE b :=
  (DerivedCategory.isLE_iff E b).symm

end DCAG.DerivedCategory

end
