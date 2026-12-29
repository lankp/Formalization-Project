/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealProductPowers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule

/-!
# The product of two sheaves of ideals, and the powers of that product

Let `O` be a sheaf of commutative rings on a site and let `I` and `K` be sheaves of ideals of
`O`. Their product is `DCAG.Sites.idealSmul I K`, the product of `I` with `K` read as a
submodule of the free rank-one sheaf of `O`-modules. The product lies in both factors, the `n`-th
powers multiply into the `n`-th power of the product, and the same holds after multiplying a
submodule of a sheaf of modules.

## Main results

* `DCAG.Sites.idealSmul_le_left`: `I · K ⊆ I`.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe w v₁ u₁ u

namespace DCAG.Sites

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {O : Sheaf J CommRingCat.{u}}

/-! ### The product lies in both factors -/

/-- **The product of two sheaves of ideals lies in its left factor.** -/
theorem idealSmul_le_left (I K : IdealSubsheaf O) : idealSmul I K ≤ I := by
  refine DCAG.SheafOfModules.sheafifySubmodule_le (presheafIdealSmul_le I ?_)
  intro X a ha m _
  have key : ∀ c d : O.obj.obj X, c ∈ sectionIdeal I X → c * d ∈ sectionIdeal I X :=
    fun _ d hc ↦ (sectionIdeal I X).mul_mem_right d hc
  exact key a m ha

end DCAG.Sites

end
