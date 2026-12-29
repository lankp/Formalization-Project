/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicTopology/ConstantCofaceMapComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The Moore complex of a constant cosimplicial object

The Moore complex of [Stacks, Tag 019I] — `AlgebraicTopology.alternatingCofaceMapComplex`, the
alternating sum of the coface maps — of a *constant* cosimplicial object on `X` has every term
equal to `X`, and every coface map equal to the identity, so its differential out of degree `n` is
the alternating sum of `n + 2` copies of the identity:

`d⁰ = 0, d¹ = 𝟙, d² = 0, d³ = 𝟙, …`

Such a complex is therefore `X` in degree `0` and exact in every positive degree, in any abelian
category. They are the columns of the double complex of a cochain complex of constant cosimplicial
objects (`AlgebraicTopology.constantCosimplicialCochainComplex`), which occurs in
[Stacks, Proposition 60.21.3, Tag 07LG].

## References

* [Stacks Project, Tag 019I](https://stacks.math.columbia.edu/tag/019I)
* [Stacks Project, Proposition 60.21.3, Tag 07LG](https://stacks.math.columbia.edu/tag/07LG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace AlgebraicTopology

variable {C : Type u} [Category.{v} C]

section Preadditive

variable [Preadditive C]

/-- **The constant cosimplicial object functor is additive**, the addition of cosimplicial objects
being computed degreewise and the constant object being constant in every degree. -/
public instance cosimplicialObjectConstAdditive :
    (CosimplicialObject.const C).Additive where
  map_add := by intros; ext; simp

end Preadditive

end AlgebraicTopology

end
