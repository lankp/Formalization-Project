/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionModuleEssentialImageUnit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward

/-!
# The essential image of the direct image of modules and the unit

Let `i : Z ⟶ X` be a closed immersion of algebraic spaces. An `𝒪_X`-module `𝒢` is isomorphic to a
direct image along `i` if and only if `𝒢 ⟶ i_*i^*𝒢` is an isomorphism.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 08M0](https://stacks.math.columbia.edu/tag/08M0)
* [Stacks Project, Tag 08LY](https://stacks.math.columbia.edu/tag/08LY)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- Let `i : Z ⟶ X` be a closed immersion of algebraic spaces. An `𝒪_X`-module `G` is isomorphic to
a direct image along `i` if and only if `G ⟶ i_*i^*G` is an isomorphism. -/
theorem essImage_modulePushforward_iff_isIso_modulePullbackAdjunction_unit (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (G : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS i).essImage G ↔
      IsIso ((modulePullbackAdjunction B S hS i).unit.app G) :=
  have := (fullyFaithfulModulePushforward B S hS i hi).full
  have := (fullyFaithfulModulePushforward B S hS i hi).faithful
  ((modulePullbackAdjunction B S hS i).isIso_unit_app_iff_mem_essImage).symm

end AlgebraicGeometry.Space

end
