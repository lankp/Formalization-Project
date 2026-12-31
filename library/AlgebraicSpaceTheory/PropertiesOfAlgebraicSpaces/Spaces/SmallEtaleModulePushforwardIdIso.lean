/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModulePushforwardIdIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardUnitLaws

/-!
# The direct image of modules is a pseudofunctor

The isomorphisms of $(id_X)_*$ with the identity and of $g_*f_*$ with $(g ∘ f)_*$ on modules on the
small étale sites of algebraic spaces satisfy the laws of a pseudofunctor.

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardCoherence`: the isomorphisms with their laws.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The direct image of modules along morphisms of algebraic spaces is a pseudofunctor. -/
@[stacks 03LU "the direct image is a pseudofunctor"]
noncomputable def modulePushforwardCoherence : ModulePushforwardCoherence B S hS :=
  modulePushforwardCoherenceOfIdIso B S hS fun X ↦ modulePushforwardIdIso B S hS X

end AlgebraicGeometry.Space

end
