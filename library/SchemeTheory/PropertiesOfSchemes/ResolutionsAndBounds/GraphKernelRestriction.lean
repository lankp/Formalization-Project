/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/GraphKernelRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# Isomorphisms of modules on sections

## Main results

* `AlgebraicGeometry.isIso_of_isIso_app`: a morphism of modules on a scheme is an isomorphism if it
  is one on the sections over every open.

## References

* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe v₁ v₂ u₁ u₂ u

namespace AlgebraicGeometry

/-- A morphism of modules on a scheme is an isomorphism if it is one on the sections over every
open. -/
lemma isIso_of_isIso_app {X : Scheme.{u}} {M N : X.Modules} (ψ : M ⟶ N)
    (h : ∀ U : X.Opens, IsIso (ψ.app U)) : IsIso ψ := by
  have h2 : IsIso ((Scheme.Modules.toPresheaf X).map ψ) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun U ↦ h U.unop)
  exact isIso_of_reflects_iso ψ (Scheme.Modules.toPresheaf X)

end AlgebraicGeometry
