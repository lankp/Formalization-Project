/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionsAndBounds/GraphKernelRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Finite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.QuasiCoherentExtension

/-!
# The graph kernel away from the open it extends across

Let `j : U ⟶ X` be an open immersion and `φ : G ⟶ j⁻¹F` a monomorphism of modules, so that the
graph kernel `AlgebraicGeometry.graphKernel j F G φ` is a submodule of `F` whose restriction to
`U` is `G`. Over an open `V` of `X` on which `φ` is already an isomorphism, the graph kernel is
*all* of `F`.

## Main results

* `AlgebraicGeometry.isIso_of_isIso_app` and `AlgebraicGeometry.isIso_app_of_isIso`: a morphism
  of modules on a scheme is an isomorphism exactly when it is one on sections over every open.

## References

* [Stacks Project, Tag 01PE](https://stacks.math.columbia.edu/tag/01PE)
* [Stacks Project, Tag 01PF](https://stacks.math.columbia.edu/tag/01PF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.Scheme.Modules

universe v₁ v₂ u₁ u₂ u

namespace AlgebraicGeometry

/-- A morphism of modules on a scheme which is bijective on sections over every open is an
isomorphism. -/
lemma isIso_of_isIso_app {X : Scheme.{u}} {M N : X.Modules} (ψ : M ⟶ N)
    (h : ∀ U : X.Opens, IsIso (ψ.app U)) : IsIso ψ := by
  have h2 : IsIso ((Scheme.Modules.toPresheaf X).map ψ) :=
    @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ (fun U => h U.unop)
  exact isIso_of_reflects_iso ψ (Scheme.Modules.toPresheaf X)

end AlgebraicGeometry
