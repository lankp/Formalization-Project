/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AssociatedSheafScalarNormalisation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison

/-!
# Normalising the scalar map of the associated-sheaf functor

For a ringed space `X` and a ring map `α : R → Γ(X, 𝒪_X)`, the functor of Stacks 01BH,
construction (3), which sends an `R`-module `M` to the sheafification of `U ↦ 𝒪_X(U) ⊗_R M`,
factors as extension of scalars along `α` followed by the same construction for the identity map
of `Γ(X, 𝒪_X)`. Both that functor and its right adjoint are additive.

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DCAG.AssociatedSheaf

universe u

variable {X : RingedSpace.{u, u}} {R : Type u} [CommRing R]
  (α : R →+* X.presheaf.obj (op ⊤))

/-- Global sections with scalars restricted along `α` is additive. -/
instance globalSectionsFunctor_additive : (globalSectionsFunctor.{u, u} X α).Additive where
  map_add := rfl

/-- The associated-sheaf functor is additive. -/
instance associatedSheafFunctor_additive : (associatedSheafFunctor.{u, u} X α).Additive :=
  (associatedSheafAdjunction.{u, u} X α).left_adjoint_additive

end DCAG.AssociatedSheaf

end
