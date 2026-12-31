/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/AssociatedSheafScalarNormalisation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Topology.Sheaves.Skyscraper
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafComparison

/-!
# The associated sheaf of a module over a ring of global sections is an additive functor

## References

* [Stacks Project, Tag 01BH](https://stacks.math.columbia.edu/tag/01BH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

namespace DCAG.AssociatedSheaf

universe u

variable {X : RingedSpace.{u, u}} {R : Type u} [CommRing R]
  (α : R →+* X.presheaf.obj (op ⊤))

/-- The functor of global sections, as modules over `R` along `α`, is additive. -/
instance globalSectionsFunctor_additive : (globalSectionsFunctor.{u, u} X α).Additive where
  map_add := rfl

/-- The functor that takes an `R`-module to its associated sheaf is additive. -/
instance associatedSheafFunctor_additive : (associatedSheafFunctor.{u, u} X α).Additive :=
  (associatedSheafAdjunction.{u, u} X α).left_adjoint_additive

end DCAG.AssociatedSheaf
