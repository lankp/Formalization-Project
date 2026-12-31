/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/Depth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.PropertiesOfSchemes.Serre

/-!
# Serre's condition for modules on a scheme

A module `F` on a scheme `X` satisfies `(Sₖ)` if `depth F_x ≥ min(k, dim supp F_x)` for every
`x ∈ X`.

## Main definitions

* `AlgebraicGeometry.SheafHasPropertySk`: this condition.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0341
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- Serre's condition `(Sₖ)` for a module `F` on a scheme: `depth F_x ≥ min(k, dim supp F_x)` for
every point `x`. -/
@[stacks 0341 "part (3)"]
abbrev SheafHasPropertySk (X : Scheme.{u})
    (F : SheafOfModules.{u} (structureSheafRing
      X.toRingedSpace))
    (k : ℕ) : Prop :=
  ∀ x : X,
    min (k : WithBot ℕ∞)
        (Module.supportDim (X.presheaf.stalk x)
          (↑(TopCat.Presheaf.stalk F.val.presheaf x))) ≤
      (Module.depth (X.presheaf.stalk x) (IsLocalRing.maximalIdeal (X.presheaf.stalk x))
        (↑(TopCat.Presheaf.stalk F.val.presheaf x)) : WithBot ℕ∞)

add_to_stacks 0341 "part (4)" AlgebraicGeometry.HasPropertySk

end AlgebraicGeometry
