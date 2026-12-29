/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/Coherent/Depth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
public import SchemeTheory.PropertiesOfSchemes.Serre
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.Tags.StacksAttribute

/-!
# Depth and Serre's conditions for sheaves on a locally Noetherian scheme

The depth of a sheaf of modules at a point of a scheme is the depth of its stalk over the
local ring at that point, and the depth of the scheme itself is the depth of that local ring
over itself. Serre's condition `(Sₖ)` for a sheaf compares its depth at every point with the
dimension of the support of the corresponding stalk. A sheaf is Cohen–Macaulay when it
satisfies `(Sₖ)` for every `k`.

## Main definitions

* `AlgebraicGeometry.SheafHasDepthAt` says that a sheaf of modules has depth `k` at a point.
* `AlgebraicGeometry.SchemeHasDepthAt` says that a scheme has depth `k` at a point.
* `AlgebraicGeometry.SheafHasPropertySk` is Serre's condition `(Sₖ)` for a sheaf of modules.

## Implementation notes

The sheaf predicates use the canonical stalk module structure over the stalk of the structure
sheaf. Depth takes values in `ℕ∞` while support dimension takes values in `WithBot ℕ∞`, so the
inequality in `(Sₖ)` is compared in the latter type. None of the definitions requires coherence
or local Noetherianity in order to be stated, although that is the setting they are intended
for. Serre's condition for a *scheme* is `AlgebraicGeometry.HasPropertySk`, whose pointwise API
is `AlgebraicGeometry.hasPropertySk_iff`.

Quantification over `ℕ` in `SheafIsCohenMacaulay` represents the source's nonnegative integers.
Since the definition is an `abbrev` that unfolds to the Serre conditions, clients can use their
API directly.

## References

* [Stacks Project, Tag 0341](https://stacks.math.columbia.edu/tag/0341)
* [Stacks Project, Tag 0343](https://stacks.math.columbia.edu/tag/0343)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- **Stacks Project, Tag 0341.** Serre's condition `(Sₖ)` for a sheaf of modules: at every
point its depth is at least the minimum of `k` and the dimension of the support of its
stalk. -/
@[stacks 0341 "part (3)", ega "IV 5.7.2" "more general"]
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
