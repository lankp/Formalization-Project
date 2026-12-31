/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Fibres/SectionsFromFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.CommutativeAlgebra.ProperGeomConnected.Sections

/-!
# Functions on a fibre that extend to a neighborhood

Let `f : X ⟶ S` be a morphism of schemes and `s` a point of `S`.  A function on the fibre `X_s`
extends to a neighborhood of `s`, if it is the restriction of a function on `f⁻¹(U)` for some open
`U` that contains `s`.

## Main definitions

* `DCAG.AlgebraicGeometry.Fibres.ExtendsOverNeighbourhood`: this property.

## Main results

* `DCAG.AlgebraicGeometry.Fibres.fiberι_preimage_eq_top_of_preimage_subset`: opens that contain the
  fibre.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0G7X
-/

@[expose] public section

open CategoryTheory TopologicalSpace AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.Fibres

variable {X S : Scheme.{u}}

/-- If an open `W` of `X` contains the points over `s`, then its inverse image in the fibre `X_s` is
`X_s`. -/
lemma fiberι_preimage_eq_top_of_preimage_subset (f : X ⟶ S) (s : S) {W : X.Opens}
    (h : f ⁻¹' {s} ⊆ (W : Set X)) : f.fiberι s ⁻¹ᵁ W = ⊤ := by
  ext x
  constructor
  · intro; trivial
  · intro
    exact h ((f.range_fiberι s).le ⟨x, rfl⟩)

/-- For an open `U` that contains `s`, the inverse image of `f⁻¹(U)` in the fibre `X_s` is `X_s`. -/
lemma fiberι_preimage_preimage_eq_top (f : X ⟶ S) {s : S} {U : S.Opens} (hs : s ∈ U) :
    f.fiberι s ⁻¹ᵁ (f ⁻¹ᵁ U) = ⊤ :=
  fiberι_preimage_eq_top_of_preimage_subset f s fun x (hx : f x = s) ↦ show f x ∈ U from hx ▸ hs

/-- The function `e` on the fibre `X_s` is the restriction of a function on `f⁻¹(U)`, for some open
`U` that contains `s`. -/
def ExtendsOverNeighbourhood (f : X ⟶ S) (s : S) (e : Γ(f.fiber s, ⊤)) : Prop :=
  ∃ (U : S.Opens) (hs : s ∈ U) (a : Γ(X, f ⁻¹ᵁ U)),
    (f.fiberι s).appLE (f ⁻¹ᵁ U) ⊤ (fiberι_preimage_preimage_eq_top f hs).ge a = e

end DCAG.AlgebraicGeometry.Fibres
