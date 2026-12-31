/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SchemeTheoreticImage/Reduced.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme

/-!
# The scheme-theoretic image of a reduced scheme

## Main results

* `AlgebraicGeometry.Scheme.Hom.ker_eq_vanishingIdeal_closure_range`: for `f : X ⟶ Y` with `X`
  reduced, the scheme-theoretic image is the closure of `f(X)` with the reduced structure.
* `AlgebraicGeometry.Scheme.Hom.isReduced_image`: the scheme-theoretic image is reduced.

## References

* [Stacks Project, Tag 056B](https://stacks.math.columbia.edu/tag/056B)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- **Stacks 056B.** The ideal sheaf of the scheme-theoretic image of a morphism from a reduced
scheme is the vanishing ideal of the closure of the image. -/
@[stacks 056B, ega "I 9.5.4" "partial"]
theorem ker_eq_vanishingIdeal_closure_range [IsReduced X] (f : X ⟶ Y) :
    f.ker = IdealSheafData.vanishingIdeal (.closure (Set.range f)) := by
  rw [← IdealSheafData.map_bot f, ← Scheme.nilradical_eq_bot (X := X),
    ← IdealSheafData.vanishingIdeal_top, IdealSheafData.map_vanishingIdeal]
  congr 2
  rw [Closeds.coe_top, Set.image_univ]

/-- The scheme-theoretic image of a morphism from a reduced scheme is reduced. -/
@[ega "I 9.5.9"]
instance isReduced_image [IsReduced X] (f : X ⟶ Y) : IsReduced f.image := by
  change IsReduced f.ker.subscheme
  rw [ker_eq_vanishingIdeal_closure_range]
  infer_instance

end AlgebraicGeometry.Scheme.Hom

end
