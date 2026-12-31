/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Differentials/DifferentialMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality

/-!
# The canonical map on relative differentials is determined by its square

`AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap` is selected, out of the unique-existence
statement of Stacks Project, Tag 01UV, by `Classical.choose`. This file turns that choice into a
usable characterization: the canonical map satisfies the defining compatibility with universal
derivations, any morphism satisfying that compatibility equals it, and — because the
compatibility mentions only the three morphisms `f`, `p` and `p'` — the canonical map does not
depend on the base morphism `g` or on the proof that the square commutes.

The last point is what makes the map canonical rather than merely chosen, and it is what the
consumers of Tag 01UV need: the comparison map of Stacks Project, Tag 04FB is built from the
square whose base morphism is the identity, and nothing downstream should have to know which
square was used to produce it. That map is named here as
`AlgebraicGeometry.Scheme.Hom.thickeningRelativeDifferentialsMap`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isRelativeDifferentialsMap_relativeDifferentialsMap` is the
  defining property of the canonical map.
* `AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap.eq_relativeDifferentialsMap` and
  `AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap.unique` are its uniqueness.
* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_eq_of_comm` says that the canonical
  map depends only on `f`, `p` and `p'`.
* `AlgebraicGeometry.Scheme.Hom.relativeDifferentialsMap_app_d` is the defining property in
  applied form: the transpose of the canonical map carries the universal differential of a
  local section to the universal differential of its pullback.

## Implementation notes

`AlgebraicGeometry.Scheme.Hom.IsRelativeDifferentialsMap` does not mention the base morphism
`g`, so `relativeDifferentialsMap_eq_of_comm` is immediate from the characterization: both maps
satisfy the same predicate, and the predicate has at most one solution. The hypothesis that
*some* commutative square exists is still needed, because that is what produces a solution at
all; it enters through the commutative square carried by either side of the equation.

## References

* [Stacks Project, Tag 01UV](https://stacks.math.columbia.edu/tag/01UV)
* [Stacks Project, Tag 04FB](https://stacks.math.columbia.edu/tag/04FB)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X' X S' S : Scheme.{u}} (f : X' ⟶ X) (p : X ⟶ S) (p' : X' ⟶ S')

/-- The canonical map on relative differentials of a commutative square is compatible with the
universal derivations: this is the property that characterizes it. -/
theorem isRelativeDifferentialsMap_relativeDifferentialsMap (g : S' ⟶ S)
    (hcomm : f ≫ p = p' ≫ g) :
    IsRelativeDifferentialsMap f p p' (relativeDifferentialsMap f p p' g hcomm) :=
  (isRelativeDifferentialsMap_iff_eq f p p' g hcomm _).mpr rfl

variable {f p p'}

/-- A morphism of relative differentials compatible with the universal derivations is the
canonical map of any commutative square with the same three edges. -/
theorem IsRelativeDifferentialsMap.eq_relativeDifferentialsMap
    {c : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶ relativeDifferentials p'}
    (hc : IsRelativeDifferentialsMap f p p' c) (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) :
    c = relativeDifferentialsMap f p p' g hcomm :=
  (isRelativeDifferentialsMap_iff_eq f p p' g hcomm c).mp hc

/-- Two morphisms of relative differentials compatible with the universal derivations are equal.
A commutative square is still required, since without one the compatibility condition can be
vacuously unsatisfiable. -/
theorem IsRelativeDifferentialsMap.unique (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g)
    {c d : (Scheme.Modules.pullback f).obj (relativeDifferentials p) ⟶ relativeDifferentials p'}
    (hc : IsRelativeDifferentialsMap f p p' c) (hd : IsRelativeDifferentialsMap f p p' d) :
    c = d :=
  (hc.eq_relativeDifferentialsMap g hcomm).trans (hd.eq_relativeDifferentialsMap g hcomm).symm

/-- The defining property of the canonical map on relative differentials, in applied form: its
transpose across the pullback-pushforward adjunction carries the universal differential of a
local section of `𝒪_X` to the universal differential of its pullback along `f`. -/
theorem relativeDifferentialsMap_app_d (g : S' ⟶ S) (hcomm : f ≫ p = p' ≫ g) (U : X.Opens)
    (x : Γ(X, U)) :
    (((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv (relativeDifferentials p)
        (relativeDifferentials p') (relativeDifferentialsMap f p p' g hcomm)).val.app
          (.op U)).hom ((universalRelativeDerivation p).d x) =
      (universalRelativeDerivation p').d ((f.app U).hom x) :=
  isRelativeDifferentialsMap_relativeDifferentialsMap f p p' g hcomm U x

end AlgebraicGeometry.Scheme.Hom

end
