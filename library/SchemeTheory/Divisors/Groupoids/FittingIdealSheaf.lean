/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/FittingIdealSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The pushforward of the structure sheaf

## Main definitions

* `DCAG.Morphisms.pushforwardStructureSheaf`: `f_* 𝒪_X` as an `𝒪_S`-module.

## References

* [Stacks Project, Tag 07Z9](https://stacks.math.columbia.edu/tag/07Z9)
* [Stacks Project, Tag 07Z7](https://stacks.math.columbia.edu/tag/07Z7)
* [Stacks Project, Tag 02KA](https://stacks.math.columbia.edu/tag/02KA)
* [Stacks Project, Tag 0C3D](https://stacks.math.columbia.edu/tag/0C3D)
* [Stacks Project, Tag 05P8](https://stacks.math.columbia.edu/tag/05P8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace DCAG.Morphisms

/-- The direct image `f_* 𝒪_X`, regarded as a sheaf of `𝒪_S`-modules. -/
@[ega "0 4.2.1" "case F = A", ega "II 1.1.1" "partial"]
noncomputable abbrev pushforwardStructureSheaf {X S : Scheme.{u}} (f : X ⟶ S) : S.Modules :=
  (Scheme.Modules.pushforward f).obj (SheafOfModules.unit _)

/-- The sections of `f_* 𝒪_X` over an affine open form a finite module when `f` is finite. -/
instance module_finite_pushforwardStructureSheaf {X S : Scheme.{u}} (f : X ⟶ S) [IsFinite f]
    (U : S.affineOpens) :
    Module.Finite Γ(S, U.1) Γ(pushforwardStructureSheaf f, U.1) :=
  IsFinite.finite_app f U.1 U.2

/-- The previous instance, in the shape typeclass search needs on a basic open: the open
`S.basicOpen a` does not expose the `S.affineOpens` it is a basic open of. -/
instance module_finite_pushforwardStructureSheaf_basicOpen {X S : Scheme.{u}} (f : X ⟶ S)
    [IsFinite f] {U : S.affineOpens} (a : Γ(S, U.1)) :
    Module.Finite Γ(S, S.basicOpen a) Γ(pushforwardStructureSheaf f, S.basicOpen a) :=
  module_finite_pushforwardStructureSheaf f (S.affineBasicOpen a)

end DCAG.Morphisms

end
