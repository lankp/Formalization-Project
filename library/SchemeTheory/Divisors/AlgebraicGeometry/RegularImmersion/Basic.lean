/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularImmersion/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Adjunction
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.Divisors.Immersion

/-!
# Relative quasi-regular immersions

Let `X ⟶ S` be a morphism of schemes. An immersion `i : Z ⟶ X` is a *relative quasi-regular
immersion* over `S` when it is quasi-regular and `Z ⟶ S` is flat ([Stacks, Tag 063S]).

## Main definitions

* `DCAG.AlgebraicGeometry.IsRelativeQuasiRegularImmersion`: an immersion into a scheme over a base
  is a *relative quasi-regular immersion* when the immersed scheme is flat over the base and the
  immersion is quasi-regular

## References

* [Stacks Project, Tag 063S](https://stacks.math.columbia.edu/tag/063S)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.QuasiRegular
open DCAG.AlgebraicGeometry.RegularIdealSheaf
open DCAG.RingedSpace

open DCAG.AlgebraicGeometry.RegularIdealSheaf

namespace DCAG.AlgebraicGeometry

universe u

/-- An immersion into a scheme over a base is a *relative quasi-regular immersion* when the immersed
scheme is flat over the base and the immersion is quasi-regular ([Stacks, Tag 063S (1)]). -/
@[stacks 063S "part (1): relative quasi-regular immersion"]
abbrev IsRelativeQuasiRegularImmersion {Z X S : Scheme.{u}} (f : X ⟶ S) (i : Z ⟶ X)
    [IsImmersion i] : Prop :=
  Flat (i ≫ f) ∧ IsQuasiRegularImmersion i

end DCAG.AlgebraicGeometry

end
