/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/FiniteTypePullbackScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Support.Pullback

/-!
# Pullback of modules of finite type

## Main results

* `DCAG.Modules.isFiniteType_pullback`: the pullback of a module of finite type along a morphism of
  schemes is of finite type ([Stacks, Tag 01B6]).

## References

* [Stacks Project, Tag 01B6](https://stacks.math.columbia.edu/tag/01B6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The pullback of a module of finite type along a morphism of schemes is of finite type ([Stacks,
Tag 01B6]). -/
lemma isFiniteType_pullback (M : Y.Modules) (hM : M.IsFiniteType) :
    ((Scheme.Modules.pullback f).obj M).IsFiniteType :=
  Scheme.Modules.instIsFiniteTypePullbackObj f M

end DCAG.Modules
