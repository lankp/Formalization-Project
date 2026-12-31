/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.FiniteType
public import Preliminaries.Tags.StacksAttribute

/-!
# Pullbacks of modules of finite type

## Main results

* `AlgebraicGeometry.Scheme.Modules.instIsFiniteTypePullbackObj`: the pullback of a module of finite
  type along a morphism of schemes is of finite type.

## References

* [Stacks Project, Tag 01B6](https://stacks.math.columbia.edu/tag/01B6)
-/

@[expose] public noncomputable section

universe u

add_to_stacks 056J "pullback_finite_type"
  AlgebraicGeometry.SheafOfModules.pullback_isFiniteType

namespace AlgebraicGeometry.Scheme.Modules

/-- The pullback of a module of finite type along a morphism of schemes is of finite type. -/
instance instIsFiniteTypePullbackObj {X Y : Scheme.{u}} (f : Y ⟶ X) (F : X.Modules)
    [F.IsFiniteType] : ((Scheme.Modules.pullback f).obj F).IsFiniteType :=
  SheafOfModules.pullback_isFiniteType f.toLRSHom.toShHom F

end AlgebraicGeometry.Scheme.Modules
