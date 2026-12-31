/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageAlgebraFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback

/-!
# The module of the direct image algebra

## Main results

* `AlgebraicGeometry.Space.underlyingModule_pushforwardAlgebra`: the module of the direct image
  algebra $f_*\mathcal{O}_Y$ is the direct image of the module $\mathcal{O}_Y$.

## References

* [Stacks Project, Tag 081X](https://stacks.math.columbia.edu/tag/081X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : AlgebraicSpaces B S hS}

/-- The $\mathcal{O}_X$-module of the algebra $f_*\mathcal{O}_Y$ is the direct image of the module
$\mathcal{O}_Y$. -/
theorem underlyingModule_pushforwardAlgebra (f : Y ⟶ X) :
    (pushforwardAlgebra B S hS (Over.mk f)).underlyingModule =
      (modulePushforward B S hS f).obj (SheafOfModules.unit (structureRingSheaf B S hS Y)) :=
  congrArg
    (fun G : Modules.{u, u} B S hS Y.1 Y.2 ⥤ Modules.{u, u} B S hS X.1 X.2 ↦
      G.obj (SheafOfModules.unit (structureRingSheaf B S hS Y)))
    (pushforwardModules_eq_modulePushforward B S hS f)

end AlgebraicGeometry.Space

end
