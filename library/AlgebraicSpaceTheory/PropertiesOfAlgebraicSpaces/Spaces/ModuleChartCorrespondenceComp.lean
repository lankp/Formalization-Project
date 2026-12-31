/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleChartCorrespondenceComp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# The correspondence between linear maps along a morphism and maps to the direct image

## Main results

* `AlgebraicGeometry.Space.modulePushforwardHomFMap_moduleFMapHom`,
  `AlgebraicGeometry.Space.moduleFMapHom_modulePushforwardHomFMap`: for a morphism `f : X ⟶ Y`, the
  linear maps of sections along `f` from `G` to `F` correspond to the morphisms `G ⟶ f_* F`; the two
  directions are inverse to each other.

## References

* [Stacks Project, Tag 03G4](https://stacks.math.columbia.edu/tag/03G4)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS}

/-- The linear map of sections along `f` that corresponds to the morphism of `ξ` is `ξ`. -/
theorem modulePushforwardHomFMap_moduleFMapHom (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (ξ : ModuleFMap B S hS f F G) :
    modulePushforwardHomFMap B S hS f F G (moduleFMapHom B S hS f F G ξ) = ξ :=
  (modulePushforwardHomEquiv B S hS f F G).apply_symm_apply ξ

/-- The morphism `G ⟶ f_* F` that corresponds to the linear map of sections of `c` is `c`. -/
theorem moduleFMapHom_modulePushforwardHomFMap (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (c : G ⟶ (modulePushforward B S hS f).obj F) :
    moduleFMapHom B S hS f F G (modulePushforwardHomFMap B S hS f F G c) = c :=
  (modulePushforwardHomEquiv B S hS f F G).symm_apply_apply c

end AlgebraicGeometry.Space
