/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePushforwardTriangle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp

/-!
# The direct image along a morphism that equals a composite

For morphisms of algebraic spaces with `f ≫ g = k`, the isomorphism `f_* ⋙ g_* ≅ k_*` of functors on
modules (Stacks 03LU).

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardTriangle`: the isomorphism of functors.
* `AlgebraicGeometry.Space.modulePushforwardTriangleApp`: the isomorphism for one module.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {V W X Y Z : AlgebraicSpaces B S hS}

/-- The isomorphism `f_* ⋙ g_* ≅ k_*` for `f ≫ g = k`. -/
def modulePushforwardTriangle (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k) :
    modulePushforward B S hS f ⋙ modulePushforward B S hS g ≅ modulePushforward B S hS k :=
  modulePushforwardCompIso B S hS f g ≪≫ eqToIso (congrArg (modulePushforward B S hS) hk)

/-- The isomorphism `g_*(f_*N) ≅ k_*N` for `f ≫ g = k` and a module `N`. -/
def modulePushforwardTriangleApp (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y Z : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y ⟶ Z} {k : X ⟶ Z} (hk : f ≫ g = k)
    (N : Modules.{u, u} B S hS X.1 X.2) :
    (modulePushforward B S hS g).obj ((modulePushforward B S hS f).obj N) ≅
      (modulePushforward B S hS k).obj N :=
  (modulePushforwardTriangle B S hS hk).app N

end AlgebraicGeometry.Space

end
