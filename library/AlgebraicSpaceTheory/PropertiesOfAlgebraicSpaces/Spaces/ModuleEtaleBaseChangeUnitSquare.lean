/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleEtaleBaseChangeUnitSquare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The comparison of the composites of direct images of a square

## Main definitions

* `AlgebraicGeometry.Space.modulePushforwardSquareComparison`: for a commutative square of algebraic
  spaces, the comparison of the two composites of direct images of modules.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- For a commutative square of algebraic spaces, the comparison `i_* f_* ⟶ f'_* g_*` of the two
composites of direct images of modules. -/
def modulePushforwardSquareComparison (comm : i ≫ f = f' ≫ g) :
    modulePushforward B S hS i ⋙ modulePushforward B S hS f ⟶
      modulePushforward B S hS f' ⋙ modulePushforward B S hS g :=
  (modulePushforwardCompIso B S hS i f).hom ≫
    eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) comm) ≫
    (modulePushforwardCompIso B S hS f' g).inv

end AlgebraicGeometry.Space
