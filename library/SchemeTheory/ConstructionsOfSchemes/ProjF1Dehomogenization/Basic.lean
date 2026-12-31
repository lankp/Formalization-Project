/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjF1Dehomogenization/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedDegreeColimits
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic

/-!
# Multiplicative families of maps out of a graded algebra

A sheaf of graded algebras on a site has, over each object `W`, a graded ring of homogeneous
sections. This file defines the families of additive maps from the homogeneous sections over `W` to
a commutative ring that respect products and the unit. For the tensor algebra of an invertible sheaf
`ℒ` such a family comes from a section `t` that generates `ℒ` over `W`: it sends a section of
`ℒ^{⊗ n}` to its coefficient with respect to `t^n`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.GradedSectionAlgebraHom`: a multiplicative family
  of maps from the homogeneous sections over one object to a commutative ring.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ProjRepresentsF1
open DCAG.AlgebraicGeometry.RelativeProjBridge

namespace DCAG.AlgebraicGeometry.ProjF1Dehomogenization

universe w t a v u

section Datum

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{t}}

/-- A family of additive maps, one for each degree, from the homogeneous sections of a sheaf of
graded algebras over an object `W` of the site to a commutative ring `B`, that carries products to
products and the unit to `1`. -/
structure GradedSectionAlgebraHom (G : SheafOfModules.GradedAlgebra.{t, a} R) (W : Cᵒᵖ)
    (B : Type w) [CommRing B] where
  /-- The map in degree `n`. -/
  toFun (n : ℤ) : (G.piece n).val.obj W →+ B
  /-- The maps carry products to products. -/
  map_gmul (i j : ℤ) (x : (G.piece i).val.obj W) (y : (G.piece j).val.obj W) :
    toFun (i + j) ((G.mul i j).app W x y) = toFun i x * toFun j y
  /-- The map in degree zero carries the unit to `1`. -/
  map_gone : toFun 0 (G.one.eval W) = 1

end Datum

end DCAG.AlgebraicGeometry.ProjF1Dehomogenization

end
