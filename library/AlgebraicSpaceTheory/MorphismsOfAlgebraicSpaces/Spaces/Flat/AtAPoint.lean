/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/AtAPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.SheavesOfModules.Colimits
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Categories.Abelian.Projective.ResolutionLift
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import SchemeTheory.Descent.Germ.Flat

/-!
# Flatness of a morphism of algebraic spaces at a point

A morphism of algebraic spaces over `S` is flat at a point `x` of its source if the morphism of
germs that it induces in every pointed étale chart at `x` is flat.

## Main definitions

* `AlgebraicGeometry.Space.IsFlatAt`: flatness at a point.

## References

* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks 03ML, part (2).** A morphism `f` of algebraic spaces over `S` is flat at a point `x` of
its source if the morphism of germs that it induces in every pointed étale chart at `x` is flat. -/
@[stacks 03ML "part (2)"]
abbrev IsFlatAt (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) (x : points B S hS F) : Prop :=
  HoldsOnEveryEtaleChartAtPoint B S hS (@MorphismOfGerms.IsFlat.{u}) f x

end AlgebraicGeometry.Space

end
