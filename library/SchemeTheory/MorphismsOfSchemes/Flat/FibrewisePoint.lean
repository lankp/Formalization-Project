/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Flat/FibrewisePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.StalkFinitePresentation
public import SchemeTheory.MorphismsOfSchemes.Flat.Module

/-!
# Flatness of a module over a composite

* `DCAG.Flatness.isFlatOverAt_comp`: for morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ S`, a module
  flat over `Y` at `x` is flat over `S` at `x` if `g` is flat at `f x`.

## References

* [Stacks Project, Tag 01U6](https://stacks.math.columbia.edu/tag/01U6)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry IsLocalRing TensorProduct

universe u

namespace DCAG.Flatness

/-- Let `f : X ⟶ Y` and `g : Y ⟶ S` be morphisms of schemes. A module on `X` that is flat over `Y`
at `x` is flat over `S` at `x` if `g` is flat at `f x`. -/
public lemma isFlatOverAt_comp {X Y S : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ S)
    (F : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (x : X)
    (hF : AlgebraicGeometry.IsFlatOverAt f.toLRSHom.toShHom F x)
    (hg : AlgebraicGeometry.IsFlatAt g.toLRSHom.toShHom (f x)) :
    AlgebraicGeometry.IsFlatOverAt (f ≫ g).toLRSHom.toShHom F x :=
  AlgebraicGeometry.IsFlatOverAt.comp f.toLRSHom.toShHom g.toLRSHom.toShHom F x hF hg

end DCAG.Flatness

end
