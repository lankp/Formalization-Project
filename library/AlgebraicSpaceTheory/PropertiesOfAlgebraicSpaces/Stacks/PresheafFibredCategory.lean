/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/PresheafFibredCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import SchemeTheory.TopologiesOnSchemes.Fppf

/-!
# The category fibred in groupoids of a presheaf

A presheaf of sets on the big fppf site of a scheme $S$ is a presheaf of discrete groupoids, and so
defines a category fibred in groupoids over the site.

## Main definitions

* `AlgebraicGeometry.Stack.fibredCategory`: the category fibred in groupoids of a presheaf of sets.

## References

* [Stacks Project, Tag 0458](https://stacks.math.columbia.edu/tag/0458)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Stack

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The category fibred in groupoids of a presheaf of sets on the big fppf site of $S$. Its fibres
are discrete. -/
def fibredCategory
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :
    CatFiberedInGroupoids (BigFppfOver B S hS) :=
  CatFiberedInGroupoids.mk (presheafOfGroupoids (F ⋙ typeToGrpd))
    (isFiberedInGroupoids_presheafOfGroupoids (F ⋙ typeToGrpd))

end AlgebraicGeometry.Stack

end
