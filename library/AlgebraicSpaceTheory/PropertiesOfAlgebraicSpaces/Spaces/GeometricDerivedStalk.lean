/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/GeometricStalkCohomologyMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkStructureMap
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SitesAndSheaves.Point.ModuleStalkDerived

/-!
# The derived geometric stalk on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.geometricDerivedStalk`: the functor $K \mapsto K_{\bar x}$ from $D(X)$ to
  $D(\mathcal O_{X, \bar x})$ for a geometric point $\bar x$ of $X$.

## References

* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The stalk functor $K \mapsto K_{\bar x}$ from $D(X)$ to $D(\mathcal O_{X, \bar x})$ at a
geometric point $\bar x$ of an algebraic space $X$. -/
abbrev geometricDerivedStalk {X : AlgebraicSpaces B S hS} (x : GeometricPoint B S hS X.1) :
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
      DerivedCategory (ModuleCat.{u} (geometricStalkRing B S hS x)) :=
  DCAG.derivedModuleFiber (etaleSitePoint B S hS X.1 x X.2)
    (smallEtaleRingedTopos B S hS X).O

end AlgebraicGeometry.Space
