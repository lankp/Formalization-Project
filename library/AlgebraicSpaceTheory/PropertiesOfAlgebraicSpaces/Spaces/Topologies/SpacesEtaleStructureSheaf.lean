/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Topologies/SpacesEtaleStructureSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAffineLine
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi

/-!
# Morphisms of the site of algebraic spaces étale over an algebraic space

## Main results

* `AlgebraicGeometry.Space.SpacesEtale.isEtale_toSpaces_map`: a morphism between algebraic spaces
  étale over `X` is étale.

## References

* [Stacks Project, Tag 03G0](https://stacks.math.columbia.edu/tag/03G0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.SpacesEtale

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- A morphism over `X` between algebraic spaces étale over `X` is étale. -/
theorem isEtale_toSpaces_map {A C : SpacesEtale B S hS X} (c : A ⟶ C) :
    IsEtale B S hS ((toSpaces B S hS X).map c).hom :=
  isEtale_of_isEtale_over B S hS
    ((toSpaces B S hS X).obj A).property
    ((toSpaces B S hS X).obj C).property X.property
    ((toSpaces B S hS X).map c).hom
    ((inclusion B S hS X).obj A).hom.hom
    ((inclusion B S hS X).obj C).hom.hom
    A.property C.property (congrArg (fun k ↦ k.hom) (Over.w ((inclusion B S hS X).map c)))

/-- A morphism of the site is compatible with the structure morphisms to `X`. -/
theorem toSpaces_map_comp_hom {A C : SpacesEtale B S hS X} (c : A ⟶ C) :
    (toSpaces B S hS X).map c ≫ ((inclusion B S hS X).obj C).hom =
      ((inclusion B S hS X).obj A).hom :=
  Over.w ((inclusion B S hS X).map c)

end AlgebraicGeometry.Space.SpacesEtale
