/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CurveFamilies.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Sober.Defs
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace

/-!
# Composition of morphisms of schemes as morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.schemeSpaceMap_comp`
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The morphism of algebraic spaces of a composition of morphisms of schemes is the composition of
their morphisms of algebraic spaces. -/
theorem schemeSpaceMap_comp {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {U V W : BigFppfOver B S hS} (f : U ⟶ V) (g : V ⟶ W) :
    schemeSpaceMap (f ≫ g) = schemeSpaceMap f ≫ schemeSpaceMap g :=
  ObjectProperty.hom_ext _ (yoneda.map_comp f g)

end AlgebraicGeometry
