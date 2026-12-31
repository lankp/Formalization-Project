/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedModuleSingle.Defs

/-!
# The inverse image of a module of a scheme on an algebraic space

Let `c : X ⟶ W` be a morphism from an algebraic space to a scheme of the site and `w : W ⟶ V` a
morphism of schemes.  This file defines the inverse image on `X` of a module on `V`, as an object of
`D(X)`; it holds definitions only.

## Main definitions

* `DCAG.AlgebraicSpace.schemeModule`: the inverse image `Lc^*(w^*M)` of `M` on `X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space RingedSpaceModuleAdjunction

namespace DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} {W : BigFppfOver B S hS} (c : X ⟶ schemeSpace W)
  {V : Scheme.{u}} (w : (BigFppfOver.toScheme B S hS).obj W ⟶ V)

/-- The derived inverse image `Lc^*` on an algebraic space `X` of the module `w^*M`, placed in
degree zero on `W`, for a module `M` on a scheme `V` and morphisms `c : X ⟶ W` and `w : W ⟶ V` with
a scheme `W` of the site. -/
def schemeModule (M : SheafOfModules.{u} (structureSheafRing V.toRingedSpace)) : D B S hS X :=
  (pull c).obj (representedModuleSingle W ((modulePullback w.toLRSHom.toShHom).obj M))

end DCAG.AlgebraicSpace
