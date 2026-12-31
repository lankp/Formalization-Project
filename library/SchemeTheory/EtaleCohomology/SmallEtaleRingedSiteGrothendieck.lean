/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/SmallEtaleRingedSiteGrothendieck.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.ModulesOnSites.Sheaf.GrothendieckAbelianEssentiallySmall
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSiteInternalHom

/-!
# Étale sheaves of modules form a Grothendieck abelian category

## Main results

* `AlgebraicGeometry.SmallEtale.isGrothendieckAbelian_sheafOfModules`: sheaves of modules over a
  sheaf of rings on the small étale site form a Grothendieck abelian category.

## References

* [Stacks Project, Tag 07A5](https://stacks.math.columbia.edu/tag/07A5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Sheaves of modules over a sheaf of rings on the small étale site form a Grothendieck abelian
category. -/
instance SmallEtale.isGrothendieckAbelian_sheafOfModules
    (R : Sheaf (SmallEtale.topology B S hS) RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) :=
  SheafOfModules.isGrothendieckAbelian_of_essentiallySmall (R := R)

/-- `SmallEtale.isGrothendieckAbelian_sheafOfModules` for the site of `smallEtaleRingedSite`. -/
instance smallEtaleRingedSite_isGrothendieckAbelian
    (R : Sheaf (smallEtaleRingedSite B S hS).J RingCat.{u}) :
    IsGrothendieckAbelian.{u} (SheafOfModules.{u} R) :=
  SheafOfModules.isGrothendieckAbelian_of_essentiallySmall (R := R)

end AlgebraicGeometry
