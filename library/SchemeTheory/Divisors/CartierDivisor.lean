/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/CartierDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Jointly
public import Mathlib.Topology.LocallyConstant.Algebra
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.InjectiveSheavesRestrictOnto
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.DegreeOneFlasqueVanishing
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CohomologyPresheafLocallyZero
public import Preliminaries.CommutativeAlgebra.Category.Ring.UnitsFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.Injectives.Sheaves.Cohomology.Leray.LowDegreeSequence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOnSpaces.Glueing.MapGluing
public import Preliminaries.SheavesOnSpaces.Glueing.Sheaf
public import Preliminaries.SheavesOnSpaces.OpenImmersion.Restriction
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
import Preliminaries.Tags.StacksAttribute

/-!
# Cartier divisors

Let `𝒦_X` be the sheaf of total quotient rings of a scheme `X`. A Cartier divisor on `X` is a global
section of `𝒦_X^* / 𝒪_X^*`.

## Main definitions

* `AlgebraicGeometry.unitGroupPresheaf`: the presheaf of units of a sheaf of rings.
* `AlgebraicGeometry.unitGroupQuotientSheaf`: the quotient of the sheaves of units, for a morphism
  of sheaves of rings.
* `AlgebraicGeometry.Scheme.CartierDivisor`: the Cartier divisors of a scheme.

## References

* [Stacks Project, Tag 02AR](https://stacks.math.columbia.edu/tag/02AR)
* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry

variable {X : TopCat.{u}}

/-- Presheaves of abelian groups on a topological space have a sheafification. -/
local instance hasSheafifyAddCommGrpCat (Y : TopCat.{u}) :
    HasSheafify (Opens.grothendieckTopology Y) AddCommGrpCat.{u} :=
  hasSheafifyEssentiallySmallSite _ _

/-- The presheaf of units of a sheaf of commutative rings, written additively. -/
abbrev unitGroupPresheaf (F : TopCat.Sheaf CommRingCat.{u} X) :
    (Opens X)ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  F.obj ⋙ CommRingCat.unitsAddCommGrpFunctor

/-- The morphism of presheaves of units given by a morphism of sheaves of rings. -/
def unitGroupMap {F G : TopCat.Sheaf CommRingCat.{u} X} (f : F ⟶ G) :
    unitGroupPresheaf F ⟶ unitGroupPresheaf G :=
  Functor.whiskerRight f.hom CommRingCat.unitsAddCommGrpFunctor

/-- The cokernel of the morphism of sheaves of units given by a morphism of sheaves of rings. -/
def unitGroupQuotientSheaf {F G : TopCat.Sheaf CommRingCat.{u} X} (f : F ⟶ G) :
    TopCat.Sheaf AddCommGrpCat.{u} X :=
  (presheafToSheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}).obj
    (cokernel (unitGroupMap f))

/-- A Cartier divisor on a scheme `X` is a global section of `𝒦_X^* / 𝒪_X^*`. -/
@[stacks 02AR "cartier_divisor"]
abbrev Scheme.CartierDivisor (Y : Scheme.{u}) : Type u :=
  (unitGroupQuotientSheaf Y.toTotalQuotientSheaf).obj.obj (op ⊤)

end AlgebraicGeometry

end
