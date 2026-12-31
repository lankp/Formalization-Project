/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/CartierWeilDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.StalkFreeCover
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ExtensionByInitial
public import Preliminaries.Topology.Dimension.Codimension
public import SchemeTheory.Divisors.CartierDivisor
public import SchemeTheory.Divisors.ConstantGenericStalk
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.EffectiveCartierStalk.Stalkwise
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme

/-!
# Local equations of Cartier divisors

Let `𝒦_X` be the sheaf of total quotient rings of a scheme `X`. The units of `𝒦_X` map to `𝒦_X^* /
𝒪_X^*`, and this map is compatible with restriction, so that the restriction of a local equation of
a Cartier divisor is a local equation.

## Main definitions

* `AlgebraicGeometry.rawUnitGroupQuotientMap`: the map from the units to the quotient.

## Main results

* `AlgebraicGeometry.isLocallySurjective_toSheafify_addCommGrpCat`
* `AlgebraicGeometry.rawUnitGroupQuotientMap_app_map_eq`

## References

* [Stacks Project, Tag 02AR](https://stacks.math.columbia.edu/tag/02AR)
* [Stacks Project, Tag 0BE2](https://stacks.math.columbia.edu/tag/0BE2)
* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
* [Stacks Project, Tag 02OV](https://stacks.math.columbia.edu/tag/02OV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open TopCat.Presheaf.ExtensionByInitial (stalkSheafifyIso)

universe u

namespace AlgebraicGeometry

attribute [local instance] hasSheafifyAddCommGrpCat

section UnitGroupStalk

variable {X : TopCat.{u}}

/-- The map from the presheaf of units of `G` to the quotient of the sheaves of units, for a
morphism `F ⟶ G` of sheaves of rings. -/
def rawUnitGroupQuotientMap {F G : TopCat.Sheaf CommRingCat.{u} X} (f : F ⟶ G) :
    unitGroupPresheaf G ⟶ (unitGroupQuotientSheaf f).presheaf :=
  cokernel.π (unitGroupMap f) ≫
    toSheafify (Opens.grothendieckTopology X) (cokernel (unitGroupMap f))

/-- The map from a presheaf of abelian groups to its sheafification is locally surjective. -/
theorem isLocallySurjective_toSheafify_addCommGrpCat (F : TopCat.Presheaf AddCommGrpCat.{u} X) :
    TopCat.Presheaf.IsLocallySurjective (toSheafify (Opens.grothendieckTopology X) F) :=
  (TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks _).mpr fun y ↦ by
    have hiso := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso y AddCommGrpCat.{u} F
    have hepi : Epi ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map
        (toSheafify (Opens.grothendieckTopology X) F)) := by
      have := hiso
      infer_instance
    exact (AddCommGrpCat.epi_iff_surjective _).mp hepi

end UnitGroupStalk

section Order

variable {X : Scheme.{u}}

/-- The restriction of a local equation of a Cartier divisor is a local equation. -/
theorem rawUnitGroupQuotientMap_app_map_eq {U V : X.Opens} (hUV : U ≤ V) (τ : X.CartierDivisor)
    {v : (unitGroupPresheaf X.totalQuotientSheaf).obj (op V)}
    (hv : (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V) v =
      (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map
        (homOfLE (show V ≤ ⊤ from le_top)).op τ) :
    (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op U)
        ((unitGroupPresheaf X.totalQuotientSheaf).map (homOfLE hUV).op v) =
      (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map
        (homOfLE (show U ≤ ⊤ from le_top)).op τ := by
  have hnat : (rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op U)
        ((unitGroupPresheaf X.totalQuotientSheaf).map (homOfLE hUV).op v) =
      (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map (homOfLE hUV).op
        ((rawUnitGroupQuotientMap X.toTotalQuotientSheaf).app (op V) v) :=
    ConcreteCategory.congr_hom
      ((rawUnitGroupQuotientMap X.toTotalQuotientSheaf).naturality (homOfLE hUV).op) v
  have hcomp : (homOfLE (show V ≤ ⊤ from le_top)).op ≫ (homOfLE hUV).op =
      (homOfLE (show U ≤ ⊤ from le_top)).op := Subsingleton.elim _ _
  have hmc := ConcreteCategory.congr_hom
    ((unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map_comp
      (homOfLE (show V ≤ ⊤ from le_top)).op (homOfLE hUV).op) τ
  rw [hnat, hv]
  exact (((congrArg (fun m ↦ (unitGroupQuotientSheaf X.toTotalQuotientSheaf).presheaf.map m τ)
    hcomp).symm.trans hmc).trans (CategoryTheory.comp_apply _ _ τ)).symm

end Order

end AlgebraicGeometry

end
