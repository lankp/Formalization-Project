/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/WeaklyAssociatedInjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeSpaceMapComp
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import SchemeTheory.Descent.Germs.FiberDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
import Mathlib.CategoryTheory.Comma.LocallySmall

/-!
# The map of stalks given by a morphism of modules

## Main definitions

* `DCAG.moduleStalkLargeAddMap` is the map of stalks at a point of a site given by a morphism of
  sheaves of modules, on the underlying additive groups.
* `AlgebraicGeometry.Space.geometricModuleStalkMap` is the map `F_x̄ → G_x̄` of stalks at a
  geometric point of an algebraic space given by a morphism of `𝒪_X`-modules.
* `AlgebraicGeometry.Space.smallEtaleModulesAbelian` is the abelian structure of the category of
  `𝒪_X`-modules.

## Main results

* `DCAG.moduleStalkLargeAddMap_germ` and `AlgebraicGeometry.Space.geometricModuleStalkMap_germ`: the
  map takes the germ of a section to the germ of its image.

## References

* [Stacks Project, Tag 0CUR](https://stacks.math.columbia.edu/tag/0CUR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m v w t

attribute [local instance] FinallySmall.preservesColimitsOfShape_of_isFiltered

namespace DCAG

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
  {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-! ### The map of stalks at a point of a site -/

/-- A morphism of sheaves of modules, on the underlying presheaves of abelian groups with sections
in the universe of the stalk. -/
noncomputable def liftedSectionMap {F₁ F₂ : SheafOfModules.{m} (commRingSheafToRingSheaf O)}
    (α : F₁ ⟶ F₂) : liftedSectionPresheaf.{m} O F₁ ⟶ liftedSectionPresheaf.{m} O F₂ :=
  Functor.whiskerRight ((PresheafOfModules.toPresheaf _).map α.val) AddCommGrpCat.uliftFunctor.{w}

/-- The map of stalks at a point `p` of a site given by a morphism of sheaves of modules, on the
underlying additive groups. -/
noncomputable def moduleStalkLargeAddMap
    {F₁ F₂ : SheafOfModules.{m} (commRingSheafToRingSheaf O)} (α : F₁ ⟶ F₂) :
    moduleStalkLarge.{m} p O F₁ →+ moduleStalkLarge.{m} p O F₂ :=
  (moduleStalkLargeFinalIso.{m} p O F₂).inv.hom.comp
    ((p.presheafFiber.map (liftedSectionMap.{m} O α)).hom.comp
      (moduleStalkLargeFinalIso.{m} p O F₁).hom.hom)

/-- The map of stalks takes the germ of a section to the germ of its image. -/
theorem moduleStalkLargeAddMap_germ
    {F₁ F₂ : SheafOfModules.{m} (commRingSheafToRingSheaf O)} (α : F₁ ⟶ F₂)
    (U : C) (x : p.fiber.obj U) (s : F₁.val.obj (op U)) :
    moduleStalkLargeAddMap.{m} p O α (moduleStalkLargeGerm p O F₁ U x s) =
      moduleStalkLargeGerm p O F₂ U x ((α.val.app (op U)).hom s) := by
  refine Eq.trans (congrArg (fun z ↦ (moduleStalkLargeFinalIso.{m} p O F₂).inv
      (p.presheafFiber.map (liftedSectionMap.{m} O α) z))
    (Iso.inv_hom_id_apply (moduleStalkLargeFinalIso.{m} p O F₁)
      (p.toPresheafFiber U x (liftedSectionPresheaf.{m} O F₁) (ULift.up s)))) ?_
  exact congrArg (fun z ↦ (moduleStalkLargeFinalIso.{m} p O F₂).inv z)
    (p.toPresheafFiber_naturality_apply (liftedSectionMap.{m} O α) U x (ULift.up s))

end DCAG

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

/-! ### The map of geometric stalks -/

variable (x : GeometricPoint B S hS X.1)

/-- The map `F_x̄ → G_x̄` of geometric stalks given by a morphism `φ : F ⟶ G` of `𝒪_X`-modules, on
the underlying additive groups. -/
noncomputable def geometricModuleStalkMap {F G : Modules.{u, m} B S hS X.1 X.2} (φ : F ⟶ G) :
    geometricModuleStalk B S hS X x F →+ geometricModuleStalk B S hS X x G :=
  (geometricModuleStalkAddEquiv B S hS X x G).toAddMonoidHom.comp
    ((DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O φ).comp
      (geometricModuleStalkAddEquiv B S hS X x F).symm.toAddMonoidHom)

/-- The map of geometric stalks takes the germ of a section to the germ of its image. -/
theorem geometricModuleStalkMap_germ {F G : Modules.{u, m} B S hS X.1 X.2} (φ : F ⟶ G)
    (N : SmallEtaleNeighborhood x) (s : F.val.obj (op N.chart)) :
    geometricModuleStalkMap B S hS X x φ (geometricModuleStalkGerm B S hS X x F N s) =
      geometricModuleStalkGerm B S hS X x G N ((φ.val.app (op N.chart)).hom s) :=
  congrArg (geometricModuleStalkAddEquiv B S hS X x G)
    ((congrArg _ ((geometricModuleStalkAddEquiv B S hS X x F).symm_apply_apply _)).trans
      (DCAG.moduleStalkLargeAddMap_germ (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O φ N.chart ⟨N.point, N.point_comp⟩ s))

/-! ### The abelian structure -/

/-- The abelian structure of the category of `𝒪_X`-modules with sections in the universe of the
schemes. It is the one instance search finds; beside some imports the search fails on a universe
constraint. -/
@[instance_reducible]
noncomputable def smallEtaleModulesAbelian :
    Abelian (Modules.{u, u} B S hS X.1 X.2) :=
  @SheafOfModules.instAbelian _ _ _ _ (smallEtaleRingedSite_hasSheafify B S hS X.1 X.2)
    (smallEtaleRingedSite_wEqualsLocallyBijective B S hS X.1 X.2)

end AlgebraicGeometry.Space

end
