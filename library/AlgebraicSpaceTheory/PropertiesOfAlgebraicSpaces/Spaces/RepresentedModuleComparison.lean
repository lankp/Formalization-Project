/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedModuleComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Mathlib.CategoryTheory.Adjunction.Additive
public import SchemeTheory.Descent.AssociatedModule.RingedSite
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableEquivalence
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSite

/-!
# Modules on the small étale site of a representable algebraic space

## Main definitions

* `AlgebraicGeometry.Space.ringStructureSheaf`: the structure sheaf `V ↦ Γ(V, 𝒪_V)` of the small
  étale site of a presheaf over `S`, as a sheaf of rings.
* `AlgebraicGeometry.Space.representedStructureMap`: the homomorphism of structure sheaves along
  `representedSmallEtaleEquivalence`, from the sheaf of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedStructureMapInverse`: the homomorphism of structure sheaves
  along `representedSmallEtaleEquivalence`, from the sheaf of the scheme `U`.
* `AlgebraicGeometry.Space.representedModulePushforward`: the functor from modules on the small
  étale site of the scheme `U` to those on that of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedModuleRestriction`: the functor from modules on the small
  étale site of `yoneda.obj U` to those on that of the scheme `U`.
* `AlgebraicGeometry.Space.representedModulePushforwardObjUnitIso`: the functor
  `representedModulePushforward` sends the structure sheaf to the structure sheaf.
* `AlgebraicGeometry.Space.representedAssociatedModule`: the functor from modules on the scheme `U`
  to modules on the small étale site of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedAssociatedModuleObjUnitIso`: the functor
  `representedAssociatedModule` sends the structure sheaf to the structure sheaf.

## Main results

* `AlgebraicGeometry.SmallEtale.additive_restrictModule`: the restriction of modules from the small
  étale site of `T` to the Zariski site is additive.
* `AlgebraicGeometry.SmallEtale.additive_associatedModule`: the functor from `𝒪_T`-modules to
  modules on the small étale site of `T` is additive.
* `AlgebraicGeometry.Space.hasSheafCompose_smallEtale_forget₂_ringCat`: a sheaf of commutative rings
  on the small étale site is a sheaf of rings.
* `AlgebraicGeometry.Space.ringStructureSheaf_obj`: the presheaf of `ringStructureSheaf` is the
  structure presheaf.
* `AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_functor`: the functor
  `representedSmallEtaleEquivalence` is continuous.
* `AlgebraicGeometry.Space.isContinuous_representedSmallEtaleEquivalence_inverse`: the inverse of
  `representedSmallEtaleEquivalence` is continuous.
* `AlgebraicGeometry.Space.additive_representedModulePushforward`: the functor
  `representedModulePushforward` is additive.
* `AlgebraicGeometry.Space.additive_representedModuleRestriction`: the functor
  `representedModuleRestriction` is additive.
* `AlgebraicGeometry.Space.additive_representedAssociatedModule`: the functor
  `representedAssociatedModule` is additive.

## References

* [Stacks Project, Tag 03DU](https://stacks.math.columbia.edu/tag/03DU)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace SheafOfModules

variable {C : Type*} [Category* C] {D : Type*} [Category* D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}} [Functor.IsContinuous F J K]

end SheafOfModules

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (T : Scheme.{u}) (hT : B.Contains T)

/-- The restriction of modules from the small étale site of `T` to the Zariski site is additive. -/
instance additive_restrictModule : (restrictModule B T hT).Additive :=
  SheafOfModules.instAdditivePushforward _

/-- The functor from `𝒪_T`-modules to modules on the small étale site of `T` is additive. -/
instance additive_associatedModule : (associatedModule B T hT).Additive :=
  (associatedModuleAdjunction B T hT).left_adjoint_additive

end AlgebraicGeometry.SmallEtale

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A sheaf of commutative rings on the small étale site is a sheaf of rings. -/
instance hasSheafCompose_smallEtale_forget₂_ringCat :
    (SmallEtale.topology B S hS F).HasSheafCompose
      (forget₂ CommRingCat.{u} RingCat.{u}) :=
  letI : PreservesLimitsOfSize.{u, u + 1} (forget₂ CommRingCat.{u} RingCat.{u}) :=
    preservesLimitsOfSize_forget₂_commRingCat_ringCat
  hasSheafCompose_of_preservesLimitsOfSize _

/-- The structure sheaf `V ↦ Γ(V, 𝒪_V)` of the small étale site of a presheaf over `S`, as a sheaf
of rings. -/
noncomputable def ringStructureSheaf : Sheaf (SmallEtale.topology B S hS F) RingCat.{u} :=
  ⟨structurePresheaf B S hS F ⋙ forget₂ CommRingCat.{u} RingCat.{u},
    GrothendieckTopology.HasSheafCompose.isSheaf _ (structurePresheaf_isSheaf' B S hS F)⟩

/-- The presheaf of `ringStructureSheaf` is the structure presheaf. -/
@[simp]
theorem ringStructureSheaf_obj :
    (ringStructureSheaf B S hS F).obj =
      structurePresheaf B S hS F ⋙ forget₂ CommRingCat.{u} RingCat.{u} :=
  rfl

variable (U : BigFppfOver B S hS)

/-- The functor `representedSmallEtaleEquivalence` is continuous. -/
instance isContinuous_representedSmallEtaleEquivalence_functor :
    (representedSmallEtaleEquivalence B S hS U).functor.IsContinuous
      (SmallEtale.topology B S hS (yoneda.obj U))
      (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property) :=
  Functor.le_inducedTopology_iff.1 (representedSmallEtaleEquivalence_topology B S hS U).ge

/-- The inverse of `representedSmallEtaleEquivalence` is continuous. -/
instance isContinuous_representedSmallEtaleEquivalence_inverse :
    (representedSmallEtaleEquivalence B S hS U).inverse.IsContinuous
      (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
      (SmallEtale.topology B S hS (yoneda.obj U)) :=
  Functor.le_inducedTopology_iff.1
    (inducedTopology_symm_of_equivalence (representedSmallEtaleEquivalence B S hS U) _ _
      (representedSmallEtaleEquivalence_topology B S hS U)).ge

/-- The homomorphism of structure sheaves along `representedSmallEtaleEquivalence`, from the sheaf
of `yoneda.obj U`. -/
noncomputable def representedStructureMap :
    ringStructureSheaf B S hS (yoneda.obj U) ⟶
      ((representedSmallEtaleEquivalence B S hS U).functor.sheafPushforwardContinuous
          RingCat.{u} (SmallEtale.topology B S hS (yoneda.obj U))
          (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property)).obj
        (_root_.AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property) where
  hom := 𝟙 _

/-- The homomorphism `representedStructureMap` is the identity. -/
@[simp]
theorem representedStructureMap_hom :
    (representedStructureMap B S hS U).hom =
      𝟙 (structurePresheaf B S hS (yoneda.obj U) ⋙ forget₂ CommRingCat.{u} RingCat.{u}) :=
  rfl

/-- The homomorphism of structure sheaves along `representedSmallEtaleEquivalence`, from the sheaf
of the scheme `U`. -/
noncomputable def representedStructureMapInverse :
    _root_.AlgebraicGeometry.SmallEtale.structureSheaf (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⟶
      ((representedSmallEtaleEquivalence B S hS U).inverse.sheafPushforwardContinuous
          RingCat.{u}
          (_root_.AlgebraicGeometry.SmallEtale.topology (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property)
          (SmallEtale.topology B S hS (yoneda.obj U))).obj
        (ringStructureSheaf B S hS (yoneda.obj U)) where
  hom := 𝟙 _

/-- The functor from modules on the small étale site of the scheme `U` to those on that of
`yoneda.obj U`. -/
noncomputable def representedModulePushforward :
    SheafOfModules.{u} (_root_.AlgebraicGeometry.SmallEtale.structureSheaf
        (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property) ⥤
      SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj U)) :=
  SheafOfModules.pushforward.{u} (representedStructureMap B S hS U)

/-- The functor from modules on the small étale site of `yoneda.obj U` to those on that of the
scheme `U`. -/
noncomputable def representedModuleRestriction :
    SheafOfModules.{u} (ringStructureSheaf B S hS (yoneda.obj U)) ⥤
      SheafOfModules.{u} (_root_.AlgebraicGeometry.SmallEtale.structureSheaf
        (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property) :=
  SheafOfModules.pushforward.{u} (representedStructureMapInverse B S hS U)

/-- The functor `representedModulePushforward` is additive. -/
instance additive_representedModulePushforward :
    (representedModulePushforward B S hS U).Additive :=
  SheafOfModules.instAdditivePushforward _

/-- The functor `representedModuleRestriction` is additive. -/
instance additive_representedModuleRestriction :
    (representedModuleRestriction B S hS U).Additive :=
  SheafOfModules.instAdditivePushforward _

/-- The functor `representedModulePushforward` sends the structure sheaf to the structure sheaf. -/
noncomputable def representedModulePushforwardObjUnitIso :
    (representedModulePushforward B S hS U).obj (SheafOfModules.unit _) ≅
      SheafOfModules.unit (ringStructureSheaf B S hS (yoneda.obj U)) :=
  Iso.refl _

/-- The functor from modules on the scheme `U` to modules on the small étale site of `yoneda.obj U`.
-/
noncomputable def representedAssociatedModule
    (hF : IsAlgebraicSpace B S hS (yoneda.obj U)) :
    ((BigFppfOver.toScheme B S hS).obj U).Modules ⥤ Modules.{u, u} B S hS (yoneda.obj U) hF :=
  _root_.AlgebraicGeometry.SmallEtale.associatedModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
    representedModulePushforward B S hS U

/-- The functor `representedAssociatedModule` is additive. -/
instance additive_representedAssociatedModule
    (hF : IsAlgebraicSpace B S hS (yoneda.obj U)) :
    (representedAssociatedModule B S hS U hF).Additive :=
  inferInstanceAs ((_root_.AlgebraicGeometry.SmallEtale.associatedModule
    (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
      representedModulePushforward B S hS U).Additive)

/-- The functor `representedAssociatedModule` sends the structure sheaf to the structure sheaf. -/
noncomputable def representedAssociatedModuleObjUnitIso
    (hF : IsAlgebraicSpace B S hS (yoneda.obj U)) :
    (representedAssociatedModule B S hS U hF).obj
        (SheafOfModules.unit ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf) ≅
      SheafOfModules.unit (ringStructureSheaf B S hS (yoneda.obj U)) :=
  (representedModulePushforward B S hS U).mapIso
      (@asIso _ _ _ _ _ (_root_.AlgebraicGeometry.SmallEtale.isIso_pullbackObjUnitToUnit
        (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property)) ≪≫
    representedModulePushforwardObjUnitIso B S hS U

end AlgebraicGeometry.Space

end
