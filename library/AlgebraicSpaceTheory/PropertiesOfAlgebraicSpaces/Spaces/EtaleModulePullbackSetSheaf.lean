/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleEtaleBaseChangeSetCube.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SectionsColimitDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackUnitStepTwo
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.ModulesOnSites.Sheaf.PullbackUnitGenerators
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne

/-!
# Étale pullback of modules and of the underlying sheaves of sets

Let `h : U ⟶ V` be an étale morphism of algebraic spaces.

## Main results

* `AlgebraicGeometry.Space.moduleSheafFunctor_unitSquare`: the forgetful functor from modules to
  sheaves of sets carries the unit of `h^* ⊣ h_*` to the unit of the adjunction for sheaves of sets.
* `AlgebraicGeometry.Space.mateEquiv_moduleSheafFunctor_modulePullbackIso`: the comparison of the
  left adjoints under the forgetful functor corresponds to the identity of the right adjoints.
* `AlgebraicGeometry.Space.pullbackScalarUnit_comp_moduleSheafFunctor_map_modulePullbackIso`: the
  isomorphism of `h^*` with étale restriction, on underlying sheaves of sets.

## References

* [Stacks Project, Tag 03CZ](https://stacks.math.columbia.edu/tag/03CZ)
* [Stacks Project, Tag 03D3](https://stacks.math.columbia.edu/tag/03D3)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.RingedToposModules DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.ToposPushforward
open DCAG.Sheaves.GradedAlgebraEssentiallySmall

universe u

namespace DCAG.Sheaves.RingedToposModules

universe w v uu

variable {C : Type uu} [Category.{v} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})]
  [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{w})]

omit [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})] in
/-- The restriction of scalars does not change the underlying morphism of sheaves of sets. -/
theorem moduleSheafFunctor_map_comp_restrictScalars {R R' : Sheaf J RingCat.{w}} (β : R ⟶ R')
    {N : SheafOfModules.{w} R} {N' N'' : SheafOfModules.{w} R'}
    (u : N ⟶ (SheafOfModules.restrictScalars β).obj N') (φ : N' ⟶ N'') :
    (Sheaf.moduleSheafFunctor R).map (u ≫ (SheafOfModules.restrictScalars β).map φ) =
      (Sheaf.moduleSheafFunctor R).map u ≫ (Sheaf.moduleSheafFunctor R').map φ :=
  (Sheaf.moduleSheafFunctor R).map_comp u ((SheafOfModules.restrictScalars β).map φ)

omit [J.HasSheafCompose (CategoryTheory.forget RingCat.{w})] in
/-- Let `a` be a morphism of modules and `b` a morphism of the underlying sheaves of sets that
agrees with `a` on sections. Then `b` underlies `a`. -/
theorem moduleSheafFunctor_map_eq_of_val_app {R : Sheaf J RingCat.{w}}
    {N N' : SheafOfModules.{w} R} (a : N ⟶ N')
    (b : Sheaf.moduleSheaf R N ⟶ Sheaf.moduleSheaf R N')
    (hb : ∀ (W : Cᵒᵖ) (x : N.val.obj W), a.val.app W x = b.hom.app W x) :
    (Sheaf.moduleSheafFunctor R).map a = b :=
  Sheaf.hom_ext_sections fun W x ↦ hb W x

end DCAG.Sheaves.RingedToposModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Single

variable {U V : AlgebraicSpaces B S hS} (h : U ⟶ V) (hh : IsEtale B S hS h.hom)

/-- The isomorphism of the inverse image of a module with its étale restriction is that of the
underlying sheaves of sets, on sections. -/
private theorem etaleModuleInverseImageIsoRestrictionTransport_hom_app_val_app
    (M : Modules.{u, u} B S hS V.1 V.2) (W : (SmallEtale B S hS U.1)ᵒᵖ)
    (x : ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
      (smallEtaleRingedToposHom B S hS h).toToposHom
      (structureRingSheaf B S hS V)).obj M).val.obj W) :
    ((etaleModuleInverseImageIsoRestrictionTransport B S hS h hh).hom.app M).val.app W x =
      ((smallToposMorphismTypeUInverseImageIso B S hS h hh).hom.app
        (moduleSetSheaf B S hS V M)).hom.app W x :=
  rfl

/-- The unit of the extension of scalars followed by the isomorphism of `h^* M` with the étale
restriction of `M` is the isomorphism of the inverse image with the étale restriction, on
sections. -/
private theorem extendScalarsFSharpAdjunction_unit_comp_val_app
    (M : Modules.{u, u} B S hS V.1 V.2) (W : (SmallEtale B S hS U.1)ᵒᵖ)
    (x : ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
      (smallEtaleRingedToposHom B S hS h).toToposHom
      (structureRingSheaf B S hS V)).obj M).val.obj W) :
    ((extendScalarsFSharpAdjunction B S hS h).unit.app
          ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
            (smallEtaleRingedToposHom B S hS h).toToposHom
            (structureRingSheaf B S hS V)).obj M) ≫
        (SheafOfModules.restrictScalars
          (smallEtaleRingedToposModulesHom B S hS h).fSharpInverseImage).map
            ((modulePullbackIsoEtaleModulePullback B S hS h hh).hom.app M)).val.app W x =
      ((smallToposMorphismTypeUInverseImageIso B S hS h hh).hom.app
        (moduleSetSheaf B S hS V M)).hom.app W x :=
  (modulePullbackIsoEtaleModulePullback_unit_app B S hS h hh M W x).trans
    (etaleModuleInverseImageIsoRestrictionTransport_hom_app_val_app B S hS h hh M W x)

/-- The map `h⁻¹ M ⟶ h^* M` followed by the isomorphism of `h^* M` with the étale restriction of `M`
is the isomorphism of the inverse image with the étale restriction, on underlying sheaves of
sets. -/
theorem pullbackScalarUnit_comp_moduleSheafFunctor_map_modulePullbackIso
    (M : Modules.{u, u} B S hS V.1 V.2) :
    pullbackScalarUnit (smallEtaleRingedToposHom B S hS h) M ≫
        (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map
          ((modulePullbackIsoEtaleModulePullback B S hS h hh).hom.app M) =
      (smallToposMorphismTypeUInverseImageIso B S hS h hh).hom.app
        (moduleSetSheaf B S hS V M) :=
  (moduleSheafFunctor_map_comp_restrictScalars
      (smallEtaleRingedToposModulesHom B S hS h).fSharpInverseImage
      ((extendScalarsFSharpAdjunction B S hS h).unit.app
        ((inverseImageModules.{u, u, u, u + 1, u, u + 1}
          (smallEtaleRingedToposHom B S hS h).toToposHom (structureRingSheaf B S hS V)).obj M))
      ((modulePullbackIsoEtaleModulePullback B S hS h hh).hom.app M)).symm.trans
    (moduleSheafFunctor_map_eq_of_val_app.{u, u, u + 1} _ _
      (extendScalarsFSharpAdjunction_unit_comp_val_app B S hS h hh M))

/-- The unit `M ⟶ h_* h^* M` followed by the direct image of the isomorphism of `h^* M` with the
étale restriction of `M` is the unit for sheaves of sets. -/
private theorem moduleSheafFunctor_map_etaleUnit_tailSet
    (M : Modules.{u, u} B S hS V.1 V.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS V)).map
          ((modulePullbackAdjunction B S hS h).unit.app M) ≫
        (smallEtaleDirectImage B S hS h).map
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map
            ((modulePullbackIsoEtaleModulePullback B S hS h hh).hom.app M)) =
      (smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
        (moduleSetSheaf B S hS V M) :=
  (congrArg
        (fun p ↦ p ≫ (smallEtaleDirectImage B S hS h).map
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map
            ((modulePullbackIsoEtaleModulePullback B S hS h hh).hom.app M)))
        ((moduleSheafFunctor_map_modulePullbackAdjunction_unit_app B S hS h M).trans
          ((smallToposMorphismTypeU B S hS h).adj.homEquiv_unit _ _ _))).trans
    ((Category.assoc _ _ _).trans
      ((congrArg
            (fun q ↦ (smallToposMorphismTypeU B S hS h).adj.unit.app
              (moduleSetSheaf B S hS V M) ≫ q)
            ((((smallEtaleDirectImage B S hS h).map_comp _ _).symm).trans
              (congrArg (smallEtaleDirectImage B S hS h).map
                (pullbackScalarUnit_comp_moduleSheafFunctor_map_modulePullbackIso
                  B S hS h hh M)))).trans
        (Adjunction.unit_leftAdjointUniq_hom_app (smallToposMorphismTypeU B S hS h).adj
          (smallEtaleSetRestrictionAdjunction B S hS h hh) (moduleSetSheaf B S hS V M))))

/-- The direct images of the isomorphism of `h^* M` with the étale restriction of `M` and of its
inverse are inverse to each other on underlying sheaves of sets. -/
private theorem smallEtaleDirectImage_map_moduleSheafFunctor_map_hom_inv_id
    (M : Modules.{u, u} B S hS V.1 V.2) :
    (smallEtaleDirectImage B S hS h).map
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map
            ((modulePullbackIsoEtaleModulePullback B S hS h hh).hom.app M)) ≫
        (smallEtaleDirectImage B S hS h).map
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map
            ((modulePullbackIsoEtaleModulePullback B S hS h hh).inv.app M)) =
      CategoryStruct.id ((smallEtaleDirectImage B S hS h).obj
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).obj
          ((modulePullback B S hS h).obj M))) :=
  (((smallEtaleDirectImage B S hS h).map_comp _ _).symm.trans
        (congrArg (smallEtaleDirectImage B S hS h).map
          (((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map_comp _ _).symm.trans
            (congrArg (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map
              ((modulePullbackIsoEtaleModulePullback B S hS h hh).hom_inv_id_app M))))).trans
    ((congrArg (smallEtaleDirectImage B S hS h).map
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map_id
            ((modulePullback B S hS h).obj M))).trans
      ((smallEtaleDirectImage B S hS h).map_id _))

/-- The unit for sheaves of sets followed by the direct image of the isomorphism of the étale
restriction of `M` with `h^* M` underlies the unit `M ⟶ h_* h^* M`. -/
theorem moduleSheafFunctor_unitSquare (M : Modules.{u, u} B S hS V.1 V.2) :
    (smallEtaleSetRestrictionAdjunction B S hS h hh).unit.app
          (moduleSetSheaf B S hS V M) ≫
        (smallEtaleDirectImage B S hS h).map
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map
            ((modulePullbackIsoEtaleModulePullback B S hS h hh).inv.app M)) =
      (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS V)).map
        ((modulePullbackAdjunction B S hS h).unit.app M) :=
  (congrArg
        (fun p ↦ p ≫ (smallEtaleDirectImage B S hS h).map
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)).map
            ((modulePullbackIsoEtaleModulePullback B S hS h hh).inv.app M)))
        (moduleSheafFunctor_map_etaleUnit_tailSet B S hS h hh M).symm).trans
    ((Category.assoc _ _ _).trans
      ((congrArg
            (fun q ↦ (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS V)).map
              ((modulePullbackAdjunction B S hS h).unit.app M) ≫ q)
            (smallEtaleDirectImage_map_moduleSheafFunctor_map_hom_inv_id
              B S hS h hh M)).trans
        (Category.comp_id _)))

/-- Under the adjunctions between pullback and direct image for modules and for sheaves of sets, the
comparison of the pullbacks corresponds to the identity of the direct images. -/
theorem mateEquiv_moduleSheafFunctor_modulePullbackIso :
    mateEquiv (modulePullbackAdjunction B S hS h)
        (smallEtaleSetRestrictionAdjunction B S hS h hh)
        (TwoSquare.mk (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS V))
          (modulePullback B S hS h) (smallEtaleSetRestriction B S hS h hh)
          (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U))
          (Functor.whiskerRight (modulePullbackIsoEtaleModulePullback B S hS h hh).inv
            (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U)))) =
      TwoSquare.mk (modulePushforward B S hS h)
        (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS U))
        (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS V))
        (smallEtaleDirectImage B S hS h)
        (CategoryStruct.id (modulePushforward B S hS h ⋙
          Sheaf.moduleSheafFunctor (structureRingSheaf B S hS V))) :=
 by
  refine mateEquiv_eq_of_unit _ _ _ _ fun M ↦ ?_
  exact (moduleSheafFunctor_unitSquare B S hS h hh M).trans (Category.comp_id _).symm

end Single

section Comp

variable {X Y Z : AlgebraicSpaces B S hS}

/-- The forgetful functor carries the transport of the direct image of modules along an equality of
morphisms to that of sheaves of sets. -/
theorem moduleSheafFunctor_map_eqToHom_modulePushforward_app {k k' : X ⟶ Z} (w : k = k')
    (F : Modules.{u, u} B S hS X.1 X.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map
        ((eqToHom (congrArg (fun m : X ⟶ Z ↦ modulePushforward B S hS m) w)).app F) =
      (eqToHom (congrArg (fun m : X ⟶ Z ↦ smallEtaleDirectImage B S hS m) w)).app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X)).obj F) := by
  subst w
  exact (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map_id _

end Comp

end AlgebraicGeometry.Space
