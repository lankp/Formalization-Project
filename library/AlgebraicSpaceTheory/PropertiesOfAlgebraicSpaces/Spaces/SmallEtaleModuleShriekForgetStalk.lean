/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleShriekForgetStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleExtensionByZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleExtensionByZeroForget
public import Preliminaries.ModulesOnSites.Sheaf.LowerShriekForgetCounit

/-!
# The stalks of an extension by zero of modules

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`. The extensions by zero along `f`
of modules and of abelian sheaves agree ([Stacks, Tag 0798]). This isomorphism is compatible with
the counits, so that questions about the stalks of `f_!` for modules reduce to abelian sheaves.

## Main definitions

* `AlgebraicGeometry.Space.etaleModuleShriekForgetIso`: the abelian sheaf of `f_!M` is the extension
  by zero of that of `M`.

## Main results

* `AlgebraicGeometry.Space.etaleModuleShriekForgetIso_hom_app_comp_counit`: compatibility with the
  counits.
* `AlgebraicGeometry.Space.isIso_sheafFiber_toSheaf_etaleModuleCounit`,
  `AlgebraicGeometry.Space.isZero_sheafFiber_toSheaf_etaleModuleShriek`,
  `AlgebraicGeometry.Space.isIso_sheafFiber_toSheaf_etaleModuleShriek_map`: the consequences for
  stalks.

## References

* [Stacks Project, Tag 0798](https://stacks.math.columbia.edu/tag/0798)
* [Stacks Project, Tag 0797](https://stacks.math.columbia.edu/tag/0797)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hf : IsEtale B S hS f.hom)

/-- The comparison of the extensions by zero of modules and of abelian sheaves, as an isomorphism
between the functors in which the general comparison is stated. -/
def etaleModuleShriekForgetIsoRaw :=
  asIso (DCAG.SheafOfModules.lowerShriekForgetComparison.{u, u}
    (smallEtalePostcomp B S hS f hf)
    (DCAG.SheafOfModules.structureMap (SmallEtale.topology B S hS X.1)
      (SmallEtale.topology B S hS Y.1) (smallEtalePostcomp B S hS f hf)
      (structureRingSheaf B S hS Y)))

/-- The abelian sheaf underlying the extension by zero of an `𝒪_X`-module along an étale morphism is
the extension by zero of the underlying abelian sheaf. This is `etaleModuleShriekForgetIsoRaw`, with
the functors and the structure sheaves written as elsewhere for algebraic spaces. -/
@[stacks 0798 "extension by zero of modules and of abelian sheaves, for an étale morphism"]
def etaleModuleShriekForgetIso :
    SheafOfModules.toSheaf (structureRingSheaf B S hS X) ⋙
        abelianEtaleExtensionByZero B S hS f hf ≅
      etaleModuleLowerShriek B S hS f hf ⋙
        SheafOfModules.toSheaf (structureRingSheaf B S hS Y) where
  hom := (etaleModuleShriekForgetIsoRaw B S hS f hf).hom
  inv := (etaleModuleShriekForgetIsoRaw B S hS f hf).inv
  hom_inv_id := (etaleModuleShriekForgetIsoRaw B S hS f hf).hom_inv_id
  inv_hom_id := (etaleModuleShriekForgetIsoRaw B S hS f hf).inv_hom_id

/-- The isomorphism `etaleModuleShriekForgetIso` is the general comparison
`DCAG.SheafOfModules.lowerShriekForgetComparison` of the extensions of modules and of abelian
sheaves. -/
theorem etaleModuleShriekForgetIso_hom :
    (etaleModuleShriekForgetIso B S hS f hf).hom =
      DCAG.SheafOfModules.lowerShriekForgetComparison.{u, u}
        (smallEtalePostcomp B S hS f hf)
        (DCAG.SheafOfModules.structureMap (SmallEtale.topology B S hS X.1)
          (SmallEtale.topology B S hS Y.1) (smallEtalePostcomp B S hS f hf)
          (structureRingSheaf B S hS Y)) :=
  rfl

/-- The isomorphism `etaleModuleShriekForgetIso` carries the counit of the extension by zero of
modules to that of abelian sheaves. -/
@[stacks 0798 "the comparison on counits, for an étale morphism"]
theorem etaleModuleShriekForgetIso_hom_app_comp_counit
    (N : Modules.{u, u} B S hS Y.1 Y.2) :
    (etaleModuleShriekForgetIso B S hS f hf).hom.app
          ((etaleModulePullback.{u, u} B S hS f hf).obj N) ≫
        (SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
          ((etaleModuleLowerShriekAdjunction B S hS f hf).counit.app N) =
      (abelianEtaleExtensionByZeroAdjunction B S hS f hf).counit.app
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj N) := by
  rw [etaleModuleShriekForgetIso_hom]
  exact DCAG.SheafOfModules.lowerShriekForgetComparison_app_comp_counit.{u, u}
    (smallEtalePostcomp B S hS f hf)
    (DCAG.SheafOfModules.structureMap (SmallEtale.topology B S hS X.1)
      (SmallEtale.topology B S hS Y.1) (smallEtalePostcomp B S hS f hf)
      (structureRingSheaf B S hS Y)) N

variable (x : GeometricPoint B S hS Y.1)

/-- The stalks of `etaleModuleShriekForgetIso` are isomorphisms. -/
private theorem isIso_sheafFiber_map_etaleModuleShriekForgetIso_hom_app
    (x : GeometricPoint B S hS Y.1) (M : Modules.{u, u} B S hS X.1 X.2) :
    IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((etaleModuleShriekForgetIso B S hS f hf).hom.app M)) :=
  Iso.isIso_hom (((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber
    (A := AddCommGrpCat.{u})).mapIso ((etaleModuleShriekForgetIso B S hS f hf).app M))

/-- The stalk of the counit of the extension by zero of modules is an isomorphism if that for
abelian sheaves is. -/
theorem isIso_sheafFiber_toSheaf_etaleModuleCounit (N : Modules.{u, u} B S hS Y.1 Y.2)
    (h : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((abelianEtaleExtensionByZeroAdjunction B S hS f hf).counit.app
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj N)))) :
    IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
        ((etaleModuleLowerShriekAdjunction B S hS f hf).counit.app N))) := by
  have hcmpiso : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((etaleModuleShriekForgetIso B S hS f hf).hom.app
        ((etaleModulePullback.{u, u} B S hS f hf).obj N))) :=
    isIso_sheafFiber_map_etaleModuleShriekForgetIso_hom_app B S hS f hf x _
  have hc := congrArg
    ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber (A := AddCommGrpCat.{u})).map
    (etaleModuleShriekForgetIso_hom_app_comp_counit B S hS f hf N)
  rw [Functor.map_comp] at hc
  have hcomp : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
        ((etaleModuleShriekForgetIso B S hS f hf).hom.app
          ((etaleModulePullback.{u, u} B S hS f hf).obj N)) ≫
      (etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
          ((etaleModuleLowerShriekAdjunction B S hS f hf).counit.app N))) := by
    rw [hc]
    exact h
  exact IsIso.of_isIso_comp_left
    ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((etaleModuleShriekForgetIso B S hS f hf).hom.app
        ((etaleModulePullback.{u, u} B S hS f hf).obj N)))
    ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
        ((etaleModuleLowerShriekAdjunction B S hS f hf).counit.app N)))

/-- The stalk of the extension by zero of a module is zero if that of the underlying abelian sheaf
is. -/
theorem isZero_sheafFiber_toSheaf_etaleModuleShriek (M : Modules.{u, u} B S hS X.1 X.2)
    (h : IsZero ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.obj
      ((abelianEtaleExtensionByZero B S hS f hf).obj
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).obj M)))) :
    IsZero ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.obj
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).obj
        ((etaleModuleLowerShriek B S hS f hf).obj M))) :=
  IsZero.of_iso h
    (((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber (A := AddCommGrpCat.{u})).mapIso
      ((etaleModuleShriekForgetIso B S hS f hf).app M)).symm

/-- The stalk of the extension by zero of a morphism of modules is an isomorphism if that of the
underlying morphism of abelian sheaves is. -/
theorem isIso_sheafFiber_toSheaf_etaleModuleShriek_map
    {M M' : Modules.{u, u} B S hS X.1 X.2} (α : M ⟶ M')
    (h : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((abelianEtaleExtensionByZero B S hS f hf).map
        ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α)))) :
    IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
        ((etaleModuleLowerShriek B S hS f hf).map α))) := by
  have := h
  have hM : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((etaleModuleShriekForgetIso B S hS f hf).hom.app M)) :=
    isIso_sheafFiber_map_etaleModuleShriekForgetIso_hom_app B S hS f hf x _
  have hM' : IsIso ((etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
      ((etaleModuleShriekForgetIso B S hS f hf).hom.app M')) :=
    isIso_sheafFiber_map_etaleModuleShriekForgetIso_hom_app B S hS f hf x _
  have hnat0 : (abelianEtaleExtensionByZero B S hS f hf).map
          ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α) ≫
        (etaleModuleShriekForgetIso B S hS f hf).hom.app M' =
      (etaleModuleShriekForgetIso B S hS f hf).hom.app M ≫
        (SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
          ((etaleModuleLowerShriek B S hS f hf).map α) :=
    (etaleModuleShriekForgetIso B S hS f hf).hom.naturality α
  have hnat : (etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
          ((abelianEtaleExtensionByZero B S hS f hf).map
            ((SheafOfModules.toSheaf (structureRingSheaf B S hS X)).map α)) ≫
        (etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
          ((etaleModuleShriekForgetIso B S hS f hf).hom.app M') =
      (etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
          ((etaleModuleShriekForgetIso B S hS f hf).hom.app M) ≫
        (etaleSitePoint B S hS Y.1 x Y.2).sheafFiber.map
          ((SheafOfModules.toSheaf (structureRingSheaf B S hS Y)).map
            ((etaleModuleLowerShriek B S hS f hf).map α)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hnat0]
  exact IsIso.of_isIso_fac_left hnat.symm

end AlgebraicGeometry.Space

end
