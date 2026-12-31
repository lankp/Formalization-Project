/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealSheafRestrict/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.SheavesOfModules.ClosedImmersion.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Restriction of an ideal sheaf along an open immersion

For a morphism of schemes `f` let `I(f)` be its ideal sheaf, the kernel of `𝒪 ⟶ f_* 𝒪`. For an open
immersion `j : U ⟶ V` and a morphism `k : Z ⟶ U` there is an isomorphism `j^* I(k ≫ j) ≅ I(k)`,
compatible with the inclusions into the structure sheaves.

## Main definitions

* `DCAG.IdealSheafRestrict.unitModule`: the structure sheaf of a scheme as a module.
* `DCAG.IdealSheafRestrict.structureMap`: the morphism of modules `𝒪_B ⟶ f_* 𝒪_A` of `f : A ⟶ B`.
* `DCAG.IdealSheafRestrict.restrictKernelStructureMapIso`,
  `DCAG.IdealSheafRestrict.pullbackKernelStructureMapIso`: the isomorphism for restriction and for
  the pullback of modules on schemes.
* `DCAG.IdealSheafRestrict.pullbackIdealSheafIso`: the isomorphism for the pullback along the
  morphism of ringed spaces.

## Main results

* `DCAG.IdealSheafRestrict.restrictKernelStructureMapIso_hom_comp_ι`,
  `DCAG.IdealSheafRestrict.pullbackKernelStructureMapIso_hom_comp_ι`,
  `DCAG.IdealSheafRestrict.pullbackIdealSheafIso_hom_comp_ι`: compatibility with the inclusions.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.IdealSheafRestrict

variable {U V Z : Scheme.{u}}

/-! ### The structure sheaf as a module, and the structure-sheaf map -/

/-- The structure sheaf of a scheme as a module over itself. -/
noncomputable def unitModule (X : Scheme.{u}) : X.Modules :=
  SheafOfModules.unit X.ringCatSheaf

/-- The morphism of `𝒪_B`-modules `𝒪_B ⟶ f_* 𝒪_A` of a morphism of schemes `f : A ⟶ B`. Its kernel
is the ideal sheaf of `f`. -/
noncomputable def structureMap {A B : Scheme.{u}} (f : A ⟶ B) :
    unitModule B ⟶ (Scheme.Modules.pushforward f).obj (unitModule A) :=
  SheafOfModules.unitToPushforwardObjUnit (structureSheafHom f.toLRSHom.toShHom)

/-- The morphism `𝒪_C ⟶ (f ≫ g)_* 𝒪_A` with target `g_* (f_* 𝒪_A)`. -/
noncomputable def structureMapComp {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    unitModule C ⟶ (Scheme.Modules.pushforward g).obj
      ((Scheme.Modules.pushforward f).obj (unitModule A)) :=
  structureMap (f ≫ g)

/-! ### The square -/

/-- Over an open `W` of `U`, the map on sections of `k ≫ j` on the image of `W` is the map on
sections of `k` on `W`, up to the isomorphism `AlgebraicGeometry.Scheme.Hom.appIso`. -/
theorem appIso_hom_comp_app (j : U ⟶ V) [IsOpenImmersion j] (k : Z ⟶ U) (W : U.Opens) :
    (k ≫ j).app (j ''ᵁ W) ≫ Z.presheaf.map ((Opens.map k.base).map
        (eqToHom (j.preimage_image_eq W).symm)).op =
      (j.appIso W).hom ≫ k.app W := by
  rw [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE k, Scheme.Hom.appLE_comp_appLE,
    Scheme.Hom.appLE]
  rfl

/-- The restriction of the structure sheaf of `V` along an open immersion `j : U ⟶ V` is the
structure sheaf of `U`. -/
noncomputable def restrictUnitModuleIso (j : U ⟶ V) [IsOpenImmersion j] :
    (Scheme.Modules.restrictFunctor j).obj (unitModule V) ≅ unitModule U :=
  Scheme.Modules.restrictUnitIso j

/-- Over an open `W`, `restrictUnitModuleIso` is `AlgebraicGeometry.Scheme.Hom.appIso`. -/
theorem restrictUnitModuleIso_hom_app (j : U ⟶ V) [IsOpenImmersion j] (W : U.Opens)
    (x : Γ(V, j ''ᵁ W)) :
    (restrictUnitModuleIso j).hom.app W x = (j.appIso W).hom x :=
  rfl

/-- The restriction along `j` of `j_* (k_* 𝒪_Z)` is `k_* 𝒪_Z`. -/
noncomputable def restrictPushforwardIso (j : U ⟶ V) [IsOpenImmersion j] (k : Z ⟶ U) :
    (Scheme.Modules.restrictFunctor j).obj
        ((Scheme.Modules.pushforward j).obj
          ((Scheme.Modules.pushforward k).obj (unitModule Z))) ≅
      (Scheme.Modules.pushforward k).obj (unitModule Z) :=
  asIso ((Scheme.Modules.restrictAdjunction j).counit.app
    ((Scheme.Modules.pushforward k).obj (unitModule Z)))

/-- The restriction along `j` of the morphism `𝒪_V ⟶ (k ≫ j)_* 𝒪_Z` is the morphism `𝒪_U ⟶ k_* 𝒪_Z`,
up to the isomorphisms `restrictUnitModuleIso` and `restrictPushforwardIso`. -/
theorem restrictStructureMapSquare (j : U ⟶ V) [IsOpenImmersion j] (k : Z ⟶ U) :
    (Scheme.Modules.restrictFunctor j).map (structureMapComp k j) ≫
        (restrictPushforwardIso j k).hom =
      (restrictUnitModuleIso j).hom ≫ structureMap k := by
  ext W x
  exact congr($(appIso_hom_comp_app j k W) x)

/-! ### Left exactness of restriction, and the isomorphism of ideal sheaves -/

/-- The restriction along `j` of the ideal sheaf of `k ≫ j` is the ideal sheaf of `k`. -/
noncomputable def restrictKernelStructureMapIso (j : U ⟶ V) [IsOpenImmersion j] (k : Z ⟶ U) :
    (Scheme.Modules.restrictFunctor j).obj (kernel (structureMapComp k j)) ≅
      kernel (structureMap k) :=
  (PreservesKernel.iso (Scheme.Modules.restrictFunctor j) (structureMapComp k j)).trans
    (kernel.mapIso ((Scheme.Modules.restrictFunctor j).map (structureMapComp k j))
      (structureMap k) (restrictUnitModuleIso j) (restrictPushforwardIso j k)
      (restrictStructureMapSquare j k))

/-- The isomorphism `restrictKernelStructureMapIso` is compatible with the inclusions of the ideal
sheaves into the structure sheaves. -/
theorem restrictKernelStructureMapIso_hom_comp_ι (j : U ⟶ V) [IsOpenImmersion j]
    (k : Z ⟶ U) :
    (restrictKernelStructureMapIso j k).hom ≫ kernel.ι (structureMap k) =
      (Scheme.Modules.restrictFunctor j).map (kernel.ι (structureMapComp k j)) ≫
        (restrictUnitModuleIso j).hom := by
  rw [restrictKernelStructureMapIso, Iso.trans_hom, Category.assoc, kernel.mapIso_hom,
    kernel.lift_ι, ← Category.assoc, PreservesKernel.iso_hom, kernelComparison_comp_ι]

/-! ### The pullback form -/

/-- The pullback along `j` of the ideal sheaf of `k ≫ j` is the ideal sheaf of `k`. -/
noncomputable def pullbackKernelStructureMapIso (j : U ⟶ V) [IsOpenImmersion j] (k : Z ⟶ U) :
    (Scheme.Modules.pullback j).obj (kernel (structureMapComp k j)) ≅
      kernel (structureMap k) :=
  ((Scheme.Modules.restrictFunctorIsoPullback j).app
      (kernel (structureMapComp k j))).symm.trans (restrictKernelStructureMapIso j k)

/-- The pullback along `j` of the structure sheaf of `V` is the structure sheaf of `U`. -/
noncomputable def pullbackUnitModuleIso (j : U ⟶ V) [IsOpenImmersion j] :
    (Scheme.Modules.pullback j).obj (unitModule V) ≅ unitModule U :=
  ((Scheme.Modules.restrictFunctorIsoPullback j).app (unitModule V)).symm.trans
    (restrictUnitModuleIso j)

/-- The isomorphism `pullbackKernelStructureMapIso` is compatible with the inclusions of the ideal
sheaves into the structure sheaves. -/
theorem pullbackKernelStructureMapIso_hom_comp_ι (j : U ⟶ V) [IsOpenImmersion j]
    (k : Z ⟶ U) :
    (pullbackKernelStructureMapIso j k).hom ≫ kernel.ι (structureMap k) =
      (Scheme.Modules.pullback j).map (kernel.ι (structureMapComp k j)) ≫
        (pullbackUnitModuleIso j).hom := by
  rw [pullbackKernelStructureMapIso, pullbackUnitModuleIso, Iso.trans_hom, Iso.trans_hom,
    Iso.symm_hom, Iso.symm_hom, Category.assoc, restrictKernelStructureMapIso_hom_comp_ι,
    ← Category.assoc, ← Category.assoc]
  congr 1
  exact ((Scheme.Modules.restrictFunctorIsoPullback j).inv.naturality
    (kernel.ι (structureMapComp k j))).symm

/-- For an open immersion `j : U ⟶ V` and a morphism `k : Z ⟶ U`, the pullback along the morphism of
ringed spaces `j` of the ideal sheaf of `k ≫ j` is the ideal sheaf of `k`. -/
noncomputable def pullbackIdealSheafIso (j : U ⟶ V) [IsOpenImmersion j] (k : Z ⟶ U) :
    (modulePullback j.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≅
      DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom :=
  pullbackKernelStructureMapIso j k

/-- The pullback along the morphism of ringed spaces `j` of the structure sheaf of `V` is the
structure sheaf of `U`. -/
noncomputable def pullbackUnitIso (j : U ⟶ V) [IsOpenImmersion j] :
    (modulePullback j.toLRSHom.toShHom).obj
        (SheafOfModules.unit (structureSheafRing V.toSheafedSpace)) ≅
      SheafOfModules.unit (structureSheafRing U.toSheafedSpace) :=
  pullbackUnitModuleIso j

/-- The isomorphism `pullbackIdealSheafIso` is compatible with the inclusions of the ideal sheaves
into the structure sheaves. -/
theorem pullbackIdealSheafIso_hom_comp_ι (j : U ⟶ V) [IsOpenImmersion j] (k : Z ⟶ U) :
    (pullbackIdealSheafIso j k).hom ≫
        kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom k.toLRSHom.toShHom)) =
      (modulePullback j.toLRSHom.toShHom).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom (k ≫ j).toLRSHom.toShHom))) ≫
        (pullbackUnitIso j).hom :=
  pullbackKernelStructureMapIso_hom_comp_ι j k

end DCAG.IdealSheafRestrict

end
