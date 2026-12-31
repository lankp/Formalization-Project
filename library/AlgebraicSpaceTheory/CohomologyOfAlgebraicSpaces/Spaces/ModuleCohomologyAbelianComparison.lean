/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleCohomologyAbelianComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyIso
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineMorphismCohomologyNaturality
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyAffineCriterion
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleLocalRingFibreProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentFiniteProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import Preliminaries.CohomologyOfSheaves.CompactSubset.CompactSections
public import Preliminaries.CohomologyOnSites.FilteredColimits.CohomologyOverAnObject
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.RlimBasic
public import Preliminaries.SitesAndSheaves.GlobalSections.ConstantSheafCorepresentation
public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
public import Preliminaries.SitesAndSheaves.UniverseLiftInjective
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.MorphismsOfSchemes.QuasiAffineSource.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic
public import SchemeTheory.Varieties.Geometrically.Reduced
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
import Preliminaries.CohomologyOnSites.ObjectSections.DerivedSectionsVanishing
import Preliminaries.ModulesOnSites.RingedToposSmallModel
import Preliminaries.ModulesOnSites.Sheaf.ULiftFiniteColimits
import Preliminaries.SitesAndSheaves.UniverseLiftColimits
import Preliminaries.SitesAndSheaves.UniverseLiftInjectives

/-!
# Cohomology of modules and of sheaves of abelian groups

The cohomology of a module on an algebraic space is that of its sheaf of abelian groups. An
injective module is acyclic as a sheaf of abelian groups, since the constant sheaf `ℤ` is torsion
free. The sections are lifted to the universe of the objects of the small étale site, where the
constant sheaf `ℤ` represents the global sections.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

/-! ### Injective sheaves on an essentially small site -/

namespace CategoryTheory

/-- Let `G` preserve small limits and injective objects. Postcomposition with `G` on functors from
an essentially small category preserves injective objects. -/
lemma whiskeringRight_preservesInjectiveObjects
    {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C] {A D : Type*} [Category* A]
    [Category* D] [HasLimitsOfSize.{u, u} A] [HasLimitsOfSize.{u, u} D] [EnoughInjectives A]
    (G : A ⥤ D) [G.PreservesInjectiveObjects] [PreservesLimitsOfSize.{u, u} G] :
    ((Functor.whiskeringRight C A D).obj G).PreservesInjectiveObjects := by
  have := AlgebraicGeometry.Space.whiskeringRight_preservesInjectiveObjects
    (C := SmallModel.{u} C) G
  let e : C ≌ SmallModel.{u} C := equivSmallModel C
  refine ⟨fun {F} hF ↦ ?_⟩
  let E := e.congrLeft (E := A)
  have : Injective (E.functor.obj F) := E.symm.toAdjunction.map_injective _ hF
  have h1 : Injective ((E.functor.obj F) ⋙ G) :=
    ((Functor.whiskeringRight _ A D).obj G).injective_obj (E.functor.obj F)
  let E' := e.congrLeft (E := D)
  have : Injective (E'.inverse.obj ((E.functor.obj F) ⋙ G)) :=
    E'.toAdjunction.map_injective _ h1
  exact Injective.of_iso (Functor.isoWhiskerRight (E.unitIso.app F).symm G) this

/-- Let `G` preserve small limits and injective objects. Postcomposition with `G` on sheaves on an
essentially small site preserves injective objects. -/
lemma sheafCompose_preservesInjectiveObjects
    {C : Type*} [Category.{u} C] [EssentiallySmall.{u} C] (J : GrothendieckTopology C)
    {A D : Type*} [Category* A] [Category* D]
    [HasLimitsOfSize.{u, u} A] [HasLimitsOfSize.{u, u} D] [EnoughInjectives A]
    [HasSheafify J A] [HasSheafify J D]
    (G : A ⥤ D) [J.HasSheafCompose G] [G.PreservesInjectiveObjects]
    [PreservesLimitsOfSize.{u, u} G] :
    (sheafCompose J G).PreservesInjectiveObjects := by
  have := CategoryTheory.whiskeringRight_preservesInjectiveObjects (C := Cᵒᵖ) G
  refine ⟨fun {F} hF ↦ ?_⟩
  have : Injective F.obj := (sheafificationAdjunction J A).map_injective _ hF
  have : Injective (F.obj ⋙ G) :=
    ((Functor.whiskeringRight Cᵒᵖ A D).obj G).injective_obj F.obj
  exact Functor.injective_of_map_injective (sheafToPresheaf J D)
    (show Injective (F.obj ⋙ G) from inferInstance)

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

attribute [local instance 5000] SmallEtale.instHasSheafify

/-- Sheaves of abelian groups on the small étale site have a functor of global sections. -/
local instance hasGlobalSectionsFunctor_moduleCohomologyAbelianComparison :
    HasGlobalSectionsFunctor (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1} :=
  have : Small.{u + 1} (SmallEtale B S hS X.1)ᵒᵖ := small_self _
  hasGlobalSectionsFunctor_of_hasLimitsOfShape _ _

/-- The sheaf of abelian groups of a module, with sections in the universe of the objects of the
site. -/
abbrev moduleToAbelianSheaf :
    Modules.{u, u} B S hS X.1 X.2 ⥤ Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1} :=
  SheafOfModules.toSheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
    sheafCompose (SmallEtale.topology B S hS X.1) AddCommGrpCat.uliftFunctor.{u + 1, u}

/-! ### Global sections, as a limit -/

/-- The global sections of a module as a cone over its sections. -/
def moduleSectionsCone (M : Modules.{u, u} B S hS X.1 X.2) :
    Cone ((moduleToAbelianSheaf B S hS X).obj M).obj where
  pt := (globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
        forget₂ _ AddCommGrpCat.{u + 1}).obj M
  π :=
    { app U := AddCommGrpCat.ofHom
        { toFun := fun (s : M.sections) ↦ ULift.up (s.eval U)
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality := by
        intro U V f
        ext (s : M.sections)
        exact congrArg ULift.up (M.val.sections_property s f).symm }

/-- The global sections of a module are the limit of its sections. -/
def isLimitModuleSectionsCone (M : Modules.{u, u} B S hS X.1 X.2) :
    IsLimit (moduleSectionsCone B S hS X M) where
  lift c := AddCommGrpCat.ofHom
    { toFun x := (M.val.sectionsMk (fun U ↦ ULift.down (c.π.app U x))
        (fun U V f ↦ congrArg ULift.down (ConcreteCategory.congr_hom (c.w f) x)) : M.sections)
      map_zero' := PresheafOfModules.sections_ext _ _ fun U ↦
        congrArg ULift.down (c.π.app U).hom.map_zero
      map_add' _ _ := PresheafOfModules.sections_ext _ _ fun U ↦
        congrArg ULift.down ((c.π.app U).hom.map_add _ _) }
  fac c U := by ext x; rfl
  uniq c m hm := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦
    PresheafOfModules.sections_ext _ _ fun U ↦
      congrArg ULift.down (ConcreteCategory.congr_hom (hm U) x)

/-- The global sections of a module are those of its sheaf of abelian groups. -/
def globalSectionsForgetIsoModuleToAbelianSheaf :
    globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
        forget₂ _ AddCommGrpCat.{u + 1} ≅
      moduleToAbelianSheaf B S hS X ⋙
        Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1} := by
  refine NatIso.ofComponents (fun M ↦
    (isLimitModuleSectionsCone B S hS X M).conePointUniqueUpToIso
      (Sheaf.isLimitConeΓ ((moduleToAbelianSheaf B S hS X).obj M))) ?_
  intro M N f
  let T := moduleToAbelianSheaf B S hS X
  let hM := isLimitModuleSectionsCone B S hS X M
  let hN := isLimitModuleSectionsCone B S hS X N
  let qM := Sheaf.isLimitConeΓ (T.obj M)
  let qN := Sheaf.isLimitConeΓ (T.obj N)
  apply qN.hom_ext
  intro U
  have h1 := IsLimit.conePointUniqueUpToIso_hom_comp hN qN U
  have h2 := IsLimit.conePointUniqueUpToIso_hom_comp hM qM U
  have hnat := Sheaf.ΓRes_naturality (T.map f) U
  have h3 : (globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
        forget₂ _ AddCommGrpCat.{u + 1}).map f ≫ (moduleSectionsCone B S hS X N).π.app U =
      (moduleSectionsCone B S hS X M).π.app U ≫ (T.map f).hom.app U := by
    ext s
    rfl
  let F := globalSectionsFunctor.{u + 1, u, u, u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
      forget₂ _ AddCommGrpCat.{u + 1}
  let eM := hM.conePointUniqueUpToIso qM
  let eN := hN.conePointUniqueUpToIso qN
  have e1 : (F.map f ≫ eN.hom) ≫ (Sheaf.coneΓ (T.obj N)).π.app U =
      F.map f ≫ (moduleSectionsCone B S hS X N).π.app U :=
    (Category.assoc _ _ _).trans (congrArg (fun g ↦ F.map f ≫ g) h1)
  have e3 : (moduleSectionsCone B S hS X M).π.app U ≫ (T.map f).hom.app U =
      (eM.hom ≫ (Sheaf.coneΓ (T.obj M)).π.app U) ≫ (T.map f).hom.app U :=
    congrArg (fun g ↦ g ≫ (T.map f).hom.app U) h2.symm
  have e4 : (eM.hom ≫ (Sheaf.coneΓ (T.obj M)).π.app U) ≫ (T.map f).hom.app U =
      (eM.hom ≫ (T ⋙ Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).map f) ≫
        (Sheaf.coneΓ (T.obj N)).π.app U :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun g ↦ eM.hom ≫ g) hnat.symm).trans (Category.assoc _ _ _).symm)
  exact e1.trans (h3.trans (e3.trans e4))

/-! ### Injective and exact functors -/

/-- There are enough injective sheaves of abelian groups with sections in `Type u`. -/
local instance enoughInjectives_sheaf_u :
    EnoughInjectives (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) :=
  have : IsGrothendieckAbelian.{u}
      (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u} _ _
  inferInstance

/-- `Ext`-groups of sheaves of abelian groups with sections in `Type u` exist in the next universe.
-/
local instance hasExt_sheaf_u :
    HasExt.{u + 1} (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}) :=
  HasExt.standard _

/-- `Ext`-groups of sheaves of abelian groups with sections in `Type (u + 1)` exist in that
universe. -/
local instance hasExt_sheaf_succ :
    HasExt.{u + 1} (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}) :=
  have : EssentiallySmall.{u + 1} (SmallEtale B S hS X.1) := essentiallySmallSelf.{u} _
  have : IsGrothendieckAbelian.{u + 1}
      (Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}) :=
    Sheaf.isGrothendieckAbelian_of_essentiallySmall.{u + 1} _ _
  inferInstance

/-- There are enough injective modules. -/
local instance enoughInjectives_modules_u : EnoughInjectives (Modules.{u, u} B S hS X.1 X.2) :=
  enoughInjectives_modules B S hS X.1 X.2

/-- The lift of abelian groups to the next universe preserves sheafification. -/
local instance preservesSheafification_ulift :
    (SmallEtale.topology B S hS X.1).PreservesSheafification
      AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  inferInstance

/-- The lift of sheaves of abelian groups to the next universe preserves finite colimits. -/
local instance uliftSheaf_preservesFiniteColimits :
    PreservesFiniteColimits (sheafCompose (SmallEtale.topology B S hS X.1)
      AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  ⟨fun _ _ _ ↦ sheafCompose_preservesColimitsOfShape _ _⟩

/-- The lift of sheaves of abelian groups to the next universe preserves finite limits. -/
local instance uliftSheaf_preservesFiniteLimits :
    PreservesFiniteLimits (sheafCompose (SmallEtale.topology B S hS X.1)
      AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
  ⟨fun _ _ _ ↦ sheafCompose_preservesLimitsOfShape _ _⟩

/-- The lift of sheaves of abelian groups to the next universe preserves injective objects. -/
local instance uliftSheaf_preservesInjectiveObjects :
    (sheafCompose (SmallEtale.topology B S hS X.1)
      AddCommGrpCat.uliftFunctor.{u + 1, u}).PreservesInjectiveObjects :=
  CategoryTheory.sheafCompose_preservesInjectiveObjects _ _

/-- The functor `moduleToAbelianSheaf` preserves finite limits. -/
local instance moduleToAbelianSheaf_preservesFiniteLimits :
    PreservesFiniteLimits (moduleToAbelianSheaf B S hS X) :=
  have := uliftSheaf_preservesFiniteLimits B S hS X
  comp_preservesFiniteLimits (SheafOfModules.toSheaf _)
    (sheafCompose (SmallEtale.topology B S hS X.1) AddCommGrpCat.uliftFunctor.{u + 1, u})

/-- The functor `moduleToAbelianSheaf` preserves finite colimits. -/
local instance moduleToAbelianSheaf_preservesFiniteColimits :
    PreservesFiniteColimits (moduleToAbelianSheaf B S hS X) :=
  have := uliftSheaf_preservesFiniteColimits B S hS X
  comp_preservesFiniteColimits (SheafOfModules.toSheaf _)
    (sheafCompose (SmallEtale.topology B S hS X.1) AddCommGrpCat.uliftFunctor.{u + 1, u})


/-- The lift of the constant sheaf `ℤ` to the next universe is the constant sheaf `ℤ`. -/
def uliftConstantSheafIso :
    (sheafCompose (SmallEtale.topology B S hS X.1) AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
        ((constantSheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}).obj
          (AddCommGrpCat.of (ULift.{u} ℤ))) ≅
      (constantSheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} ℤ)) :=
  (sheafComposeNatIso (SmallEtale.topology B S hS X.1) AddCommGrpCat.uliftFunctor.{u + 1, u}
      (sheafificationAdjunction _ _) (sheafificationAdjunction _ _)).symm.app _ ≪≫
    (presheafToSheaf _ _).mapIso (NatIso.ofComponents (fun _ ↦
      AddEquiv.toAddCommGrpIso (AddEquiv.ulift.trans
        (AddEquiv.ulift.trans AddEquiv.ulift.symm))) (fun _ ↦ rfl))

/-- The lift of the constant sheaf `ℤ` to the next universe. -/
abbrev liftedConstantSheaf : Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1} :=
  (sheafCompose (SmallEtale.topology B S hS X.1) AddCommGrpCat.uliftFunctor.{u + 1, u}).obj
    ((constantSheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))

/-- The sheaf `liftedConstantSheaf` represents the global sections of sheaves of abelian groups. -/
def globalSectionsCorepresentation :
    Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1} ≅
      preadditiveCoyoneda.obj (op (liftedConstantSheaf B S hS X)) :=
  ModuleSheafCohomology.globalSectionsIsoCoyonedaConstantSheaf _ ≪≫
    preadditiveCoyoneda.mapIso (uliftConstantSheafIso B S hS X).op

/-- The structure sheaf represents the global sections of modules. -/
def unitCorepresentation :
    preadditiveCoyoneda.obj (op (SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) ≅
      globalSectionsFunctor.{u + 1, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) ⋙
        forget₂ _ AddCommGrpCat.{u + 1} :=
  NatIso.ofComponents (fun M ↦ AddEquiv.toAddCommGrpIso
    { SheafOfModules.unitHomEquiv M with
      map_add' := fun _ _ ↦ rfl })
    (fun {M N} f ↦ by
      ext g
      exact SheafOfModules.unitHomEquiv_comp_apply g f)

/-- The morphisms from the structure sheaf to a module are those from `liftedConstantSheaf` to its
sheaf of abelian groups. -/
def unitCorepresentationComp :
    preadditiveCoyoneda.obj (op (SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) ≅
      moduleToAbelianSheaf B S hS X ⋙
        preadditiveCoyoneda.obj (op (liftedConstantSheaf B S hS X)) :=
  unitCorepresentation B S hS X ≪≫ globalSectionsForgetIsoModuleToAbelianSheaf B S hS X ≪≫
    Functor.isoWhiskerLeft _ (globalSectionsCorepresentation B S hS X)

/-- For an injective module `I`, the groups `Ext^{n+1}` from `liftedConstantSheaf` to the sheaf of
abelian groups of `I` are zero. -/
theorem ext_liftedConstantSheaf_moduleToAbelianSheaf_eq_zero
    (I : Modules.{u, u} B S hS X.1 X.2) [Injective I] (n : ℕ)
    (e : Abelian.Ext.{u + 1} (liftedConstantSheaf B S hS X)
      ((moduleToAbelianSheaf B S hS X).obj I) (n + 1)) : e = 0 := by
  let L := sheafCompose (SmallEtale.topology B S hS X.1) AddCommGrpCat.uliftFunctor.{u + 1, u}
  have hL := DCAG.Sheaves.UniverseLift.fullyFaithfulUliftSheafFunctor.{u + 1, u}
    (SmallEtale.topology B S hS X.1)
  have : L.Full := hL.full
  have : L.Faithful := hL.faithful
  have : L.Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  refine Functor.ext_eq_zero_of_forall_ext_eq_zero.{u + 1} L n (fun e' ↦ ?_) e
  exact @ModuleSheafCohomology.ext_eq_zero_of_isTorsionFree _ _
    (SmallEtale.topology B S hS X.1) _ _ _ _
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O) I
    (by assumption) _
    (ModuleSheafCohomology.isTorsionFree_sheafify _ _ (fun _ ↦ by
      change Module.IsTorsionFree ℤ (ULift.{u} ℤ)
      exact Module.Flat.isTorsionFree)) n e'

/-- The lift of sheaves of abelian groups to the next universe is additive. -/
instance uliftSheaf_additive : (sheafCompose (SmallEtale.topology B S hS X.1)
    AddCommGrpCat.uliftFunctor.{u + 1, u}).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩

/-- The functor `moduleToAbelianSheaf` is additive. -/
instance moduleToAbelianSheaf_additive : (moduleToAbelianSheaf B S hS X).Additive where
  map_add {_M _N f g} :=
    (congrArg (sheafCompose (SmallEtale.topology B S hS X.1)
      AddCommGrpCat.uliftFunctor.{u + 1, u}).map
        (Functor.map_add (SheafOfModules.toSheaf _) (f := f) (g := g))).trans rfl

/-- The cohomology of a module is that of its sheaf of abelian groups. -/
@[stacks 03FD "on the small étale site"]
def moduleCohomologyForgetIso (n : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (globalSectionsFunctor.{u + 1, u, u, u}
          (DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived n ⋙
        forget₂ _ AddCommGrpCat.{u + 1} ≅
      moduleToAbelianSheaf B S hS X ⋙
        (Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).rightDerived n :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS X.1 X.2
  letI : HasExt.{u + 1} (Modules.{u, u} B S hS X.1 X.2) := HasExt.standard _
  (Functor.rightDerivedCompIso _ _ n).symm ≪≫
    Functor.rightDerivedIsoOfNatIso (globalSectionsForgetIsoModuleToAbelianSheaf B S hS X) n ≪≫
    ModuleSheafCohomology.comparisonIso (moduleToAbelianSheaf B S hS X)
      (Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1})
      (liftedConstantSheaf B S hS X) (globalSectionsCorepresentation B S hS X)
      (SheafOfModules.unit
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
      (unitCorepresentationComp B S hS X)
      (fun I _ n e ↦ ext_liftedConstantSheaf_moduleToAbelianSheaf_eq_zero B S hS X I n e) n

/-- The functor `moduleToAbelianSheaf` preserves small colimits. -/
theorem moduleToAbelianSheaf_preservesColimitsOfShape (I : Type u) [SmallCategory I] :
    PreservesColimitsOfShape I (moduleToAbelianSheaf B S hS X) := by
  have hT : PreservesColimitsOfShape I (SheafOfModules.toSheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) := by
    rw [(PresheafOfModules.sheafificationAdjunction
      (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS X.1 X.2).O).obj)).preservesColimitsOfShape_iff]
    exact preservesColimitsOfShape_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf
        (𝟙 (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O).obj)).symm
  have : PreservesColimitsOfShape I AddCommGrpCat.uliftFunctor.{u + 1, u} := inferInstance
  have hL : PreservesColimitsOfShape I (sheafCompose (SmallEtale.topology B S hS X.1)
      AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
    sheafCompose_preservesColimitsOfShape _ _
  exact @comp_preservesColimitsOfShape _ _ _ _ _ _ _ _
    (SheafOfModules.toSheaf
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
    (sheafCompose (SmallEtale.topology B S hS X.1) AddCommGrpCat.uliftFunctor.{u + 1, u})
    hT hL

end AlgebraicGeometry.Space
