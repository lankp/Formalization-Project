/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedQuasicoherentCohomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
public import Preliminaries.Categories.Localization.AbsoluteLeftDerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.Cech.AlternatingCochainGroups
public import Preliminaries.CohomologyOfSheaves.DerivedFunctors.BoundedBelowComparison
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverTriangle
public import Preliminaries.CohomologyOfSheaves.Sheaves.Functors.Module.FlatPullback
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsTerminalObject
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.Absolute
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import Preliminaries.DerivedCategories.DerivedFunctorLongExact
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.Injectives.GabrielPopescu
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Bridge.EssentialImage
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.Schemes.RelativeMayerVietoris.Restriction

/-!
# Étale and Zariski cohomology of a quasi-coherent module on a scheme

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe u

/-! ### The Zariski global sections over a ring -/

namespace AlgebraicGeometry

variable (T : Scheme.{u}) {R : Type u} [Ring R] (ρ : R →+* T.ringCatSheaf.obj.obj (op ⊤))

/-- The global sections of modules on a scheme `T` as `R`-modules, for `R ⟶ Γ(T, 𝒪_T)`. -/
abbrev zariskiSectionsOver : SheafOfModules.{u} T.ringCatSheaf ⥤ ModuleCat.{u} R :=
  SheafOfModules.evaluation T.ringCatSheaf (op ⊤) ⋙ ModuleCat.restrictScalars.{u} ρ

/-- The functor `zariskiSectionsOver T ρ` is additive. -/
instance additive_zariskiSectionsOver : (zariskiSectionsOver T ρ).Additive where
  map_add := rfl

/-- The functor `zariskiSectionsOver T ρ` preserves finite limits. -/
instance preservesFiniteLimits_zariskiSectionsOver :
    PreservesFiniteLimits (zariskiSectionsOver T ρ) := by
  have h₁ : PreservesFiniteLimits (SheafOfModules.evaluation T.ringCatSheaf (op ⊤)) :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
  have h₂ : PreservesFiniteLimits (ModuleCat.restrictScalars.{u} ρ) := inferInstance
  exact comp_preservesFiniteLimits _ _

end AlgebraicGeometry

/-! ### The small étale site of a scheme -/

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (T : Scheme.{u}) (hT : B.Contains T)

/-- The modules on the small étale site of a scheme form an abelian category. -/
instance abelian_sheafOfModules_structureSheaf :
    Abelian (SheafOfModules.{u} (structureSheaf B T hT)) :=
  SheafOfModules.instAbelian _

/-- There are enough injective modules on the small étale site of a scheme. -/
instance enoughInjectives_sheafOfModules_structureSheaf :
    EnoughInjectives (SheafOfModules.{u} (structureSheaf B T hT)) :=
  @IsGrothendieckAbelian.enoughInjectives _ _ _
    (smallEtaleRingedSite_isGrothendieckAbelian B T hT _)

/-- The restriction from the small étale site of a scheme to the Zariski site preserves injective
modules. -/
theorem injective_restrictModuleOfSheaf_obj (Z : SheafOfModules.{u} (structureSheaf B T hT))
    [Injective Z] : Injective ((restrictModuleOfSheaf B T hT).obj Z) :=
  Injective.injective_of_adjoint (associatedModuleOfSheafAdjunction B T hT) Z

variable {R : Type u} [Ring R] (ρ : R →+* T.ringCatSheaf.obj.obj (op ⊤))

/-- For a quasi-coherent `𝓜` on the small étale site of `T`, the derived functors of the étale
global sections at `𝓜` are those of the Zariski global sections at the restriction of `𝓜`. -/
def rightDerivedRestrictModuleCompIso (M : SheafOfModules.{u} (structureSheaf B T hT))
    (hM : M.IsQuasicoherentOnSite) (n : ℕ) :
    ((restrictModuleOfSheaf B T hT ⋙ zariskiSectionsOver T ρ).rightDerived n).obj M ≅
      ((zariskiSectionsOver T ρ).rightDerived n).obj ((restrictModuleOfSheaf B T hT).obj M) :=
  have : PreservesFiniteLimits (restrictModuleOfSheaf B T hT) :=
    have : PreservesLimitsOfSize.{0, 0} (restrictModuleOfSheaf B T hT) :=
      (associatedModuleOfSheafAdjunction B T hT).rightAdjoint_preservesLimits
    inferInstance
  @DCAG.RightDerivedComp.objIsoOfAcyclicImage _ _ _ _ _ _ _ _ _ _ _
    (restrictModuleOfSheaf B T hT) ⟨rfl⟩ _ (zariskiSectionsOver T ρ) ⟨rfl⟩ _ _
    (fun p hp ↦ isZero_rightDerived_restrictModule B T hT M hM p hp)
    (fun Z _ ↦
      have := injective_restrictModuleOfSheaf_obj B T hT Z
      DCAG.RightDerivedComp.acyclic_of_injective _ _) n

/-- For a quasi-coherent `𝓕` on `T`, the étale cohomology of the module of `𝓕` is the Zariski
cohomology of `𝓕`, as `R`-modules. -/
def rightDerivedRestrictModuleCompAssociatedModuleIso (F : SheafOfModules.{u} T.ringCatSheaf)
    (hF : SheafOfModules.IsQuasicoherent F) (n : ℕ) :
    ((restrictModuleOfSheaf B T hT ⋙ zariskiSectionsOver T ρ).rightDerived n).obj
        ((associatedModuleOfSheaf B T hT).obj F) ≅
      (ModuleCat.restrictScalars.{u} ρ).obj
        (((SheafOfModules.evaluation T.ringCatSheaf (op ⊤)).rightDerived n).obj F) :=
  have : IsIso ((associatedModuleOfSheafAdjunction B T hT).unit.app F) :=
    unitIsoOnQuasicoherent B T hT ⟨F, hF⟩
  have : (ModuleCat.restrictScalars.{u} ρ).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  rightDerivedRestrictModuleCompIso B T hT ρ _
      (isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B T hT F hF) n ≪≫
    ((zariskiSectionsOver T ρ).rightDerived n).mapIso
      (asIso ((associatedModuleOfSheafAdjunction B T hT).unit.app F)).symm ≪≫
    ((DCAG.Cohomology.ModuleComparison.rightDerivedCompIso
      (SheafOfModules.evaluation T.ringCatSheaf (op ⊤)) (ModuleCat.restrictScalars.{u} ρ)
      (zariskiSectionsOver T ρ) (Iso.refl _) n).app F).symm

end AlgebraicGeometry.SmallEtale

/-! ### The small étale site of a represented algebraic space -/

namespace AlgebraicGeometry.Space

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u}) (hA : B.Contains (Spec (.of A)))
    (U : BigFppfOver B (Spec (.of A)) hA)

/-- The modules on the algebraic space of a scheme form an abelian category. -/
instance abelian_sheafOfModules_representedStructureRingSheaf :
    Abelian (SheafOfModules.{u} (representedStructureRingSheaf B (Spec (.of A)) hA U)) :=
  SheafOfModules.instAbelian _

/-- There are enough injective modules on the algebraic space of a scheme. -/
instance enoughInjectives_sheafOfModules_representedStructureRingSheaf :
    EnoughInjectives (SheafOfModules.{u} (representedStructureRingSheaf B (Spec (.of A)) hA U)) :=
  enoughInjectives_modules B (Spec (.of A)) hA (yoneda.obj U)
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U)

end AlgebraicGeometry.Space
