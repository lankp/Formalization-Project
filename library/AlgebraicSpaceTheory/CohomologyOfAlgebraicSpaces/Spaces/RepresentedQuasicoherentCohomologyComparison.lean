/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedQuasicoherentCohomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedSmallEtaleTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import SchemeTheory.Varieties.EulerChar.Cohomology
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsTerminalObject
public import Preliminaries.MoreOnAlgebra.CompositeCollapse
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen

/-!
# Cohomology of the module associated with a quasi-coherent module, on a represented space

Let `U` be an object of the big fppf site over `S`, with underlying scheme `T`, and let `𝓕` be a
quasi-coherent `𝒪_T`-module.  Through Descent, Proposition 03DX, `𝓕` is a quasi-coherent module
`𝓕ᵃ` on the small étale site of the algebraic space `yoneda.obj U`
(`AlgebraicGeometry.Space.representedQuasicoherentSchemeEquivalence`).  This file shows that the
cohomology of `𝓕ᵃ` on the small étale site of `yoneda.obj U` is the Zariski cohomology of `𝓕` on
`T`, in every degree and linearly over any ring mapping compatibly to the global functions.

## The route

Everything is done with derived functors of functors to categories of modules, so that every
comparison is an isomorphism of modules and linearity costs nothing.

1. On the small étale site of the scheme `T`, the global sections are the sections over the
   object `T` itself, that is the composite of the restriction `ε_*` to the small Zariski site
   (`AlgebraicGeometry.SmallEtale.restrictModule`) with the sections over `⊤`.  The functor
   `ε_*` carries injective modules to injective ones, its left adjoint `ε^*` being exact
   (Stacks 08H8), and its higher derived functors vanish on a module quasi-coherent on the site
   (`AlgebraicGeometry.SmallEtale.isZero_rightDerived_restrictModule`), so the derived functors of
   the composite are those of the sections over `⊤` at `ε_*𝓜`
   (`DCAG.RightDerivedComp.objIsoOfAcyclicImage`).  At `𝓜 = 𝓕ᵃ` the restriction is `𝓕`, by
   Stacks 03DX.
2. The small étale site of `yoneda.obj U` is equivalent to that of `T`, the module categories
   being identified by `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`, and both
   global-sections functors are evaluation at a terminal object
   (`AlgebraicGeometry.Space.representedGlobalSectionsIso`); the scalars of `A` agree on the two
   terminal objects by `AlgebraicGeometry.Space.map_representedTopToIdChart_baseRingHom`.

## Main results

* `AlgebraicGeometry.SmallEtale.rightDerivedRestrictModuleCompAssociatedModuleIso`: on the small
  étale site of a scheme `T`, the derived functors of `𝓜 ↦ Γ(T, ε_*𝓜)` at `𝓕ᵃ` are the Zariski
  cohomology of `𝓕`.

## Implementation notes

Several instances are restated with their universes pinned, or passed explicitly, because
instance search does not unify the universe of the module categories of these sites with the one
the generic `SheafOfModules.instAbelian` produces, and does not see the restriction-of-scalars
instances at the ring of global sections of the small étale site.
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe u

/-! ### The Zariski global sections over a ring -/

namespace AlgebraicGeometry

variable (T : Scheme.{u}) {R : Type u} [Ring R] (ρ : R →+* T.ringCatSheaf.obj.obj (op ⊤))

/-- The Zariski global sections of an `𝒪_T`-module, read as an `R`-module along `ρ`. -/
abbrev zariskiSectionsOver : SheafOfModules.{u} T.ringCatSheaf ⥤ ModuleCat.{u} R :=
  SheafOfModules.evaluation T.ringCatSheaf (op ⊤) ⋙ ModuleCat.restrictScalars.{u} ρ

/-- The Zariski global sections functor `zariskiSectionsOver T ρ` is additive. -/
instance additive_zariskiSectionsOver : (zariskiSectionsOver T ρ).Additive where
  map_add := rfl

/-- The Zariski global sections functor `zariskiSectionsOver T ρ` preserves finite limits. -/
instance preservesFiniteLimits_zariskiSectionsOver :
    PreservesFiniteLimits (zariskiSectionsOver T ρ) := by
  have h₁ : PreservesFiniteLimits (SheafOfModules.evaluation T.ringCatSheaf (op ⊤)) :=
    SheafOfModules.Finite.evaluationPreservesFiniteLimits _ _
  have h₂ : PreservesFiniteLimits (ModuleCat.restrictScalars.{u} ρ) := inferInstance
  exact @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ h₁ h₂

end AlgebraicGeometry

/-! ### The small étale site of a scheme -/

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (T : Scheme.{u}) (hT : B.Contains T)

/-- The modules on the small étale site of a scheme form an abelian category; stated with the
universes pinned, which instance search does not find unaided. -/
instance abelian_sheafOfModules_structureSheaf :
    Abelian (SheafOfModules.{u} (structureSheaf B T hT)) :=
  SheafOfModules.instAbelian _

/-- The modules on the small étale site of a scheme have enough injectives, the category being
Grothendieck abelian; stated with the universes pinned, which instance search does not find. -/
instance enoughInjectives_sheafOfModules_structureSheaf :
    EnoughInjectives (SheafOfModules.{u} (structureSheaf B T hT)) :=
  @IsGrothendieckAbelian.enoughInjectives _ _ _
    (smallEtaleRingedSite_isGrothendieckAbelian B T hT _)

/-- The restriction `ε_*` from the small étale site of a scheme to its small Zariski site carries
injective modules to injective modules: its left adjoint, the associated-module functor `ε^*`, is
exact (Stacks 08H8), hence preserves monomorphisms. -/
theorem injective_restrictModuleOfSheaf_obj (Z : SheafOfModules.{u} (structureSheaf B T hT))
    [Injective Z] : Injective ((restrictModuleOfSheaf B T hT).obj Z) :=
  Injective.injective_of_adjoint (associatedModuleOfSheafAdjunction B T hT) Z

variable {R : Type u} [Ring R] (ρ : R →+* T.ringCatSheaf.obj.obj (op ⊤))

/-- **The derived functors of the étale global sections, computed on the Zariski site.**  For a
module `𝓜` on the small étale site of `T` which is quasi-coherent on the site, the derived
functors of `ε_*` followed by the Zariski global sections are those of the Zariski global
sections at `ε_*𝓜`. -/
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
    (fun p hp => isZero_rightDerived_restrictModule B T hT M hM p hp)
    (fun Z _ =>
      have := injective_restrictModuleOfSheaf_obj B T hT Z
      DCAG.RightDerivedComp.acyclic_of_injective _ _) n

/-- **The étale cohomology of `𝓕ᵃ` on the small étale site of a scheme is the Zariski cohomology
of `𝓕`**, for a quasi-coherent `𝒪_T`-module `𝓕` and over a ring `R` mapping to `Γ(T, 𝒪_T)`:
the derived functors of the étale global sections `𝓜 ↦ Γ(T, ε_*𝓜)` at `𝓕ᵃ` are the Zariski
cohomology modules of `𝓕`, read over `R`. -/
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

/-- The modules on the small étale site of a represented algebraic space form an abelian
category; stated with the universes pinned, which instance search does not find unaided. -/
instance abelian_sheafOfModules_representedStructureRingSheaf :
    Abelian (SheafOfModules.{u} (representedStructureRingSheaf B (Spec (.of A)) hA U)) :=
  SheafOfModules.instAbelian _

/-- The modules on the small étale site of a represented algebraic space have enough
injectives. -/
instance enoughInjectives_sheafOfModules_representedStructureRingSheaf :
    EnoughInjectives (SheafOfModules.{u} (representedStructureRingSheaf B (Spec (.of A)) hA U)) :=
  enoughInjectives_modules B (Spec (.of A)) hA (yoneda.obj U)
    (AlgebraicGeometry.isAlgebraicSpace_yoneda B (Spec (.of A)) hA U)

/-- Isomorphic additive functors have isomorphic right derived functors. -/
def rightDerivedIsoOfIso {C D : Type*} [Category* C] [Category* D] [Abelian C]
    [HasInjectiveResolutions C] [Abelian D] {F G : C ⥤ D} [F.Additive] [G.Additive] (e : F ≅ G)
    (n : ℕ) : F.rightDerived n ≅ G.rightDerived n where
  hom := NatTrans.rightDerived e.hom n
  inv := NatTrans.rightDerived e.inv n
  hom_inv_id := by rw [← NatTrans.rightDerived_comp, e.hom_inv_id, NatTrans.rightDerived_id]
  inv_hom_id := by rw [← NatTrans.rightDerived_comp, e.inv_hom_id, NatTrans.rightDerived_id]

end AlgebraicGeometry.Space
