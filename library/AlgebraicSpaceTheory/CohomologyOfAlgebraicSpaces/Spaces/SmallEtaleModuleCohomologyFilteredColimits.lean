/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleCohomologyFilteredColimitsSpaceTypeU.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FreeModuleSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelLinear
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOnSites.FilteredColimits.EquivalentSites
public import Preliminaries.DifferentialGradedAlgebra.Module.Product
public import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCohomologyFilteredColimits
import Mathlib.CategoryTheory.Abelian.Injective.Basic
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
import Preliminaries.CohomologyOnSites.FilteredColimits.CohomologyOverAnObject

/-!
# Cohomology of modules on an algebraic space and filtered colimits

On a quasi-compact and quasi-separated algebraic space the cohomology of `𝒪`-modules commutes with
filtered colimits. The proof compares the small étale site with an equivalent small site.

## References

* [Stacks Project, Tag 073E](https://stacks.math.columbia.edu/tag/073E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.Cohomology.SiteModules.ModelComparison

universe w m u₁ v₁ u₂ v₂ w₀ a b a' b'

/-! ### Compatible families along an equivalence of index categories -/

section FunctorSections

variable {K : Type a} [Category.{b} K] {K' : Type a'} [Category.{b'} K']

/-- The compatible families of a functor to types are those of its restriction along an equivalence.
-/
def functorSectionsEquiv (E : K' ≌ K) (G : K ⥤ Type w₀) :
    G.sections ≃ (E.functor ⋙ G).sections where
  toFun s := ⟨fun j ↦ s.1 (E.functor.obj j), fun f ↦ s.2 (E.functor.map f)⟩
  invFun t := ⟨fun k ↦ G.map (E.counit.app k) (t.1 (E.inverse.obj k)), fun {k k'} f ↦ by
    have ht : G.map ((E.inverse ⋙ E.functor).map f) (t.1 (E.inverse.obj k)) =
        t.1 (E.inverse.obj k') := t.2 (E.inverse.map f)
    change G.map f (G.map (E.counit.app k) (t.1 (E.inverse.obj k))) =
      G.map (E.counit.app k') (t.1 (E.inverse.obj k'))
    rw [← ht, ← Functor.map_comp_apply, ← Functor.map_comp_apply, E.counit.naturality f,
      Functor.id_map]⟩
  left_inv s := Subtype.ext (funext fun k ↦ s.2 (E.counit.app k))
  right_inv t := Subtype.ext (funext fun j ↦ by
    have ht : G.map (E.functor.map (E.unit.app j)) (t.1 j) =
        t.1 (E.inverse.obj (E.functor.obj j)) := t.2 (E.unit.app j)
    have hid : E.functor.map (E.unit.app j) ≫ E.counit.app (E.functor.obj j) =
        𝟙 (E.functor.obj j) := E.functor_unitIso_comp j
    change G.map (E.counit.app (E.functor.obj j))
      (t.1 (E.inverse.obj (E.functor.obj j))) = t.1 j
    rw [← ht, ← Functor.map_comp_apply, hid]
    exact G.map_id_apply _ _)

end FunctorSections

/-! ### Global sections along an equivalence of sites -/

variable {C : Type u₁} [Category.{v₁} C] {C' : Type u₂} [Category.{v₂} C']
  {J : GrothendieckTopology C} (J' : GrothendieckTopology C')
  (e : C' ≌ C) [e.functor.IsContinuous J' J] [e.inverse.IsContinuous J J']
  (R : Sheaf J RingCat.{w})

/-- The global sections of a sheaf of modules are those of its restriction along an equivalence of
sites. -/
def sectionsRestrictEquiv (M : SheafOfModules.{m} R) :
    M.sections ≃
      ((DCAG.SheafOfModules.reindexEquivalence (J' := J') e R).functor.obj M).sections :=
  functorSectionsEquiv e.op (M.val.presheaf ⋙ CategoryTheory.forget AddCommGrpCat.{m})

/-- The restriction of global sections along an equivalence of sites is an isomorphism of groups. -/
def sectionsRestrictAddEquiv (M : SheafOfModules.{m} R) :
    M.sections ≃+
      ((DCAG.SheafOfModules.reindexEquivalence (J' := J') e R).functor.obj M).sections :=
  { sectionsRestrictEquiv J' e R M with
      map_add' := fun _ _ ↦ by ext _; rfl }

/-- The restriction of global sections along an equivalence of sites, with values in a larger
universe. -/
def sectionsRestrictUliftAddEquiv (M : SheafOfModules.{m} R) :
    M.sections ≃+ ULift.{w₀}
      ((DCAG.SheafOfModules.reindexEquivalence (J' := J') e R).functor.obj M).sections :=
  (sectionsRestrictAddEquiv J' e R M).trans AddEquiv.ulift.symm

end DCAG.Cohomology.SiteModules.ModelComparison

namespace AlgebraicGeometry.Space

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### Forgetting the scalars on global sections -/

/-- The underlying group of a module over the global functions, on the small étale site. -/
abbrev smallEtaleGlobalSectionsForget :
    ModuleCat.{u + 1} (RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS F hF).O).obj) ⥤ Ab.{u + 1} :=
  forget₂ _ _

/-- The underlying group of a module over the global functions, on the small model of the small
étale site. -/
abbrev smallEtaleModelGlobalSectionsForget :
    ModuleCat.{u} (RingCat.sectionsSubring
      (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O).obj) ⥤ Ab.{u} :=
  forget₂ _ _

/-- The functor `smallEtaleGlobalSectionsForget` preserves small colimits. -/
theorem preservesColimitsOfShape_smallEtaleGlobalSectionsForget
    (I : Type u) [Category.{u} I] :
    PreservesColimitsOfShape I (smallEtaleGlobalSectionsForget B S hS F hF) :=
  ModuleCat.forget₂PreservesColimitsOfShape _ _

/-- The functor `smallEtaleGlobalSectionsForget` preserves finite colimits. -/
theorem preservesFiniteColimits_smallEtaleGlobalSectionsForget :
    PreservesFiniteColimits (smallEtaleGlobalSectionsForget B S hS F hF) :=
  ⟨fun _ _ _ ↦ ModuleCat.forget₂PreservesColimitsOfShape _ _⟩

/-- The functor `smallEtaleGlobalSectionsForget` preserves finite limits. -/
theorem preservesFiniteLimits_smallEtaleGlobalSectionsForget :
    PreservesFiniteLimits (smallEtaleGlobalSectionsForget B S hS F hF) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-- The functor `smallEtaleModelGlobalSectionsForget` preserves small colimits. -/
theorem preservesColimitsOfShape_smallEtaleModelGlobalSectionsForget
    (I : Type u) [Category.{u} I] :
    PreservesColimitsOfShape I (smallEtaleModelGlobalSectionsForget B S hS F hF) :=
  ModuleCat.forget₂PreservesColimitsOfShape _ _

/-- The functor `smallEtaleModelGlobalSectionsForget` preserves finite colimits. -/
theorem preservesFiniteColimits_smallEtaleModelGlobalSectionsForget :
    PreservesFiniteColimits (smallEtaleModelGlobalSectionsForget B S hS F hF) :=
  ⟨fun _ _ _ ↦ ModuleCat.forget₂PreservesColimitsOfShape _ _⟩

/-- The functor `smallEtaleModelGlobalSectionsForget` preserves finite limits. -/
theorem preservesFiniteLimits_smallEtaleModelGlobalSectionsForget :
    PreservesFiniteLimits (smallEtaleModelGlobalSectionsForget B S hS F hF) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

/-! ### Comparison with the small model -/

attribute [local instance] preservesColimitsOfShape_smallEtaleGlobalSectionsForget
  preservesFiniteColimits_smallEtaleGlobalSectionsForget
  preservesFiniteLimits_smallEtaleGlobalSectionsForget
  preservesColimitsOfShape_smallEtaleModelGlobalSectionsForget
  preservesFiniteColimits_smallEtaleModelGlobalSectionsForget
  preservesFiniteLimits_smallEtaleModelGlobalSectionsForget

/-- The group of global sections of a module is that of its restriction to the small model. -/
def smallEtaleGlobalSectionsForgetModelIso :
    globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS F hF).O) ⋙
        smallEtaleGlobalSectionsForget B S hS F hF ≅
      (modulesEquivModelModules B S hS F hF).functor ⋙
        globalSectionsFunctor.{u, u, u, u}
            (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O) ⋙
          smallEtaleModelGlobalSectionsForget B S hS F hF ⋙
            AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents
    (fun M ↦ AddEquiv.toAddCommGrpIso
      (ModelComparison.sectionsRestrictUliftAddEquiv (smallEtaleModelTopology B S hS F)
        (smallEtaleModelEquivalence B S hS F)
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O) M))
    (by intro M N f; rfl)

/-! ### Filtered colimits -/

/-- The cohomology of a module, as a group, is that of its restriction to the small model. -/
def smallEtaleDerivedGlobalSectionsForgetModelIso (p : ℕ) :
    have := hasInjectiveResolutions_modules B S hS F hF
    (globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).rightDerived p ⋙
        smallEtaleGlobalSectionsForget B S hS F hF ≅
      (modulesEquivModelModules B S hS F hF).functor ⋙
        globalModuleCohomology.{u, u, u, u}
            (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O) p ⋙
          smallEtaleModelGlobalSectionsForget B S hS F hF ⋙
            AddCommGrpCat.uliftFunctor.{u + 1, u} := by
  have := hasInjectiveResolutions_modules B S hS F hF
  refine (CategoryTheory.Functor.rightDerivedCompIso
      (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O))
      (smallEtaleGlobalSectionsForget B S hS F hF) p).symm ≪≫ ?_
  refine DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso
      (smallEtaleGlobalSectionsForgetModelIso B S hS F hF) p ≪≫ ?_
  refine DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso
      (modulesEquivModelModules B S hS F hF).functor _ p ≪≫ ?_
  exact Functor.isoWhiskerLeft _
    (CategoryTheory.Functor.rightDerivedCompIso
      (globalSectionsFunctor.{u, u, u, u}
        (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O))
      (smallEtaleModelGlobalSectionsForget B S hS F hF ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}) p)

/-- On a quasi-compact and quasi-separated algebraic space `F`, the map
`colim Hᵖ(F, Dᵢ) ⟶ Hᵖ(F, colim Dᵢ)` is an isomorphism for a filtered diagram `D` of modules. -/
theorem isIso_colimit_post_smallEtaleModuleCohomology_typeU
    (hqc : IsQuasiCompactSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (p : ℕ) {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : I ⥤ Modules.{u, u} B S hS F hF) :
    have := hasInjectiveResolutions_modules B S hS F hF
    IsIso (colimit.post D
      ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).rightDerived p)) := by
  intro _
  have hmo := isIso_colimit_post_globalModuleCohomology_smallEtaleModel.{u, u}
    B S hS F hF hqc hqs p (D ⋙ (modulesEquivModelModules B S hS F hF).functor)
  have : IsIso (colimit.post D (modulesEquivModelModules B S hS F hF).functor) := inferInstance
  have hE : IsIso (colimit.post (D ⋙ (modulesEquivModelModules B S hS F hF).functor)
      (globalModuleCohomology.{u, u, u, u}
          (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O) p ⋙
        smallEtaleModelGlobalSectionsForget B S hS F hF ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u})) := by
    rw [← colimit.post_post]
    infer_instance
  have hD : IsIso (colimit.post D ((modulesEquivModelModules B S hS F hF).functor ⋙
      globalModuleCohomology.{u, u, u, u}
          (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O) p ⋙
        smallEtaleModelGlobalSectionsForget B S hS F hF ⋙
          AddCommGrpCat.uliftFunctor.{u + 1, u})) :=
    DCAG.Cohomology.ColimitsOfCohomology.isIso_colimit_post_of_equivalence_comp D
      (modulesEquivModelModules B S hS F hF) _
  have hforget : IsIso (colimit.post D
      ((globalSectionsFunctor.{u + 1, u, u, u}
            (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).rightDerived p ⋙
        smallEtaleGlobalSectionsForget B S hS F hF)) :=
    CategoryTheory.Limits.isIso_colimit_post_of_natIso D
      (smallEtaleDerivedGlobalSectionsForgetModelIso B S hS F hF p)
  rw [← colimit.post_post] at hforget
  have : IsIso ((smallEtaleGlobalSectionsForget B S hS F hF).map
      (colimit.post D ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).rightDerived p))) :=
    IsIso.of_isIso_comp_left (colimit.post (D ⋙ _) (smallEtaleGlobalSectionsForget B S hS F hF)) _
  exact isIso_of_reflects_iso _ (smallEtaleGlobalSectionsForget B S hS F hF)

/-- The cohomology of modules on a quasi-compact and quasi-separated algebraic space preserves
filtered colimits. -/
theorem preservesColimit_smallEtaleModuleCohomology_typeU
    (hqc : IsQuasiCompactSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (p : ℕ) {I : Type u} [SmallCategory I] [IsFiltered I]
    (D : I ⥤ Modules.{u, u} B S hS F hF) :
    have := hasInjectiveResolutions_modules B S hS F hF
    PreservesColimit D
      ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS F hF).O)).rightDerived p) :=
  have := hasInjectiveResolutions_modules B S hS F hF
  have := isIso_colimit_post_smallEtaleModuleCohomology_typeU B S hS F hF hqc hqs p D
  preservesColimit_of_isIso_post _ _

end AlgebraicGeometry.Space
