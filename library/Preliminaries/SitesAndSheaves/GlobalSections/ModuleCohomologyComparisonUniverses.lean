/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/ModuleCohomologyComparisonUniverses.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.GlobalSections.ModuleCohomologyComparisonDef
import all Preliminaries.CohomologyOnSites.Sites.GlobalSections.ModuleCohomologyComparison

/-!
# Global cohomology of a sheaf of modules in general universes

The global cohomology of a sheaf of modules is that of its abelian sheaf (Stacks 03FD, for global
sections). The objects of the site lie in `Type u`, the morphisms in `Type v`, the sections of the
sheaf of rings in `Type r`, and those of the sheaves of modules in `Type (max u r m)`.

## Main definitions

* `ModuleSheafCohomology.Univ.globalSectionsComparisonIso`: the comparison of cohomology.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite Limits CategoryTheory.Abelian PresheafOfModules

namespace ModuleSheafCohomology.Univ

universe m r u v

section SiteGeneral

universe w

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  [HasSheafify J Ab.{w}] [J.WEqualsLocallyBijective Ab.{w}]
  [HasGlobalSectionsFunctor J Ab.{w}]

/-- Abelian presheaves have products indexed by `Type w`, stated directly so that instance search
does not time out. -/
local instance hasLimitsOfShape_discrete_presheaf (K : Type w) :
    HasLimitsOfShape (Discrete K) (Cᵒᵖ ⥤ Ab.{w}) :=
  functorCategoryHasLimitsOfShape

/-- Global sections of abelian sheaves form an additive functor. -/
local instance gamma_additive : (Sheaf.Γ J Ab.{w}).Additive :=
  have : HasBinaryProducts (Sheaf J Ab.{w}) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (sheafToPresheaf J Ab.{w})
  Functor.additive_of_preserves_binary_products _

/-- The forgetful functor from module sheaves to abelian sheaves preserves finite colimits. -/
local instance toSheaf_preservesFiniteColimits (R : Sheaf J RingCat.{r}) :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{w} R) := by
  let sheafification := PresheafOfModules.sheafification (𝟙 R.obj)
  let adjunction := PresheafOfModules.sheafificationAdjunction (𝟙 R.obj)
  let counitIso := asIso adjunction.counit
  have composite : PreservesFiniteColimits (sheafification ⋙ SheafOfModules.toSheaf R) :=
    preservesFiniteColimits_of_natIso
      (PresheafOfModules.sheafificationCompToSheaf (𝟙 R.obj)).symm
  let : PreservesColimitsOfSize.{0, 0} sheafification :=
    adjunction.leftAdjoint_preservesColimits
  refine ⟨fun {index} _ _ ↦ ⟨fun {diagram} ↦ ?_⟩⟩
  let forgetful := SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
  have comparison : (diagram ⋙ forgetful) ⋙ sheafification ≅ diagram :=
    NatIso.ofComponents (fun point ↦ counitIso.app (diagram.obj point))
      (fun map ↦ counitIso.hom.naturality (diagram.map map))
  have : PreservesColimit (diagram ⋙ forgetful)
      (sheafification ⋙ SheafOfModules.toSheaf R) :=
    (composite.preservesFiniteColimits index).preservesColimit
  have : PreservesColimit ((diagram ⋙ forgetful) ⋙ sheafification)
      (SheafOfModules.toSheaf R) :=
    preservesColimit_of_preserves_colimit_cocone
      (isColimitOfPreserves sheafification (colimit.isColimit (diagram ⋙ forgetful)))
      (isColimitOfPreserves (sheafification ⋙ SheafOfModules.toSheaf R)
        (colimit.isColimit (diagram ⋙ forgetful)))
  exact preservesColimit_of_iso_diagram _ comparison

end SiteGeneral

universe s

/-- The functor of sections over `U` on abelian sheaves is additive. -/
local instance {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C) :
    ((sheafSections J Ab.{s}).obj (op U)).Additive where
  map_add := by intros; rfl

/-- The functor of sections over `U` on abelian sheaves preserves finite limits. -/
local instance {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (U : C) :
    PreservesFiniteLimits ((sheafSections J Ab.{s}).obj (op U)) :=
  preservesFiniteLimits_of_natIso (sheafSectionsNatIsoEvaluation J Ab.{s}).symm

section SiteGlobal

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) (R : Sheaf J RingCat.{r})
  [HasSheafify J Ab.{max u r m}] [J.WEqualsLocallyBijective Ab.{max u r m}]
  [HasExt.{max u r m} (Sheaf J Ab.{max u r m})]
  [HasInjectiveResolutions (Sheaf J Ab.{max u r m})]
  [HasExt.{max u r m} (SheafOfModules.{max u r m} R)]
  [HasInjectiveResolutions (SheafOfModules.{max u r m} R)]
  [EnoughInjectives (SheafOfModules.{max u r m} R)]

attribute [local instance] gamma_additive toSheaf_preservesFiniteColimits

/-- The global cohomology of a sheaf of modules is that of its abelian sheaf, in every degree. -/
def globalSectionsComparisonIso (n : ℕ) :
    (SheafOfModules.toSheaf.{max u r m} R ⋙ Sheaf.Γ J Ab.{max u r m}).rightDerived n ≅
      SheafOfModules.toSheaf.{max u r m} R ⋙ (Sheaf.Γ J Ab.{max u r m}).rightDerived n :=
  comparisonIso (SheafOfModules.toSheaf.{max u r m} R) (Sheaf.Γ J Ab.{max u r m}) _
    (globalSectionsRepresentation.{max r m} J)
    ((PresheafOfModules.sheafification (𝟙 R.obj)).obj
      (tensorPresheaf.{max u m} R.obj
        ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{max u r m} ℤ)))))
    (tensorSheafHomIso.{max u m} J R
      ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{max u r m} ℤ))))
    (fun I _ index extension ↦
      ext_eq_zero_of_isTorsionFree.{max u m} J R I _
        (isTorsionFree_sheafify J
          ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{max u r m} ℤ)))
          (fun _ ↦ by
            change Module.IsTorsionFree ℤ (ULift.{max u r m} ℤ)
            exact Module.Flat.isTorsionFree)) index extension)
    n

end SiteGlobal

end ModuleSheafCohomology.Univ
