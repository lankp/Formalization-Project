/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleModuleCohomologyFilteredColimitsTypeU.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBinaryProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CohomologyOnSites.FilteredColimits.EquivalentSites
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleFinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Sites.GlobalSections.ModuleCohomologyFilteredColimits
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomologyFilteredColimits
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtalePushforwardBaseChange
import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
import Preliminaries.CohomologyOnSites.FilteredColimits.CohomologyOverAnObject
import Preliminaries.Hypercoverings.Sites.FreeAbelianSheaf

/-!
# Cohomology on the small model of the étale site and filtered colimits

Let `F` be a quasi-compact and quasi-separated algebraic space. On the small model of its small
étale site the cohomology of abelian sheaves and of modules, with sections in the universe of the
site, commutes with filtered colimits.

## References

* [Stacks Project, Tag 03FD](https://stacks.math.columbia.edu/tag/03FD)
* [Stacks Project, Tag 073E](https://stacks.math.columbia.edu/tag/073E)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.Cohomology.SiteModules

attribute [local instance] DCAG.Cohomology.ColimitsOfCohomology.enoughInjectives_sheaf_ab
  DCAG.Cohomology.ColimitsOfCohomology.additive_globalSections_ab

namespace DCAG.Cohomology.CoefficientLowering

universe w u v' z v₁ u₁

/-! ### Injectives and global sections on an essentially small site -/

section EssentiallySmallSite

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C) [EssentiallySmall.{z} C]
  [HasSheafify J Ab.{z}]

omit [HasSheafify J Ab.{z}] in
/-- There are enough injective abelian sheaves on an essentially small site. -/
theorem enoughInjectives_sheaf_essentiallySmall : EnoughInjectives (Sheaf J Ab.{z}) := by
  have : HasSheafify J Ab.{z} := hasSheafifyEssentiallySmallSite J Ab.{z}
  exact (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{z} J Ab.{z}).enoughInjectives

omit [EssentiallySmall.{z} C] in
/-- The global sections of abelian sheaves are an additive functor. -/
theorem additive_globalSections_essentiallySmall [HasGlobalSectionsFunctor J Ab.{z}] :
    (Sheaf.Γ J Ab.{z}).Additive := by
  have : HasLimitsOfShape (Discrete WalkingPair) (Cᵒᵖ ⥤ Ab.{z}) :=
    functorCategoryHasLimitsOfShape
  have : HasLimitsOfShape (Discrete WalkingPair) (Sheaf J Ab.{z}) :=
    hasLimitsOfShape_of_hasLimitsOfShape_createsLimitsOfShape (sheafToPresheaf J Ab.{z})
  exact Functor.additive_of_preserves_binary_products _

end EssentiallySmallSite

/-- The passage of abelian groups to a larger universe preserves injective objects. -/
theorem uliftFunctor_preservesInjectiveObjects :
    AddCommGrpCat.uliftFunctor.{w, u}.PreservesInjectiveObjects where
  injective_obj {M} hM := by
    apply (AddCommGrpCat.injective_as_module_iff _).mp
    have := (AddCommGrpCat.injective_as_module_iff M).mpr hM
    exact (ModuleCat.uliftFunctor.{w, u} ℤ).injective_obj (ModuleCat.of ℤ M)

/-! ### Sheaves in a larger universe on a small site -/

section SmallSite

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- Presheaves of abelian groups in a larger universe on a small site have a sheafification. -/
theorem hasSheafify_ab_lift : HasSheafify J Ab.{max u w} :=
  have _ : EssentiallySmall.{max u w} C := essentiallySmall_lift.{w, u} C
  hasSheafify_addCommGrpCat_of_essentiallySmall.{max u w, u, u} J

attribute [local instance] hasSheafify_ab_lift

/-- The passage of abelian groups to a larger universe preserves sheafification on a small site. -/
theorem ulift_preservesSheafification :
    J.PreservesSheafification AddCommGrpCat.uliftFunctor.{w, u} := by
  have : PreservesLimitsOfSize.{u, u} (forget Ab.{max u w}) :=
    preservesLimitsOfSize_shrink (forget Ab.{max u w})
  have : PreservesFilteredColimitsOfSize.{u, u} (forget Ab.{max u w}) :=
    preservesFilteredColimitsOfSize_shrink (forget Ab.{max u w})
  have (X : C) : PreservesColimitsOfShape (J.Cover X)ᵒᵖ
      (forget Ab.{max u w}) :=
    PreservesFilteredColimitsOfSize.preserves_filtered_colimits _
  exact GrothendieckTopology.instPreservesSheafification J AddCommGrpCat.uliftFunctor.{w, u}

attribute [local instance] ulift_preservesSheafification

/-- There are enough injective sheaves of abelian groups in a larger universe on a small site. -/
theorem enoughInjectives_sheaf_lift : EnoughInjectives (Sheaf J Ab.{max u w}) :=
  (Sheaf.isGrothendieckAbelian_of_essentiallySmall.{max u w} J Ab.{max u w}).enoughInjectives

/-- The global sections of sheaves of abelian groups in a larger universe are an additive functor.
-/
theorem additive_globalSections_lift : (Sheaf.Γ J Ab.{max u w}).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- On a small site the global sections commute with the passage of abelian groups to a larger
universe. -/
def gammaUliftIso :
    sheafCompose J AddCommGrpCat.uliftFunctor.{w, u} ⋙ Sheaf.Γ J Ab.{max u w} ≅
      Sheaf.Γ J Ab.{u} ⋙ AddCommGrpCat.uliftFunctor.{w, u} := by
  have eW : sheafCompose J AddCommGrpCat.uliftFunctor.{w, u} ⋙
        sheafToPresheaf J Ab.{max u w} ≅
      sheafToPresheaf J Ab.{u} ⋙
        (Functor.whiskeringRight Cᵒᵖ Ab.{u} Ab.{max u w}).obj
          AddCommGrpCat.uliftFunctor.{w, u} := Iso.refl _
  have e1 : sheafCompose J AddCommGrpCat.uliftFunctor.{w, u} ⋙ Sheaf.Γ J Ab.{max u w} ≅
      sheafToPresheaf J Ab.{u} ⋙
        ((Functor.whiskeringRight Cᵒᵖ Ab.{u} Ab.{max u w}).obj
          AddCommGrpCat.uliftFunctor.{w, u} ⋙ lim) :=
    Functor.isoWhiskerLeft _ (Sheaf.ΓNatIsoLim J Ab.{max u w}) ≪≫
      (Functor.associator (sheafCompose J AddCommGrpCat.uliftFunctor.{w, u})
        (sheafToPresheaf J Ab.{max u w}) lim).symm ≪≫
      Functor.isoWhiskerRight eW lim ≪≫ Functor.associator _ _ _
  have e2 : sheafToPresheaf J Ab.{u} ⋙
        ((Functor.whiskeringRight Cᵒᵖ Ab.{u} Ab.{max u w}).obj
          AddCommGrpCat.uliftFunctor.{w, u} ⋙ lim) ≅
      Sheaf.Γ J Ab.{u} ⋙ AddCommGrpCat.uliftFunctor.{w, u} :=
    Functor.isoWhiskerLeft _ (preservesLimitNatIso AddCommGrpCat.uliftFunctor.{w, u}).symm ≪≫
      (Functor.associator (sheafToPresheaf J Ab.{u}) lim
        AddCommGrpCat.uliftFunctor.{w, u}).symm ≪≫
      Functor.isoWhiskerRight (Sheaf.ΓNatIsoLim J Ab.{u}).symm AddCommGrpCat.uliftFunctor.{w, u}
  exact e1 ≪≫ e2

/-- The map `colim Hᵖ(C, Fᵢ) ⟶ Hᵖ(C, colim Fᵢ)` is an isomorphism if it is one after the passage to
a larger universe. -/
theorem isIso_colimit_post_rightDerived_globalSections_of_lift
    [EnoughInjectives (Sheaf J Ab.{max u w})] [(Sheaf.Γ J Ab.{max u w}).Additive]
    (p : ℕ) {I : Type v'} [SmallCategory I] [IsFiltered I]
    [HasColimitsOfShape I Ab.{u}] [HasColimitsOfShape I Ab.{max u w}]
    (F : I ⥤ Sheaf J Ab.{u})
    (h : IsIso (colimit.post (F ⋙ sheafCompose J AddCommGrpCat.uliftFunctor.{w, u})
      ((Sheaf.Γ J Ab.{max u w}).rightDerived p))) :
    IsIso (colimit.post F ((Sheaf.Γ J Ab.{u}).rightDerived p)) := by
  let G := AddCommGrpCat.uliftFunctor.{w, u}
  have : G.PreservesInjectiveObjects := uliftFunctor_preservesInjectiveObjects
  let L := sheafCompose J G
  have : L.Additive := ⟨rfl⟩
  have : L.PreservesInjectiveObjects :=
    AlgebraicGeometry.Space.sheafCompose_preservesInjectiveObjects J G
  have : PreservesFiniteLimits L :=
    ⟨fun _ _ _ ↦ AlgebraicGeometry.Space.sheafCompose_preservesLimitsOfShape J G⟩
  have : PreservesFiniteColimits L :=
    ⟨fun _ _ _ ↦ AlgebraicGeometry.Space.sheafCompose_preservesColimitsOfShape J G⟩
  have : PreservesColimitsOfShape I L :=
    AlgebraicGeometry.Space.sheafCompose_preservesColimitsOfShape J G
  let H := Sheaf.Γ J Ab.{u}
  let H' := Sheaf.Γ J Ab.{max u w}
  have : IsIso (colimit.post F (L ⋙ H'.rightDerived p)) := by
    rw [← colimit.post_post]
    infer_instance
  let a : L ⋙ H'.rightDerived p ≅ H.rightDerived p ⋙ G :=
    (DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso L H' p).symm ≪≫
      DCAG.Cohomology.CompositeRightDerived.rightDerivedNatIso (gammaUliftIso.{w} J) p ≪≫
        CategoryTheory.Functor.rightDerivedCompIso H G p
  have : IsIso (colimit.post F (H.rightDerived p ⋙ G)) :=
    CategoryTheory.Limits.isIso_colimit_post_of_natIso F a.symm
  have : IsIso (G.map (colimit.post F (H.rightDerived p))) := by
    have : IsIso (colimit.post (F ⋙ H.rightDerived p) G ≫
        G.map (colimit.post F (H.rightDerived p))) := by
      rw [colimit.post_post]
      infer_instance
    exact IsIso.of_isIso_comp_left (colimit.post (F ⋙ H.rightDerived p) G) _
  exact isIso_of_reflects_iso (colimit.post F (H.rightDerived p)) G

end SmallSite

/-! ### Dense subsites -/

/-- The map `colim Hᵖ(D, Fᵢ) ⟶ Hᵖ(D, colim Fᵢ)` is an isomorphism if it is one for the restrictions
to a dense subsite. -/
theorem isIso_colimit_post_rightDerived_globalSections_ambient
    {C D : Type*} [Category* C] [Category* D]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) (v : C ⥤ D)
    (A : Type*) [Category* A] [Abelian A] [v.IsDenseSubsite J K]
    [∀ X, HasLimitsOfShape (StructuredArrow X v.op) A]
    [HasSheafify J A] [HasSheafify K A]
    [HasGlobalSectionsFunctor J A] [HasGlobalSectionsFunctor K A]
    [HasInjectiveResolutions (Sheaf J A)] [HasInjectiveResolutions (Sheaf K A)]
    [(Sheaf.Γ J A).Additive] [(Sheaf.Γ K A).Additive]
    {I : Type*} [Category* I] [HasColimitsOfShape I A]
    [HasColimitsOfShape I (Sheaf J A)] [HasColimitsOfShape I (Sheaf K A)]
    (p : ℕ) (F : I ⥤ Sheaf K A)
    (hF : IsIso (colimit.post (F ⋙ v.sheafPushforwardContinuous A J K)
      ((Sheaf.Γ J A).rightDerived p))) :
    IsIso (colimit.post F ((Sheaf.Γ K A).rightDerived p)) := by
  let R := v.sheafPushforwardContinuous A J K
  let e := R.asEquivalence
  let α : e.symm.functor ⋙ Sheaf.Γ K A ≅
      Sheaf.Γ J A ⋙ (CategoryTheory.Equivalence.refl (C := A)).functor :=
    Functor.isoWhiskerLeft e.inverse
        (DCAG.Cohomology.ColimitsOfCohomology.denseSubsiteGlobalSectionsIso J K v A).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight e.counitIso (Sheaf.Γ J A) ≪≫
      Functor.leftUnitor _ ≪≫ (Functor.rightUnitor _).symm
  exact DCAG.Cohomology.ColimitsOfCohomology.isIso_colimit_post_rightDerived_of_equivalences
    e.symm CategoryTheory.Equivalence.refl (Sheaf.Γ J A) (Sheaf.Γ K A) α p F hF

end DCAG.Cohomology.CoefficientLowering

open DCAG.Cohomology.CoefficientLowering
open DCAG.Cohomology.ColimitsOfCohomology
  (isIso_colimit_post_rightDerived_globalSections_of_isDenseSubsite)

attribute [local instance] enoughInjectives_sheaf_essentiallySmall
  additive_globalSections_essentiallySmall

namespace AlgebraicGeometry.Space

universe w u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Abelian sheaves on the small model -/

/-- On the small model of the small étale site of `F`, the cohomology of abelian sheaves commutes
with filtered colimits. -/
theorem isIso_colimit_post_rightDerived_globalSections_smallEtaleModel
    (hX : IsAlgebraicSpace B S hS F)
    (hqc : IsQuasiCompactSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (p : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I]
    [HasColimitsOfShape I Ab.{u}] [HasColimitsOfShape I Ab.{u + 1}]
    (G : I ⥤ Sheaf (smallEtaleModelTopology B S hS F) Ab.{u}) :
    IsIso (colimit.post G
      ((Sheaf.Γ (smallEtaleModelTopology B S hS F) Ab.{u}).rightDerived p)) := by
  have : HasSheafify (smallEtaleModelTopology B S hS F) Ab.{u + 1} :=
    DCAG.Cohomology.CoefficientLowering.hasSheafify_ab_lift.{u + 1} _
  have : EnoughInjectives (Sheaf (smallEtaleModelTopology B S hS F) Ab.{u + 1}) :=
    enoughInjectives_sheaf_lift.{u + 1} _
  have : (Sheaf.Γ (smallEtaleModelTopology B S hS F) Ab.{u + 1}).Additive :=
    additive_globalSections_lift.{u + 1} _
  have : (smallEtaleModelTopology B S hS F).PreservesSheafification
      AddCommGrpCat.uliftFunctor.{u + 1, u} :=
    DCAG.Cohomology.CoefficientLowering.ulift_preservesSheafification.{u + 1} _
  have (X : (SmallEtaleModel B S hS F)ᵒᵖ) : HasLimitsOfShape
      (StructuredArrow X (smallEtaleModelEquivalence B S hS F).inverse.op) Ab.{u + 1} :=
    have := small_self (StructuredArrow X (smallEtaleModelEquivalence B S hS F).inverse.op)
    AddCommGrpCat.hasLimitsOfShape
  have : Small.{u + 1} (SmallEtale B S hS F)ᵒᵖ := small_self _
  refine isIso_colimit_post_rightDerived_globalSections_of_lift.{u + 1} _ p G ?_
  refine isIso_colimit_post_rightDerived_globalSections_ambient
    (SmallEtale.topology B S hS F) (smallEtaleModelTopology B S hS F)
    (smallEtaleModelEquivalence B S hS F).inverse Ab.{u + 1} p _ ?_
  exact isIso_colimit_post_rightDerived_globalSections B S hS F hX hqc hqs p _

/-! ### Modules on the small model -/

variable (hF : IsAlgebraicSpace B S hS F)

/-- On the small model of the small étale site of `F`, the cohomology of modules commutes with
filtered colimits. -/
theorem isIso_colimit_post_globalModuleCohomology_smallEtaleModel
    (hqc : IsQuasiCompactSpace B S hS F)
    (hqs : IsAbsolutelyQuasiSeparated B S hS F)
    (p : ℕ) {I : Type w} [SmallCategory I] [IsFiltered I]
    [HasColimitsOfShape I Ab.{u}] [HasColimitsOfShape I Ab.{u + 1}]
    (D : I ⥤ SheafOfModules.{u} (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O)) :
    IsIso (colimit.post D (globalModuleCohomology.{u, u, u, u}
      (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O) p)) :=
  ModuleSheafCohomology.isIso_colimit_post_globalModuleCohomology.{w, w, u, u, u, u}
    (smallEtaleModelRingedSite B S hS F hF).J
    (ringSheaf (smallEtaleModelRingedSite B S hS F hF).O) p D
    (isIso_colimit_post_rightDerived_globalSections_smallEtaleModel.{w, u}
      B S hS F hF hqc hqs p _)

end AlgebraicGeometry.Space
