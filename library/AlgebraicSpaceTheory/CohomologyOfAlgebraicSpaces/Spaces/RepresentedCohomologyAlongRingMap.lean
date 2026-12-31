/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedCohomologyAlongRingMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
/-
Copyright (c) 2026 Stacks Project Lean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineSpaceModuleCohomologyVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.RepresentedQuasicoherentCohomologyComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkAsPullback
public import Preliminaries.CohomologyOnSites.Acyclicity.TotallyAcyclicSheaves
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedExactFunctor
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk

/-!
# Cohomology on a scheme and on its algebraic space

Let `T` be a scheme of the site and `𝓕` a quasi-coherent module on `T`. The cohomology of the module
that `𝓕` defines on the algebraic space of `T` is the cohomology of `𝓕` on `T`, linearly over a ring
`A` with compatible homomorphisms to the global functions.

## References

* [Stacks Project, Tag 03DW](https://stacks.math.columbia.edu/tag/03DW)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (U : BigFppfOver B S hS)

/-- The modules on the algebraic space of a scheme form an abelian category. -/
abbrev abelianRepresentedStructureRingSheafAlong :
    Abelian (SheafOfModules.{u} (representedStructureRingSheaf B S hS U)) :=
  SheafOfModules.instAbelian _

attribute [local instance] abelianRepresentedStructureRingSheafAlong

attribute [local instance] enoughInjectives_representedModules

/-- The identity chart of the algebraic space of `T` is terminal in the small étale site of `T`. -/
def isTerminalFunctorObjIdChart :
    IsTerminal ((representedSmallEtaleEquivalence B S hS U).functor.obj
      (idChart B S hS U)) :=
  (idChartIsTerminal B S hS U).isTerminalObj _

/-- The morphism from the open subscheme `⊤` of `T` to the identity chart. -/
def representedTopToIdChartAlong :
    _root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⊤ ⟶
      (representedSmallEtaleEquivalence B S hS U).functor.obj
        (idChart B S hS U) :=
  (isTerminalFunctorObjIdChart B S hS U).from _

variable (A : Type u) [CommRing A]
  (ψ : A →+* DCAG.Cohomology.SiteModules.GlobalSectionRing
    ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (yoneda.obj U)
      (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)).O)))
  (ρ : A →+* ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf.obj.obj (op ⊤))

/-- The morphism from the identity chart to the open subscheme `⊤` of `T`. -/
def representedIdChartToTopAlong :
    (representedSmallEtaleEquivalence B S hS U).functor.obj
        (idChart B S hS U) ⟶
      _root_.AlgebraicGeometry.SmallEtale.opensObj (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⊤ :=
  (_root_.AlgebraicGeometry.SmallEtale.isTerminalOpensObjTop (associatedBigEtaleSite B)
    ((BigFppfOver.toScheme B S hS).obj U) U.left.property).from _

/-- The restriction along two morphisms `X ⟶ Y ⟶ X` is the identity if `X` is terminal. -/
private theorem map_op_map_op_of_isTerminal {C : Type*} [Category C]
    (P : Cᵒᵖ ⥤ AddCommGrpCat) {X Y : C} (hX : IsTerminal X) (f : Y ⟶ X) (g : X ⟶ Y)
    (x : P.obj (op X)) : P.map g.op (P.map f.op x) = x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← op_comp, hX.hom_ext (g ≫ f) (𝟙 _),
    op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]

variable {B S hS U} in
/-- The restriction of sections from the identity chart to `⊤` and back is the identity. -/
theorem map_representedIdChartToTopAlong_map_representedTopToIdChartAlong
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U))
    (x : M.val.presheaf.obj (op ((representedSmallEtaleEquivalence B S hS U).functor.obj
      (idChart B S hS U)))) :
    M.val.presheaf.map (representedIdChartToTopAlong B S hS U).op
      (M.val.presheaf.map (representedTopToIdChartAlong B S hS U).op x) = x := by
  exact map_op_map_op_of_isTerminal _
    (isTerminalFunctorObjIdChart B S hS U) _ _ x

variable {B S hS U} in
/-- The restriction of sections from `⊤` to the identity chart and back is the identity. -/
theorem map_representedTopToIdChartAlong_map_representedIdChartToTopAlong
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U))
    (x : M.val.presheaf.obj (op (_root_.AlgebraicGeometry.SmallEtale.opensObj
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U)
      U.left.property ⊤))) :
    M.val.presheaf.map (representedTopToIdChartAlong B S hS U).op
      (M.val.presheaf.map (representedIdChartToTopAlong B S hS U).op x) = x := by
  exact map_op_map_op_of_isTerminal _
    (_root_.AlgebraicGeometry.SmallEtale.isTerminalOpensObjTop (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property) _ _ x

/-- The `A`-linear map from the global sections on the algebraic space of `T` to those on `T`. -/
def representedGlobalSectionsLinearMapAlong
    (hψρ : ∀ a : A, (representedSchemeStructureSheaf B S hS U).obj.map
      (representedTopToIdChartAlong B S hS U).op
      ((DCAG.Cohomology.SiteModules.globalSectionEval (representedStructureRingSheaf B S hS U)
        (op (idChart B S hS U))) (ψ a)) =
      (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).hom.app (op ⊤) (ρ a))
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :
    (ModuleCat.restrictScalars (ψ)).obj
      ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj M)) →ₗ[A]
    (ModuleCat.uliftFunctor.{u + 1} A).obj
      ((zariskiSectionsOver ((BigFppfOver.toScheme B S hS).obj U)
        (ρ)).obj
        ((_root_.AlgebraicGeometry.SmallEtale.restrictModuleOfSheaf (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj M)) where
  toFun s := ULift.up (M.val.presheaf.map (representedTopToIdChartAlong B S hS U).op
    (s.eval (op (idChart B S hS U))))
  map_add' s t := ULift.ext
    (map_add (M.val.presheaf.map (representedTopToIdChartAlong B S hS U).op).hom
      (s.eval (op (idChart B S hS U))) (t.eval (op (idChart B S hS U))))
  map_smul' a _ := ULift.ext
    ((PresheafOfModules.map_smul _ _ _ _).trans
      (congrArg (· • _) (hψρ a)))

/-- The map from the global sections on the algebraic space of `T` to those on `T` is bijective. -/
theorem bijective_representedGlobalSectionsLinearMapAlong
    (hψρ : ∀ a : A, (representedSchemeStructureSheaf B S hS U).obj.map
      (representedTopToIdChartAlong B S hS U).op
      ((DCAG.Cohomology.SiteModules.globalSectionEval (representedStructureRingSheaf B S hS U)
        (op (idChart B S hS U))) (ψ a)) =
      (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).hom.app (op ⊤) (ρ a))
    (M : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :
    Function.Bijective (representedGlobalSectionsLinearMapAlong B S hS U A ψ ρ hψρ M) := by
  have hev := DCAG.Cohomology.SiteModules.bijective_globalSectionsEval
    (representedStructureRingSheaf B S hS U) (idChartIsTerminal B S hS U)
    ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj M)
  refine ⟨fun s t h ↦ hev.1 (ULift.ext ?_), fun y ↦ ?_⟩
  · have h' : M.val.presheaf.map (representedIdChartToTopAlong B S hS U).op
          (M.val.presheaf.map (representedTopToIdChartAlong B S hS U).op
            (s.eval (op (idChart B S hS U)))) =
        M.val.presheaf.map (representedIdChartToTopAlong B S hS U).op
          (M.val.presheaf.map (representedTopToIdChartAlong B S hS U).op
            (t.eval (op (idChart B S hS U)))) :=
      congrArg (fun z ↦ M.val.presheaf.map (representedIdChartToTopAlong B S hS U).op
        (ULift.down z)) h
    exact (map_representedIdChartToTopAlong_map_representedTopToIdChartAlong M _).symm.trans
      (h'.trans (map_representedIdChartToTopAlong_map_representedTopToIdChartAlong M _))
  · obtain ⟨s, hs⟩ := hev.2 (ULift.up
      (M.val.presheaf.map (representedIdChartToTopAlong B S hS U).op (ULift.down y)))
    refine ⟨s, ULift.ext ?_⟩
    have hs' : s.eval (op (idChart B S hS U)) =
        M.val.presheaf.map (representedIdChartToTopAlong B S hS U).op (ULift.down y) :=
      congrArg ULift.down hs
    exact (congrArg (M.val.presheaf.map (representedTopToIdChartAlong B S hS U).op) hs').trans
      (map_representedTopToIdChartAlong_map_representedIdChartToTopAlong M (ULift.down y))

/-- The global sections on the algebraic space of `T` are those on `T`, as `A`-modules and naturally
in the module. -/
def representedGlobalSectionsIsoAlong
    (hψρ : ∀ a : A, (representedSchemeStructureSheaf B S hS U).obj.map
      (representedTopToIdChartAlong B S hS U).op
      ((DCAG.Cohomology.SiteModules.globalSectionEval (representedStructureRingSheaf B S hS U)
        (op (idChart B S hS U))) (ψ a)) =
      (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).hom.app (op ⊤) (ρ a)) :
    (representedSmallEtaleModuleEquivalence B S hS U).functor ⋙
        DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
          (representedStructureRingSheaf B S hS U) ⋙
        ModuleCat.restrictScalars (ψ) ≅
      _root_.AlgebraicGeometry.SmallEtale.restrictModuleOfSheaf (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property ⋙
        zariskiSectionsOver ((BigFppfOver.toScheme B S hS).obj U)
          (ρ) ⋙
        ModuleCat.uliftFunctor.{u + 1} A :=
  NatIso.ofComponents
    (fun M ↦ (LinearEquiv.ofBijective _
      (bijective_representedGlobalSectionsLinearMapAlong B S hS U A ψ ρ hψρ M)).toModuleIso)
    (fun {_ _} φ ↦ by
      ext s
      exact ULift.ext (PresheafOfModules.naturality_apply φ.val
        (representedTopToIdChartAlong B S hS U).op (s.eval (op (idChart B S hS U)))).symm)

/-- For a quasi-coherent `𝓕` on `T`, the isomorphism of `A`-modules of `Hⁿ(T, 𝓕)` with the
cohomology of the module of `𝓕` on the algebraic space of `T`. -/
def representedCohomologyAssociatedModuleIsoAlong
    (hψρ : ∀ a : A, (representedSchemeStructureSheaf B S hS U).obj.map
      (representedTopToIdChartAlong B S hS U).op
      ((DCAG.Cohomology.SiteModules.globalSectionEval (representedStructureRingSheaf B S hS U)
        (op (idChart B S hS U))) (ψ a)) =
      (_root_.AlgebraicGeometry.SmallEtale.structureMap (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).hom.app (op ⊤) (ρ a))
    (F : SheafOfModules.{u} ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf)
    (hF : SheafOfModules.IsQuasicoherent F) (n : ℕ) :
    (ModuleCat.restrictScalars (ψ)).obj
      (((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
        (representedStructureRingSheaf B S hS U)).rightDerived n).obj
        ((representedSmallEtaleModuleEquivalence B S hS U).functor.obj
          ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj F))) ≅
      (ModuleCat.uliftFunctor.{u + 1} A).obj
        ((ModuleCat.restrictScalars.{u} (ρ)).obj
          (((SheafOfModules.evaluation
            ((BigFppfOver.toScheme B S hS).obj U).ringCatSheaf (op ⊤)).rightDerived
              n).obj F)) := by
  let _ : Abelian (SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :=
    _root_.AlgebraicGeometry.SmallEtale.abelian_sheafOfModules_structureSheaf
      (associatedBigEtaleSite B) _ U.left.property
  have : EnoughInjectives (SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :=
    _root_.AlgebraicGeometry.SmallEtale.enoughInjectives_sheafOfModules_structureSheaf
      (associatedBigEtaleSite B) _ U.left.property
  have : HasInjectiveResolutions
      (SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U)) :=
    ⟨fun _ ↦ inferInstance⟩
  let E := representedSmallEtaleModuleEquivalence B S hS U
  have : (ModuleCat.restrictScalars.{u + 1} ψ).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have : (ModuleCat.uliftFunctor.{u + 1} A).PreservesHomology :=
    Functor.preservesHomologyOfExact _
  have : ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
      (representedStructureRingSheaf B S hS U)) ⋙ (ModuleCat.restrictScalars.{u + 1}
          (ψ))).Additive := ⟨by intros; ext; rfl⟩
  have : (ModuleCat.restrictScalars.{u + 1} (ψ)).Additive :=
    ⟨by intros; ext; rfl⟩
  have hΓ : PreservesFiniteLimits
      (DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
          (representedStructureRingSheaf B S hS U)) :=
    preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS
      (yoneda.obj U) (AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS U)
  have hR : PreservesFiniteLimits (ModuleCat.restrictScalars.{u + 1} (ψ)) :=
    DCAG.PseudoCoherence.restrictScalars_preservesFiniteLimits _
  have : PreservesFiniteLimits
      ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
          (representedStructureRingSheaf B S hS U)) ⋙
              (ModuleCat.restrictScalars.{u + 1} ψ)) :=
    @comp_preservesFiniteLimits _ _ _ _ _ _ _ _ hΓ hR
  have : (_root_.AlgebraicGeometry.SmallEtale.restrictModuleOfSheaf (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).Additive := ⟨rfl⟩
  have : E.functor.Additive := ⟨rfl⟩
  have hA' : ∀ p, 0 < p → IsZero ((E.functor.rightDerived p).obj
      ((_root_.AlgebraicGeometry.SmallEtale.associatedModuleOfSheaf (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj F)) :=
    fun p hp ↦ Functor.isZero_rightDerived_of_exact E.functor _ p hp
  have hGT : ∀ Y : SheafOfModules.{u} (representedSchemeStructureSheaf B S hS U),
      Injective Y → DCAG.RightDerivedComp.acyclic
          ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
              (representedStructureRingSheaf B S hS U)) ⋙
                  (ModuleCat.restrictScalars.{u + 1} (ψ)))
                          (E.functor.obj Y) := fun Y _ ↦
    have := Injective.injective_of_adjoint E.symm.toAdjunction Y
    DCAG.RightDerivedComp.acyclic_of_injective _ _
  exact ((@DCAG.Cohomology.ModuleComparison.rightDerivedCompIso _ _ _ _ _ _ _ _ _ _
      (DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
          (representedStructureRingSheaf B S hS U)) (ModuleCat.restrictScalars.{u + 1}
              (ψ))
      ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
          (representedStructureRingSheaf B S hS U)) ⋙
              (ModuleCat.restrictScalars.{u + 1} (ψ))) _
                      ⟨by intros; ext; rfl⟩ _
      (@Functor.preservesHomologyOfExact _ _ _ _ _ _ (ModuleCat.restrictScalars.{u + 1}
          (ψ)) _ hR
        (DCAG.PseudoCoherence.restrictScalars_preservesFiniteColimits _))
      (Iso.refl _) n).app _) ≪≫
    (DCAG.RightDerivedComp.objIsoOfAcyclicImage E.functor
        ((DCAG.Cohomology.SiteModules.globalSectionsFunctor.{u + 1, u, u, u}
            (representedStructureRingSheaf B S hS U)) ⋙
                (ModuleCat.restrictScalars.{u + 1} (ψ))) hA' hGT n).symm ≪≫
    (Functor.rightDerivedIsoOfNatIso
      (representedGlobalSectionsIsoAlong B S hS U A ψ ρ hψρ) n).app _ ≪≫
    ((DCAG.Cohomology.ModuleComparison.rightDerivedCompIso
        ((_root_.AlgebraicGeometry.SmallEtale.restrictModuleOfSheaf (associatedBigEtaleSite B)
            ((BigFppfOver.toScheme B S hS).obj U) U.left.property) ⋙
                (zariskiSectionsOver ((BigFppfOver.toScheme B S hS).obj U)
                    (ρ))) (ModuleCat.uliftFunctor.{u + 1} A)
      ((_root_.AlgebraicGeometry.SmallEtale.restrictModuleOfSheaf (associatedBigEtaleSite B)
          ((BigFppfOver.toScheme B S hS).obj U) U.left.property) ⋙
              (zariskiSectionsOver ((BigFppfOver.toScheme B S hS).obj U)
                  (ρ)) ⋙ (ModuleCat.uliftFunctor.{u + 1} A))
                      (Functor.associator _ _ _) n).app _).symm ≪≫
    (ModuleCat.uliftFunctor.{u + 1} A).mapIso
        (_root_.AlgebraicGeometry.SmallEtale.rightDerivedRestrictModuleCompAssociatedModuleIso
      (associatedBigEtaleSite B) _ U.left.property (ρ) F hF n)

end AlgebraicGeometry.Space
