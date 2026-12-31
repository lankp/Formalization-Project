/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyFlatTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleCohomologyAbelianComparison
public import Preliminaries.CommutativeAlgebra.Flat.Lazard
public import Preliminaries.ModulesOnSites.Sheaf.PullbackContinuousUnivLE
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.SheafHomLeftExact

/-!
# The sheaf `ℱ ⊗_A N` and its cohomology

For a homomorphism `φ : A ⟶ Γ(X, 𝒪_X)` and an `A`-module `N`, the sheaf of abelian groups `ℱ ⊗_A N`
is the sheafification of `U ↦ ℱ(U) ⊗_A N`. It commutes with colimits in `N`, and `ℱ ⊗_A A ≅ ℱ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite MonoidalCategory
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance] HasDerivedCategory.standard

universe u

namespace CategoryTheory

variable {C : Type*} [Category C] {J : GrothendieckTopology C} {A : Type*} [Category A]
  [HasWeakSheafify J A]

/-- The morphism `α ↦ α^# ≫ ε` from presheaves to sheaves takes a commutative square to a
commutative square. -/
theorem presheafToSheaf_map_comp_counit_of_comp_eq {P P' : Cᵒᵖ ⥤ A} {G G' : Sheaf J A}
    (α : P ⟶ G.obj) (α' : P' ⟶ G'.obj) (w : P ⟶ P') (g : G ⟶ G') (h : w ≫ α' = α ≫ g.hom) :
    (presheafToSheaf J A).map w ≫ (presheafToSheaf J A).map α' ≫
        (sheafificationAdjunction J A).counit.app G' =
      ((presheafToSheaf J A).map α ≫ (sheafificationAdjunction J A).counit.app G) ≫ g := by
  have hn : (presheafToSheaf J A).map g.hom ≫ (sheafificationAdjunction J A).counit.app G' =
      (sheafificationAdjunction J A).counit.app G ≫ g :=
    (sheafificationAdjunction J A).counit.naturality g
  rw [← Functor.map_comp_assoc, h, Functor.map_comp_assoc, hn, Category.assoc]

end CategoryTheory

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)
  {A : Type u} [CommRing A]
  (φ : A →+* RingCat.sectionsSubring
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj)

include φ

/-- The homomorphism `A ⟶ 𝒪_X(U)` that restricts the global functions `φ a` to `U`. -/
abbrev chartRingHomOfGlobal (U : (SmallEtale B S hS X.1)ᵒᵖ) :
    A →+*
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj.obj U :=
  (globalSectionEval _ U).comp φ

/-- The sections of `ℱ` as a presheaf of `A`-modules. -/
def moduleSectionsOverRing (F : Modules.{u, u} B S hS X.1 X.2) :
    (SmallEtale B S hS X.1)ᵒᵖ ⥤ ModuleCat.{u} A where
  obj U := (ModuleCat.restrictScalars (chartRingHomOfGlobal B S hS X φ U)).obj (F.val.obj U)
  map {U V} f := ModuleCat.ofHom
    (X := (ModuleCat.restrictScalars (chartRingHomOfGlobal B S hS X φ U)).obj (F.val.obj U))
    (Y := (ModuleCat.restrictScalars (chartRingHomOfGlobal B S hS X φ V)).obj (F.val.obj V))
    { toFun := fun x ↦ (F.val.map f).hom x
      map_add' := fun x y ↦ (F.val.map f).hom.map_add x y
      map_smul' := fun a x ↦
        (F.val.map_smul f ((φ a).1 U) x).trans
          (congrArg (· • (F.val.map f).hom x) ((φ a).2 f)) }
  map_id U := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    congrArg (fun g ↦ g.hom x) (F.val.map_id U))
  map_comp f g := ModuleCat.hom_ext (LinearMap.ext fun x ↦
    congrArg (fun h ↦ h.hom x) (F.val.map_comp f g))

/-- The functor `N ↦ ℱ ⊗_A N` from `A`-modules to sheaves of abelian groups. -/
def sectionsTensorSheaf (F : Modules.{u, u} B S hS X.1 X.2) :
    ModuleCat.{u} A ⥤ Sheaf (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1} :=
  tensoringRight (ModuleCat.{u} A) ⋙
    (Functor.whiskeringLeft _ _ _).obj (moduleSectionsOverRing B S hS X φ F) ⋙
    (Functor.whiskeringRight _ _ _).obj
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) ⋙
    presheafToSheaf _ _

/-- The functor `ℱ ⊗_A -` preserves small colimits. -/
theorem sectionsTensorSheaf_preservesColimitsOfShape (F : Modules.{u, u} B S hS X.1 X.2)
    (K : Type u) [SmallCategory K] :
    PreservesColimitsOfShape K (sectionsTensorSheaf B S hS X φ F) := by
  have h1 : PreservesColimitsOfShape K (tensoringRight (ModuleCat.{u} A)) :=
    preservesColimitsOfShape_of_evaluation _ _ fun M ↦
      preservesColimitsOfShape_of_natIso (Iso.refl (tensorLeft M))
  have h4 : PreservesColimitsOfShape K
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) :=
    inferInstance
  unfold sectionsTensorSheaf
  infer_instance

/-- The functor `ℱ ⊗_A -` is additive. -/
instance sectionsTensorSheaf_additive (F : Modules.{u, u} B S hS X.1 X.2) :
    (sectionsTensorSheaf B S hS X φ F).Additive := by
  have : (tensoringRight (ModuleCat.{u} A)).Additive :=
    ⟨fun {N N' f g} ↦ by
      ext M : 2
      exact MonoidalPreadditive.whiskerLeft_add (C := ModuleCat.{u} A) (X := M) (f := f) (g := g)⟩
  unfold sectionsTensorSheaf
  infer_instance

/-- The isomorphism `ℱ ⊗_A A ≅ ℱ` of sheaves of abelian groups. -/
def sectionsTensorSheafUnitIso (F : Modules.{u, u} B S hS X.1 X.2) :
    (sectionsTensorSheaf B S hS X φ F).obj (ModuleCat.of A A) ≅
      (moduleToAbelianSheaf B S hS X).obj F :=
  (presheafToSheaf _ _).mapIso
    (Functor.isoWhiskerRight (Functor.isoWhiskerLeft (moduleSectionsOverRing B S hS X φ F)
      (rightUnitorNatIso (ModuleCat.{u} A)))
      (forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u}) ≪≫
    NatIso.ofComponents (F := moduleSectionsOverRing B S hS X φ F ⋙
        forget₂ (ModuleCat.{u} A) AddCommGrpCat.{u} ⋙ AddCommGrpCat.uliftFunctor.{u + 1, u})
      (G := ((moduleToAbelianSheaf B S hS X).obj F).obj) (fun _ ↦ Iso.refl _)
      (fun _ ↦ rfl)) ≪≫
    asIso ((sheafificationAdjunction (SmallEtale.topology B S hS X.1)
      AddCommGrpCat.{u + 1}).counit.app ((moduleToAbelianSheaf B S hS X).obj F))

/-- The functor `N ↦ H^p(X, ℱ ⊗_A N)` is additive. -/
instance cohomologySectionsTensor_additive (F : Modules.{u, u} B S hS X.1 X.2) (p : ℕ) :
    (sectionsTensorSheaf B S hS X φ F ⋙
      (Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).rightDerived p).Additive :=
  have : Small.{u + 1} (SmallEtale B S hS X.1)ᵒᵖ := small_self _
  have : (Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).Additive :=
    smallEtaleGamma_additive B S hS X.1
  have : ((Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).rightDerived
      p).Additive :=
    (DCAG.DerivedIndexing.rightDerivedDeltaFunctorOfEnoughInjectives
      (Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1})).additive p
  Functor.instAdditiveComp _ _

/-- The functor `N ↦ H^p(X, ℱ ⊗_A N)`. -/
abbrev cohomologySectionsTensor (F : Modules.{u, u} B S hS X.1 X.2) (p : ℕ) :
    ModuleCat.{u} A ⥤ AddCommGrpCat.{u + 1} :=
  sectionsTensorSheaf B S hS X φ F ⋙
    (Sheaf.Γ (SmallEtale.topology B S hS X.1) AddCommGrpCat.{u + 1}).rightDerived p

end AlgebraicGeometry.Space
