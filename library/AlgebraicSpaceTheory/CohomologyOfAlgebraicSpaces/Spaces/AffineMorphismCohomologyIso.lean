/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineMorphismCohomologyIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealCartesian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineChartsCover
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineHigherPushforwardVanishing
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModulePushforwardGlobalSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineBaseChangeChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpacePresentedSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectivePushforwardAcyclicity
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionsInitialForget

/-!
# Cohomology along an affine morphism of algebraic spaces

Let `f : X ⟶ Y` be an affine morphism of algebraic spaces over `S` and `𝓕` a quasi-coherent
`𝒪_X`-module.  Then `R^n f_* 𝓕 = 0` for `n > 0`, hence `H^i(X, 𝓕) ≅ H^i(Y, f_*𝓕)`.

## Main definitions

* `AcyclicPushforwardOfInjective`: the direct image of an injective module is acyclic for global
  sections.
* `cohomologyCollapseIsoOfIsAffineHom`: `R^i Γ(Y, f_* −)(𝓕) ≅ H^i(Y, f_*𝓕)`.
* `cohomologyIsoOfIsAffineHom`: `H^i(X, 𝓕) ≅ H^i(Y, f_*𝓕)` as abelian groups.

## Main results

* `isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite`: `R^n f_* 𝓕 = 0`
  for `n > 0`.
* `isZero_rightDerived_globalSectionsFunctor_of_isAffine`: a quasi-coherent module on an affine
  scheme has no higher cohomology on the small étale site.
* `acyclicPushforwardOfInjective`: `AcyclicPushforwardOfInjective` holds for every `f`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 04JS, 071Z, 072W, 072Z, 0731, 0733, 073H,
  0D2U
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules

attribute [local instance 5000] SheafOfModules.instAbelian

noncomputable section

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Higher direct images -/

/-- For an affine morphism `f : X ⟶ Y` of algebraic spaces over `S` and a quasi-coherent
`𝒪_X`-module `𝓕`, `R^n f_* 𝓕 = 0` for `n > 0`. -/
@[stacks 073H]
theorem isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite
    {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (F : Modules.{u, u} B S hS X.obj X.property) (hF : F.IsQuasicoherentOnSite)
    (n : ℕ) (hn : 0 < n) :
    have := hasInjectiveResolutions_modules B S hS X.obj X.property
    IsZero (((modulePushforward B S hS f).rightDerived n).obj F) := by
  have := hasInjectiveResolutions_modules B S hS X.obj X.property
  have hrep := relativelyRepresentable_of_isAffineHom B S hS f hf
  let G : Modules.{u, u} B S hS X.obj X.property ⥤ Modules.{u, u} B S hS Y.obj Y.property :=
    smallBaseChangeModulePushforward.{u, u} B S hS f hrep
  let e : modulePushforward B S hS f ≅ G := modulePushforwardChartIso B S hS f hrep
  have : G.Additive := Functor.additive_of_iso e
  have := isContinuous_smallBaseChange B S hS f hrep
  have : EnoughInjectives (SheafOfModules.{u} (smallEtaleRingSheaf B S hS X.obj X.property)) :=
    enoughInjectives_modules B S hS X.obj X.property
  refine IsZero.of_iso ?_ ((ModuleSheafCohomology.rightDerivedIso e n).app F)
  refine DCAG.Cohomology.ModuleDirectImageOnACover.isZero_rightDerived_pushforward_of_presieve
    (smallBaseChange B S hS f hrep) _ _ (smallBaseChangeSharp B S hS f hrep) n F
    (fun V ↦ ⟨_, generate_isAffineChart_mem_topology B S hS Y V, fun W _ hW ↦
      isZero_rightDerived_evaluation_of_isAffineChart B S hS X.obj X.property F hF _
        (isAffine_smallBaseChange_obj B S hS f hrep hf W hW) n hn⟩)

/-! ### Cohomology of an affine scheme -/

attribute [local instance] hasInjectiveResolutions_modules enoughInjectives_modules in
/-- A quasi-coherent module on an affine scheme `T` has no higher cohomology on the small étale
site: `H^n(T, M) = 0` for `n > 0`. -/
theorem isZero_rightDerived_globalSectionsFunctor_of_isAffine (T : BigFppfOver B S hS)
    (hT : IsAffine ((BigFppfOver.toScheme B S hS).obj T))
    (M : Modules.{u, u} B S hS (schemeSpace T).1 (schemeSpace T).2)
    (hM : M.IsQuasicoherentOnSite) (n : ℕ) (hn : 0 < n) :
    IsZero (((globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (schemeSpace T).1
        (schemeSpace T).2).O)).rightDerived n).obj M) := by
  let O := DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS (schemeSpace T).1
        (schemeSpace T).2).O
  let X : (SmallEtale B S hS (schemeSpace T).1)ᵒᵖ := Opposite.op (idEtaleChart B S hS T)
  have hX : IsInitial X := (isTerminalIdEtaleChart B S hS T).op
  let e := globalSectionsFunctorForgetIsoEvaluation.{u + 1, u, u, u} O X hX
  have : (SheafOfModules.evaluation O X).Additive := ⟨fun {_ _ _ _} ↦ rfl⟩
  have h0 : IsZero (((SheafOfModules.evaluation O X).rightDerived n).obj M) :=
    isZero_rightDerived_evaluation_of_isAffineChart B S hS _ _ M hM (idEtaleChart B S hS T) hT n
      hn
  have h1 : IsZero ((forget₂ (ModuleCat.{u + 1} ↥(GlobalSectionRing O)) AddCommGrpCat.{u + 1}).obj
      (((globalSectionsFunctor.{u + 1, u, u, u} O).rightDerived n).obj M)) :=
    IsZero.of_iso (Functor.map_isZero (forget₂ (ModuleCat.{u} (O.obj.obj X)) AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u}) h0)
      (((Functor.rightDerivedCompIso (globalSectionsFunctor.{u + 1, u, u, u} O)
          (forget₂ (ModuleCat.{u + 1} ↥(GlobalSectionRing O)) AddCommGrpCat.{u + 1}) n).app M).symm
              ≪≫
        (ModuleSheafCohomology.rightDerivedIso e n).app M ≪≫
          (Functor.rightDerivedCompIso (SheafOfModules.evaluation O X)
            (forget₂ (ModuleCat.{u} (O.obj.obj X)) AddCommGrpCat.{u} ⋙
              AddCommGrpCat.uliftFunctor.{u + 1, u}) n).app M)
  rw [ModuleCat.isZero_iff_subsingleton]
  exact AddCommGrpCat.isZero_iff_subsingleton.1 h1

/-! ### Cohomology of the direct image -/

section Cohomology

variable {X Y : AlgebraicSpaces B S hS}

/-- The direct image along `f : X ⟶ Y` of every injective `𝒪_X`-module is acyclic for the global
sections of `𝒪_Y`-modules.  This holds for every `f`: `acyclicPushforwardOfInjective`. -/
def AcyclicPushforwardOfInjective (f : X ⟶ Y) : Prop :=
  have := enoughInjectives_modules B S hS Y.1 Y.2
  ∀ Z : Modules.{u, u} B S hS X.1 X.2, Injective Z →
    DCAG.RightDerivedComp.acyclic (globalSectionsFunctor.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O)))
      ((modulePushforward B S hS f).obj Z)

/-- The direct image along a morphism of algebraic spaces `f : X ⟶ Y` of an injective `𝒪_X`-module
is acyclic for global sections on `Y`. -/
theorem acyclicPushforwardOfInjective (f : X ⟶ Y) :
    AcyclicPushforwardOfInjective B S hS f :=
  fun Z _ ↦ acyclic_globalSectionsFunctor_modulePushforward_of_injective B S hS f Z

/-- Let `f : X ⟶ Y` be an affine morphism of algebraic spaces over `S` and `𝓕` a quasi-coherent
`𝒪_X`-module.  Then the `i`-th derived functor of `Γ(Y, f_* −)` at `𝓕` is `H^i(Y, f_*𝓕)`, as modules
over `Γ(Y, 𝒪_Y)`: the Leray spectral sequence collapses. -/
@[stacks 0D2U "as modules over the global sections of Y"]
def cohomologyCollapseIsoOfIsAffineHom (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := enoughInjectives_modules B S hS Y.1 Y.2
    (((modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived i).obj F ≅
      ((globalSectionsFunctor.{u + 1, u, u, u}
          ((DCAG.SheafOfModules.Tensor.ringSheaf
            (smallEtaleRingedSite B S hS Y.1 Y.2).O))).rightDerived i).obj
        ((modulePushforward B S hS f).obj F)) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := enoughInjectives_modules B S hS Y.1 Y.2
  have := preservesFiniteLimits_globalSectionsFunctor_structureRingSheaf B S hS Y.1 Y.2
  DCAG.RightDerivedComp.objIsoOfAcyclicImage _ _
    (fun n hn ↦
      isZero_rightDerived_modulePushforward_of_isAffineHom_of_isQuasicoherentOnSite B S hS f hf F hF
        n hn)
    (acyclicPushforwardOfInjective B S hS f) i

/-- Let `f : X ⟶ Y` be an affine morphism of algebraic spaces over `S` and `𝓕` a quasi-coherent
`𝒪_X`-module.  Then `H^i(X, 𝓕) ≅ H^i(Y, f_*𝓕)` as abelian groups.  This is [Stacks, Tag 0D2U]. -/
def cohomologyIsoOfIsAffineHom (f : X ⟶ Y) (hf : IsAffineHom B S hS f.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
    (forget₂ _ AddCommGrpCat.{u + 1}).obj (((globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1
            X.2).O)).rightDerived i).obj F) ≅
      (forget₂ _ AddCommGrpCat.{u + 1}).obj (((globalSectionsFunctor.{u + 1, u, u, u}
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1
            Y.2).O)).rightDerived i).obj
          ((modulePushforward B S hS f).obj F)) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have := hasInjectiveResolutions_modules B S hS Y.1 Y.2
  have := modulePushforward_additive B S hS f
  ((Functor.rightDerivedCompIso (globalSectionsFunctor.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
      (forget₂ _ AddCommGrpCat.{u + 1}) i).app F).symm ≪≫
    ((Functor.rightDerivedIsoOfNatIso (globalSectionsModulePushforwardIso B S hS f).symm i).app
      F) ≪≫
    (Functor.rightDerivedCompIso (modulePushforward B S hS f ⋙ globalSectionsFunctor.{u + 1, u, u,
      u} (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
      (forget₂ _ AddCommGrpCat.{u + 1}) i).app F ≪≫
    (forget₂ _ AddCommGrpCat.{u + 1}).mapIso
      (cohomologyCollapseIsoOfIsAffineHom B S hS f hf F hF i)

end Cohomology

end AlgebraicGeometry.Space

end

end
