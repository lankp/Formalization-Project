/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CohomologyTensorBaseChartComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.BaseChartTensorByBaseModule
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyOverBaseFilteredColimits
public import Preliminaries.CommutativeAlgebra.Flat.TensorFunctorUniverse
public import Preliminaries.ModulesOnSites.Sheaf.TensorByBaseModuleOfHomLinearIso
public import SchemeTheory.LimitsOfSchemes.DerivedFunctorAdditive
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelLinear

/-!
# Cohomology commutes with the tensor product with a flat module

Let `f : X ⟶ Y` be a morphism of algebraic spaces with `X` quasi-compact and quasi-separated, `Y =
Spec A` affine and `𝓕` a module on `X`. The functor `M ↦ H^i(X, 𝓕 ⊗_A M)` is `A`-linear and
preserves filtered colimits. So `H^i(X, 𝓕) ⊗_A M ⟶ H^i(X, 𝓕 ⊗_A M)` is an isomorphism for a flat
`M`, which is a filtered colimit of finite free modules.

## References

* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
* [Stacks Project, Tag 058G](https://stacks.math.columbia.edu/tag/058G)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.SiteModules
open DCAG.FlatDevissage
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DCAG.TensorByBaseModule hiding ringSheaf

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] AlgebraicGeometry.RingedSite.globalSectionsCommRing

universe v u

namespace CategoryTheory.Functor

/-- An `S`-linear functor is `R`-linear, for `R ⟶ S`. -/
theorem linear_ofRingHom {R S : Type*} [CommRing R] [CommRing S] {C D : Type*}
    [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [CategoryTheory.Linear S C] [CategoryTheory.Linear S D]
    (φ : R →+* S) (F : C ⥤ D) [Functor.Linear S F] :
    letI := CategoryTheory.Linear.ofRingHom (D := C) φ
    letI := CategoryTheory.Linear.ofRingHom (D := D) φ
    Functor.Linear R F :=
  let := CategoryTheory.Linear.ofRingHom (D := C) φ
  let := CategoryTheory.Linear.ofRingHom (D := D) φ
  ⟨fun f r ↦ F.map_smul (R := S) (φ r) f⟩

end CategoryTheory.Functor

namespace ModuleCat

/-- Restriction of scalars along `S ⟶ T` is `R`-linear, for `R ⟶ S`. -/
theorem linear_restrictScalars_comp {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] (φ : R →+* S) (g : S →+* T) (ρ : R →+* T) (hρ : ρ = g.comp φ) :
    letI := CategoryTheory.Linear.ofRingHom (D := ModuleCat.{v} T) ρ
    letI := CategoryTheory.Linear.ofRingHom (D := ModuleCat.{v} S) φ
    Functor.Linear R (ModuleCat.restrictScalars.{v} g) := by
  subst hρ
  let := CategoryTheory.Linear.ofRingHom (D := ModuleCat.{v} T) (g.comp φ)
  let := CategoryTheory.Linear.ofRingHom (D := ModuleCat.{v} S) φ
  exact ⟨fun f r ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)⟩

/-- Restriction of scalars along `R ⟶ T` is `R`-linear. -/
theorem linear_restrictScalars_base {R T : Type*} [CommRing R] [CommRing T] (g : R →+* T) :
    letI := CategoryTheory.Linear.ofRingHom (D := ModuleCat.{v} T) g
    Functor.Linear R (ModuleCat.restrictScalars.{v} g) :=
  let := CategoryTheory.Linear.ofRingHom (D := ModuleCat.{v} T) g
  ⟨fun _ _ ↦ ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl)⟩

end ModuleCat

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The homomorphism `A ⟶ Γ(Y, 𝒪_Y)`, the inverse of the evaluation on a terminal chart of `Y`. -/
def baseChartBaseRingHom (Y : AlgebraicSpaces B S hS) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) :
    baseChartRing B S hS Y V₀ →+*
      RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj :=
  (globalSectionsChartRingEquiv B S hS Y hV₀).symm.toRingHom

/-- The homomorphism `A ⟶ Γ(X, 𝒪_X)` of a morphism `f : X ⟶ Y` and a terminal chart of `Y`. -/
def baseChartGlobalSectionRingHom (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) :
    baseChartRing B S hS Y V₀ →+*
      RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj :=
  globalSectionRingHomOfHom _ (SmallEtale.topology B S hS X.1)
    (structureSheaf B S hS X.1 X.2) (baseChartCoefficientMap B S hS f hV₀)

/-- The homomorphism `A ⟶ Γ(X, 𝒪_X)` is the composite `A ⟶ Γ(Y, 𝒪_Y) ⟶ Γ(X, 𝒪_X)`. -/
theorem baseChartGlobalSectionRingHom_eq (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) :
    baseChartGlobalSectionRingHom B S hS f hV₀ =
      (globalSectionsRingHomSite B S hS f).comp (baseChartBaseRingHom B S hS Y hV₀) :=
  rfl

/-- Restriction of scalars along `A ⟶ Γ(Y, 𝒪_Y)`. -/
abbrev baseChartRestrictScalars (Y : AlgebraicSpaces B S hS) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) :
    ModuleCat.{u + 1} (RingCat.sectionsSubring
        (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj) ⥤
      ModuleCat.{u + 1} (baseChartRing B S hS Y V₀) :=
  ModuleCat.restrictScalars (baseChartBaseRingHom B S hS Y hV₀)

/-- The cohomology `H^i(X, -)` with values in `A`-modules. -/
abbrev cohomologyFunctorOverBaseChart (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    Modules.{u, u} B S hS X.1 X.2 ⥤ ModuleCat.{u + 1} (baseChartRing B S hS Y V₀) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i ⋙
      globalSectionsRestrictScalars B S hS f) ⋙
    baseChartRestrictScalars B S hS Y hV₀

/-- The functor `M ↦ H^i(X, 𝓕 ⊗_A M)` on `A`-modules. -/
def cohomologyTensorFunctor (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀)
    (𝓕 : Modules.{u, u} B S hS X.1 X.2) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    ModuleCat.{u} (baseChartRing B S hS Y V₀) ⥤
      ModuleCat.{u + 1} (baseChartRing B S hS Y V₀) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  tensorByBaseChartModule B S hS f hV₀ 𝓕 ⋙ cohomologyFunctorOverBaseChart B S hS f hV₀ i

/-- The functor `M ↦ H^i(X, 𝓕 ⊗_A M)` is additive. -/
instance additive_cohomologyTensorFunctor (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (𝓕 : Modules.{u, u} B S hS X.1 X.2) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i).Additive := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have h1 : (tensorByBaseChartModule B S hS f hV₀ 𝓕).Additive := inferInstance
  have h2 : ((globalSectionsFunctor.{u + 1, u, u, u}
      (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i).Additive :=
    inferInstance
  have h3 : (globalSectionsRestrictScalars B S hS f).Additive := inferInstance
  have h4 : (baseChartRestrictScalars B S hS Y hV₀).Additive := inferInstance
  dsimp only [cohomologyTensorFunctor, cohomologyFunctorOverBaseChart]
  infer_instance

/-- The functor `M ↦ H^i(X, 𝓕 ⊗_A M)` is `A`-linear. -/
theorem linear_cohomologyTensorFunctor (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (𝓕 : Modules.{u, u} B S hS X.1 X.2) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    letI := linearOfHom (baseChartRing B S hS Y V₀) (SmallEtale.topology B S hS X.1)
      (structureSheaf B S hS X.1 X.2) (baseChartCoefficientMap B S hS f hV₀)
    letI := Linear.ofRingHom (D := ModuleCat.{u + 1} (RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj))
      (baseChartGlobalSectionRingHom B S hS f hV₀)
    letI := Linear.ofRingHom (D := ModuleCat.{u + 1} (RingCat.sectionsSubring
      (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj))
      (baseChartBaseRingHom B S hS Y hV₀)
    Functor.Linear (baseChartRing B S hS Y V₀)
      (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  let : Linear (baseChartRing B S hS Y V₀) (Modules.{u, u} B S hS X.1 X.2) :=
    linearOfHom (baseChartRing B S hS Y V₀) (SmallEtale.topology B S hS X.1)
      (structureSheaf B S hS X.1 X.2) (baseChartCoefficientMap B S hS f hV₀)
  let := Linear.ofRingHom (D := ModuleCat.{u + 1} (RingCat.sectionsSubring
    (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O).obj))
    (baseChartGlobalSectionRingHom B S hS f hV₀)
  let := Linear.ofRingHom (D := ModuleCat.{u + 1} (RingCat.sectionsSubring
    (ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O).obj))
    (baseChartBaseRingHom B S hS Y hV₀)
  have hGS : Functor.Linear (baseChartRing B S hS Y V₀)
      (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)) :=
    Functor.linear_ofRingHom (baseChartGlobalSectionRingHom B S hS f hV₀)
      (globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
  have := ModuleCat.linear_restrictScalars_comp.{u + 1}
    (baseChartBaseRingHom B S hS Y hV₀)
    (globalSectionsRingHomSite B S hS f) (baseChartGlobalSectionRingHom B S hS f hV₀)
    (baseChartGlobalSectionRingHom_eq B S hS f hV₀)
  have := ModuleCat.linear_restrictScalars_base.{u + 1}
    (baseChartBaseRingHom B S hS Y hV₀)
  have : Functor.Linear (baseChartRing B S hS Y V₀)
      (tensorByBaseChartModule B S hS f hV₀ 𝓕) :=
    tensorByBaseModuleOfHom_linear (baseChartRing B S hS Y V₀)
      (SmallEtale.topology B S hS X.1) (structureSheaf B S hS X.1 X.2) 𝓕
      (baseChartCoefficientMap B S hS f hV₀)
  dsimp only [cohomologyTensorFunctor, cohomologyFunctorOverBaseChart]
  have : Functor.Linear (baseChartRing B S hS Y V₀)
      ((globalSectionsFunctor.{u + 1, u, u, u}
        (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i) :=
    inferInstance
  infer_instance

/-- If `X` is quasi-compact and quasi-separated, then `M ↦ H^i(X, 𝓕 ⊗_A M)` preserves filtered
colimits. -/
theorem preservesFilteredColimitsOfSize_cohomologyTensorFunctor
    (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (𝓕 : Modules.{u, u} B S hS X.1 X.2) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    PreservesFilteredColimitsOfSize.{u, u} (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) := by
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have hrest : PreservesColimitsOfSize.{u, u}
      (baseChartRestrictScalars B S hS Y hV₀) :=
    (ModuleCat.restrictCoextendScalarsAdj.{u + 1, u, u + 1}
      (baseChartBaseRingHom B S hS Y hV₀)).leftAdjoint_preservesColimits
  refine ⟨fun I _ _ ↦ ?_⟩
  have h1 : PreservesColimitsOfShape I (tensorByBaseChartModule B S hS f hV₀ 𝓕) :=
    (preservesColimitsOfSize_tensorByBaseChartModule B S hS f hV₀
      𝓕).preservesColimitsOfShape
  have h2 : PreservesColimitsOfShape I
      ((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i ⋙
        globalSectionsRestrictScalars B S hS f) :=
    ⟨fun {D} ↦ preservesColimit_cohomologyOverBase B S hS f hqc hqs i D⟩
  have h3 : PreservesColimitsOfShape I (baseChartRestrictScalars B S hS Y hV₀) :=
    hrest.preservesColimitsOfShape
  have h4 : PreservesColimitsOfShape I
      (((globalSectionsFunctor.{u + 1, u, u, u}
          (ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).rightDerived i ⋙
        globalSectionsRestrictScalars B S hS f) ⋙
          baseChartRestrictScalars B S hS Y hV₀) :=
    Limits.comp_preservesColimitsOfShape _ _
  exact Limits.comp_preservesColimitsOfShape _ _

/-! ### The comparison -/

/-- The isomorphism `H^i(X, 𝓕 ⊗_A A) ≅ H^i(X, 𝓕)`. -/
def cohomologyTensorFunctorUnitIso (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1}
    (hV₀ : IsTerminal V₀) (𝓕 : Modules.{u, u} B S hS X.1 X.2) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i).obj
        (unitModule (baseChartRing B S hS Y V₀)) ≅
      (cohomologyFunctorOverBaseChart B S hS f hV₀ i).obj 𝓕 :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  (cohomologyFunctorOverBaseChart B S hS f hV₀ i).mapIso
    (tensorByBaseChartModuleUnitIso B S hS f hV₀ 𝓕)

/-- The morphism `H^i(X, 𝓕) ⊗_A M ⟶ H^i(X, 𝓕 ⊗_A M)`, natural in `M`. -/
def cohomologyTensorComparison (f : X ⟶ Y)
    {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (𝓕 : Modules.{u, u} B S hS X.1 X.2) (i : ℕ) :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    haveI : Functor.Linear (baseChartRing B S hS Y V₀)
        (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) :=
      linear_cohomologyTensorFunctor B S hS f hV₀ 𝓕 i
    haveI : PreservesFilteredColimitsOfSize.{u, u}
        (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) :=
      preservesFilteredColimitsOfSize_cohomologyTensorFunctor B S hS f hV₀ hqc hqs 𝓕 i
    tensorLeftFunctor ((cohomologyTensorFunctor B S hS f hV₀ 𝓕 i).obj
        (unitModule (baseChartRing B S hS Y V₀))) ⟶
      cohomologyTensorFunctor B S hS f hV₀ 𝓕 i :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  haveI : Functor.Linear (baseChartRing B S hS Y V₀)
      (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) :=
    linear_cohomologyTensorFunctor B S hS f hV₀ 𝓕 i
  haveI : PreservesFilteredColimitsOfSize.{u, u}
      (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) :=
    preservesFilteredColimitsOfSize_cohomologyTensorFunctor B S hS f hV₀ hqc hqs 𝓕 i
  tensorComparisonUniv.{u, u + 1} (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i)

/-- If `X` is quasi-compact and quasi-separated and `M` flat, then
`H^i(X, 𝓕) ⊗_A M ⟶ H^i(X, 𝓕 ⊗_A M)` is an isomorphism. -/
theorem isIso_cohomologyTensorComparison_app_of_flat
    (f : X ⟶ Y) {V₀ : SmallEtale B S hS Y.1} (hV₀ : IsTerminal V₀)
    (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (𝓕 : Modules.{u, u} B S hS X.1 X.2) (i : ℕ)
    (M : ModuleCat.{u} (baseChartRing B S hS Y V₀))
    [Module.Flat (baseChartRing B S hS Y V₀) M] :
    have := hasInjectiveResolutions_modules B S hS X.1 X.2
    IsIso ((cohomologyTensorComparison B S hS f hV₀ hqc hqs 𝓕 i).app M) :=
  have := hasInjectiveResolutions_modules B S hS X.1 X.2
  have : Functor.Linear (baseChartRing B S hS Y V₀)
      (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) :=
    linear_cohomologyTensorFunctor B S hS f hV₀ 𝓕 i
  have : PreservesFilteredColimitsOfSize.{u, u}
      (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) :=
    preservesFilteredColimitsOfSize_cohomologyTensorFunctor B S hS f hV₀ hqc hqs 𝓕 i
  isIso_tensorComparisonUniv_app_of_flat
    (cohomologyTensorFunctor B S hS f hV₀ 𝓕 i) M

end AlgebraicGeometry.Space
