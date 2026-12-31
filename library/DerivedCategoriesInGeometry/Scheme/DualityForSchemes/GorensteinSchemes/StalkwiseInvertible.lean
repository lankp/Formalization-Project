/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/StalkwiseInvertible.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.InvertibleHomologySingle
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorScalarEquivalence
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocalCriterionInvertible
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle
import all DerivedCategoriesInGeometry.Scheme.DualityForSchemes.CohenMacaulayLocus

/-!
# Gorenstein local rings and the stalks of a dualizing complex

Let `X` be a locally Noetherian scheme with a dualizing complex `K`.  The local ring at a point `x`
is Gorenstein exactly when the derived stalk `K_x` is an invertible object of `D(𝒪_{X,x})`.

## Main results

* `DCAG.Duality.nonempty_localizedModule_linearEquiv_stalk`: the stalk of a quasi-coherent module at
  a point of an affine open `U` is a localization of its sections over `U`.
* `DCAG.Duality.isGorensteinLocalRing_stalk_iff_isInvertible_derivedStalk`: this equivalence.

## Implementation notes

The monoidal structure of `D(𝒪_{X,x})` exists for the model `HasDerivedCategory.standard`, and the
derived stalk functor has one universe for both of its derived categories.  Hence the morphisms of
`D(𝒪_X)` lie in `Type (u + 1)` here.

## References

* [Stacks Project, Tag 0BFQ](https://stacks.math.columbia.edu/tag/0BFQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u w

namespace DCAG.Duality

section RingLevel

attribute [local instance] HasDerivedCategory.standard

/-- The isomorphism of localized modules induced by an isomorphism of modules. -/
private noncomputable def localizedModuleCongr {R : Type u} [CommRing R] (S : Submonoid R)
    {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    LocalizedModule S M ≃ₗ[R] LocalizedModule S N :=
  IsLocalizedModule.iso S ((LocalizedModule.mkLinearMap S N).comp (e : M →ₗ[R] N))

/-- The localization of `H^i(ω)` at `S` is `H^i(ω ⊗^L B)`, as an `A`-module, for a localization `B`
of `A` at `S`. -/
private noncomputable def localizedHomologyIsoOfIsLocalization
    {A : Type u} [CommRing A] (S : Submonoid A) {B : Type u} [CommRing B] [Algebra A B]
    [IsLocalization S B] (ω : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    ModuleCat.of A (LocalizedModule S
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj ω)) ≅
      (ModuleCat.restrictScalars (algebraMap A B)).obj
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} B) i).obj
          ((DCAG.PseudoCoherence.derivedExtensionScalars (algebraMap A B)).obj ω)) := by
  let U := ModuleCat.uliftFunctor.{u, u} A
  let Kbig := U.mapDerivedCategory.obj ω
  let eHom := (DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso U i).app ω
  let eLoc := (CochainComplex.DerivedTensor.derivedExtensionScalarsLocalizationHomologyIso
    (R := A) (A := B) S i).app Kbig
  let eLift := (CochainComplex.DerivedTensor.localizedModuleFunctor.{u, u} S).mapIso eHom
  let H := (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj ω
  let eULift := Dualizing.localizedModuleUliftIso (R := A) S (M := H)
  exact (eLoc ≪≫ eLift ≪≫ eULift).symm

/-- An `A`-linear isomorphism of two `B`-modules is `B`-linear when `B` is a localization of `A`. -/
private noncomputable def isoOfRestrictScalarsIso {A : Type u} [CommRing A] (S : Submonoid A)
    {B : Type u} [CommRing B] [Algebra A B] [IsLocalization S B] {M N : ModuleCat.{u} B}
    (e : (ModuleCat.restrictScalars (algebraMap A B)).obj M ≅
      (ModuleCat.restrictScalars (algebraMap A B)).obj N) :
    M ≅ N := by
  letI : Module A (M : Type u) := Module.compHom _ (algebraMap A B)
  letI : Module A (N : Type u) := Module.compHom _ (algebraMap A B)
  letI : IsScalarTower A B (M : Type u) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  letI : IsScalarTower A B (N : Type u) := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have e' : (M : Type u) ≃ₗ[A] (N : Type u) := e.toLinearEquiv
  exact (LinearEquiv.extendScalarsOfIsLocalization S B e').toModuleIso

end RingLevel

section Stalkwise

open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

variable {X : Scheme.{u}} [IsLocallyNoetherian X]

/-- **The stalk of a quasi-coherent module `F` at a point `y` of an affine open `U` is the
localization at the prime of `y`** of any `Γ(X, U)`-module `N` isomorphic to the sections of `F`
over `U`. -/
lemma nonempty_localizedModule_linearEquiv_stalk {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {N : ModuleCat.{u} Γ(X, U)}
    (e : specModule F hU ≅ N) {y : X} (hy : y ∈ U) :
    letI := DCAG.ModuleStalkSpecialization.sectionsStalkModule F hy
    Nonempty (LocalizedModule (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl N ≃ₗ[Γ(X, U)]
      F.presheaf.stalk y) := by
  let := DCAG.ModuleStalkSpecialization.sectionsStalkModule F hy
  have : IsLocalizedModule (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      (DCAG.ModuleStalkSpecialization.germₗ F hy) :=
    DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ _ hU hy
  exact ⟨(localizedModuleCongr _ e.toLinearEquiv).symm ≪≫ₗ
    IsLocalizedModule.iso (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
      ((DCAG.ModuleStalkSpecialization.germₗ F hy).comp
        (DCAG.AlgebraicGeometry.FiniteDirectImageCoherent.specModuleIsoSections F
          ⟨U, hU⟩).toLinearEquiv.toLinearMap)⟩

/-- Over an affine open `U` there is a dualizing complex `ω` over `Γ(X, U)` such that, at every
point `y` of `U` and in every degree `i`, the stalk of `H^i(K)` at `y` is the localization of
`H^i(ω)` at the prime of `y`. -/
private lemma exists_isDualizingComplex_localizedModule_equiv [HasDerivedCategory.{w} X.Modules]
    {K : DerivedCategory X.Modules} (hK : IsDualizingComplex K)
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), Dualizing.IsDualizingComplex ω ∧
      ∀ (i : ℤ) (y : X) (hy : y ∈ U),
        letI := DCAG.ModuleStalkSpecialization.sectionsStalkModule
          ((DerivedCategory.homologyFunctor X.Modules i).obj K) hy
        Nonempty (LocalizedModule (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω) ≃ₗ[Γ(X, U)]
          ((DerivedCategory.homologyFunctor X.Modules i).obj K).presheaf.stalk y) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, hiso⟩ := exists_specModule_homology_iso hU (hK U hU)
  refine ⟨ω, hω, fun i y hy ↦ ?_⟩
  let := DCAG.ModuleStalkSpecialization.sectionsStalkModule
    ((DerivedCategory.homologyFunctor X.Modules i).obj K) hy
  have : _root_.SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules i).obj K) :=
    isCoherent_homology_of_isDualizingComplex hK i
  have : ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent :=
    (isQuasicoherent_isFiniteType_of_isCoherent _).1
  exact nonempty_localizedModule_linearEquiv_stalk _ hU (hiso i).some hy

/-- The derived stalk `K_x` is invertible in `D(𝒪_{X,x})` exactly when `ω ⊗^L 𝒪_{X,x}` is, for an
affine open `U` containing `x` and an object `ω` of `D(Γ(X, U))` such that the localization of
`H^i(ω)` at the prime of `x` is the stalk of `H^i(K)` for every `i`. -/
private theorem isInvertible_derivedStalk_iff_of_localizedModule_equiv {X : Scheme.{u}}
    [HasDerivedCategory.{u + 1} X.Modules] (K : DerivedCategory X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hxU : x ∈ U)
    (ω : @DerivedCategory (ModuleCat.{u} Γ(X, U)) _ _ (HasDerivedCategory.standard _))
    (e : letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
      ∀ i : ℤ,
        letI := DCAG.ModuleStalkSpecialization.sectionsStalkModule
          ((DerivedCategory.homologyFunctor X.Modules i).obj K) hxU
        Nonempty (LocalizedModule (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω) ≃ₗ[Γ(X, U)]
          ((DerivedCategory.homologyFunctor X.Modules i).obj K).presheaf.stalk x)) :
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
    letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (X.presheaf.stalk x)).choose
    letI : Algebra Γ(X, U) (X.presheaf.stalk x) :=
      X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
    MonoidalCategory.IsInvertible ((AlgebraicGeometry.derivedStalkFunctor x).obj K) ↔
      MonoidalCategory.IsInvertible ((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap Γ(X, U) (X.presheaf.stalk x))).obj ω) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (X.presheaf.stalk x)).choose
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
  let : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  have hdeg : ∀ i : ℤ,
      (DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) i).obj
          ((DCAG.PseudoCoherence.derivedExtensionScalars
            (algebraMap Γ(X, U) (X.presheaf.stalk x))).obj ω) ≅
        (DerivedCategory.homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) i).obj
          ((AlgebraicGeometry.derivedStalkFunctor x).obj K) := by
    intro i
    refine isoOfRestrictScalarsIso (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl ?_
    refine (localizedHomologyIsoOfIsLocalization _ ω i).symm ≪≫
      (e i).some.toModuleIso ≪≫
      (ModuleCat.restrictScalars (algebraMap Γ(X, U) (X.presheaf.stalk x))).mapIso
        ((Dualizing.mapDerivedCategoryHomologyIso
          (DCAG.ModuleSkyscraper.modulesStalkFunctor X x) i).app K).symm
  refine Iff.trans (Dualizing.isInvertible_iff_homology_concentrated_free _) ?_
  refine Iff.trans ?_ (Dualizing.isInvertible_iff_homology_concentrated_free _).symm
  exact exists_congr fun n ↦ and_congr
    (forall_congr' fun i ↦ imp_congr_right fun _ ↦ (hdeg i).isZero_iff.symm)
    ⟨fun ⟨e⟩ ↦ ⟨hdeg n ≪≫ e⟩, fun ⟨e⟩ ↦ ⟨(hdeg n).symm ≪≫ e⟩⟩

/-- **The local ring at a point `x` of a locally Noetherian scheme with a dualizing complex `K` is
Gorenstein exactly when the derived stalk `K_x` is an invertible object of `D(𝒪_{X,x})`**
[Stacks, Tag 0BFQ (1)(b)]. -/
@[stacks 0BFQ "part (1)(b)"]
theorem isGorensteinLocalRing_stalk_iff_isInvertible_derivedStalk
    [HasDerivedCategory.{u + 1} X.Modules] (K : DerivedCategory X.Modules)
    (hK : IsDualizingComplex K) (x : X) :
    letI := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
    letI := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
      (X.presheaf.stalk x)).choose
    Dualizing.IsGorensteinLocalRing (X.presheaf.stalk x) ↔
      MonoidalCategory.IsInvertible ((AlgebraicGeometry.derivedStalkFunctor x).obj K) := by
  let := HasDerivedCategory.standard (ModuleCat.{u} (X.presheaf.stalk x))
  let := (DerivedCategory.Invertible.derivedCategory_symmetricMonoidalCategory
    (X.presheaf.stalk x)).choose
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  let : Algebra Γ(X, U) (X.presheaf.stalk x) :=
    X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U)
  let : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  obtain ⟨ω, hω, htr⟩ := exists_isDualizingComplex_localizedModule_equiv hK hU
  have hωB : Dualizing.IsDualizingComplex
      ((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap Γ(X, U) (X.presheaf.stalk x))).obj ω) :=
    Dualizing.isDualizingComplex_localization
      (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.primeCompl ω hω
  exact (Dualizing.isGorensteinLocalRing_iff_isInvertible (X.presheaf.stalk x) _ hωB).trans
    (isInvertible_derivedStalk_iff_of_localizedModule_equiv K hU hxU ω
      fun i ↦ htr i x hxU).symm

end Stalkwise

end DCAG.Duality

end
