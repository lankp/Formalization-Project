/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CohenMacaulayLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.CoherentCohomology
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.LocallyShiftedSingle
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulayCharacterization
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
import Preliminaries.CohomologyOfSheaves.TorAmplitudeStalkwise
import Preliminaries.SheavesOfModules.StalkSkyscraperAdjunction

/-!
# Cohen–Macaulay local rings and dualizing complexes

Let `X` be a locally Noetherian scheme with a dualizing complex `K`. The local ring at `x` is
Cohen–Macaulay if and only if all but one of the cohomology sheaves of `K` have vanishing stalk at
`x`.

## Main results

* `DCAG.Duality.isCohenMacaulayLocalRing_iff_concentrated`: a Noetherian local ring with a dualizing
  complex is Cohen–Macaulay if and only if the complex is concentrated in one degree.
* `DCAG.Duality.isCohenMacaulayLocalRing_localization_iff`: the same for the localizations of a
  Noetherian ring with a dualizing complex.
* `DCAG.Duality.isCohenMacaulayLocalRing_stalk_iff_stalkwise`: the same for the stalks of a scheme.

## References

* [Stacks Project, Tag 0AWT](https://stacks.math.columbia.edu/tag/0AWT)
* [Stacks Project, Tag 0AWS](https://stacks.math.columbia.edu/tag/0AWS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u w

namespace DCAG.Duality

section RingLevel

attribute [local instance] HasDerivedCategory.standard

/-- Shifting a complex shifts its cohomology: `H^i(K⟦m⟧) = H^{m+i}(K)`. -/
private def homologyShiftObjIso {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (m i j : ℤ) (h : m + i = j) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj (K⟦m⟧) ≅
      (DerivedCategory.homologyFunctor (ModuleCat.{u} A) j).obj K :=
  ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) 0).shiftIso m i j h).app K

/-- Being concentrated in one cohomological degree is invariant under shifting. -/
private lemma concentrated_shift_iff {A : Type u} [CommRing A]
    (K : DerivedCategory (ModuleCat.{u} A)) (m : ℤ) :
    Dualizing.IsCohomologicallyConcentratedInOneDegree (K⟦m⟧) ↔
      Dualizing.IsCohomologicallyConcentratedInOneDegree K := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨m + n, fun i hi ↦
      (hn (i - m) (by lia)).of_iso (homologyShiftObjIso K m (i - m) i (by lia)).symm⟩
  · rintro ⟨n, hn⟩
    exact ⟨n - m, fun i hi ↦
      (hn (m + i) (by lia)).of_iso (homologyShiftObjIso K m i (m + i) rfl)⟩

/-- A Noetherian local ring with a dualizing complex is Cohen–Macaulay if and only if the complex is
concentrated in one cohomological degree ([Stacks, Tag 0AWS] without normalization). -/
theorem isCohenMacaulayLocalRing_iff_concentrated {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] (K : DerivedCategory (ModuleCat.{u} A))
    (hK : Dualizing.IsDualizingComplex K) :
    IsCohenMacaulayLocalRing A ↔ Dualizing.IsCohomologicallyConcentratedInOneDegree K := by
  obtain ⟨m, hm⟩ := Dualizing.exists_isNormalizedDualizingComplex_shift.{u, 0} K hK
  exact ((Dualizing.isCohenMacaulay_tfae_dualizingComplex (K⟦-m⟧) hm).out 1 2).trans
    (concentrated_shift_iff K (-m))

/-- A module is zero if and only if its restriction of scalars is. -/
private lemma isZero_restrictScalars_iff {R S : Type u} [CommRing R] [CommRing S] (f : R →+* S)
    (M : ModuleCat.{u} S) :
    Limits.IsZero ((ModuleCat.restrictScalars f).obj M) ↔ Limits.IsZero M := by
  simp only [ModuleCat.isZero_iff_subsingleton]
  exact Iff.rfl

/-- The cohomology of the derived localization at `p` vanishes if and only if the localization at
`p` of the cohomology does. -/
private lemma isZero_localizedHomology_iff {A : Type u} [CommRing A]
    (p : Ideal A) [p.IsPrime] (K : DerivedCategory (ModuleCat.{u} A)) (i : ℤ) :
    Limits.IsZero
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} (Localization.AtPrime p)) i).obj
          ((DCAG.PseudoCoherence.derivedExtensionScalars
            (algebraMap A (Localization.AtPrime p))).obj K)) ↔
      Subsingleton (LocalizedModule p.primeCompl
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj K)) := by
  rw [← isZero_restrictScalars_iff (algebraMap A (Localization.AtPrime p)),
    ← (Dualizing.localizedHomologyIso p.primeCompl (Localization.AtPrime p) K i).isZero_iff,
    ModuleCat.isZero_iff_subsingleton]

/-- A localization of a Noetherian ring with a dualizing complex is Cohen–Macaulay if and only if
the cohomology of the complex localizes to zero in all but one degree. -/
theorem isCohenMacaulayLocalRing_localization_iff {A : Type u} [CommRing A]
    [IsNoetherianRing A] (ω : DerivedCategory (ModuleCat.{u} A))
    (hω : Dualizing.IsDualizingComplex ω) (p : Ideal A) [p.IsPrime] :
    IsCohenMacaulayLocalRing (Localization.AtPrime p) ↔
      ∃ n : ℤ, ∀ i : ℤ, i ≠ n → Subsingleton (LocalizedModule p.primeCompl
        ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj ω)) := by
  let : IsNoetherianRing (Localization.AtPrime p) :=
    IsLocalization.isNoetherianRing p.primeCompl _ inferInstance
  have hL : Dualizing.IsDualizingComplex
      ((DCAG.PseudoCoherence.derivedExtensionScalars
        (algebraMap A (Localization.AtPrime p))).obj ω) :=
    Dualizing.isDualizingComplex_localization p.primeCompl ω hω
  rw [isCohenMacaulayLocalRing_iff_concentrated _ hL]
  exact exists_congr fun n ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
    isZero_localizedHomology_iff p ω i

end RingLevel

/-- The stalk at a point of an affine open is Cohen–Macaulay if and only if the localization at the
corresponding prime is. -/
private lemma isCohenMacaulayLocalRing_stalk_iff_localization {X : Scheme.{u}}
    [IsLocallyNoetherian X] {U : X.Opens} (hU : IsAffineOpen U) {x : X} (hx : x ∈ U) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) ↔
      IsCohenMacaulayLocalRing (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hx⟩
  let : (hU.primeIdealOf ⟨x, hx⟩).asIdeal.IsPrime := (hU.primeIdealOf ⟨x, hx⟩).isPrime
  let : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hx⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hx⟩
  exact _root_.isCohenMacaulayLocalRing_iff_of_ringEquiv
    (IsLocalization.algEquiv (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (X.presheaf.stalk x)
      (Localization.AtPrime (hU.primeIdealOf ⟨x, hx⟩).asIdeal)).toRingEquiv

section StalkwiseCriterion

open DCAG.AlgebraicGeometry.CoherentTFAE DCAG.AlgebraicGeometry.FiniteDirectImageCoherent

/-- If `F|_U` is the pullback of `N^~` along `U ≅ Spec Γ(X, U)`, then the module of sections of `F`
over the affine open `U` is `N`. -/
private noncomputable def specModuleIsoOfTildeIso {X : Scheme.{u}} (F : X.Modules)
    {U : X.Opens} (hU : IsAffineOpen U) (N : ModuleCat.{u} Γ(X, U))
    (e : F.restrict U.ι ≅ (Scheme.Modules.pullback hU.isoSpec.hom).obj (tilde N)) :
    specModule F hU ≅ N :=
  (Scheme.Modules.restrictFunctor hU.isoSpec.inv ⋙ moduleSpecΓFunctor).mapIso e ≪≫
    moduleSpecΓFunctor.mapIso
      ((Scheme.Modules.restrictFunctor hU.isoSpec.inv).mapIso
        ((Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app (tilde N)).symm) ≪≫
    moduleSpecΓFunctor.mapIso (restrictIsoSelf hU.isoSpec.symm (tilde N)) ≪≫
    (tilde.toTildeΓNatIso.app N).symm

/-- A dualizing model on an affine open computes the sections of every cohomology sheaf, one model
for all degrees. -/
private lemma exists_specModule_homology_iso {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    {U : X.Opens} (hU : IsAffineOpen U) (h : HasDualizingModelOn K U hU) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), Dualizing.IsDualizingComplex ω ∧
      ∀ i : ℤ, Nonempty (specModule ((DerivedCategory.homologyFunctor X.Modules i).obj K) hU ≅
        (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard U.toScheme.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, ⟨e⟩⟩ := h
  refine ⟨ω, hω, fun i ↦ ⟨specModuleIsoOfTildeIso _ hU _ ?_⟩⟩
  exact ((Dualizing.mapDerivedCategoryHomologyIso
      (Scheme.Modules.restrictFunctor U.ι) i).app K).symm ≪≫
    (DerivedCategory.homologyFunctor _ i).mapIso e ≪≫
    (Dualizing.mapDerivedCategoryHomologyIso
      (tilde.functor Γ(X, U) ⋙ Scheme.Modules.restrictFunctor hU.isoSpec.hom) i).app ω ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback hU.isoSpec.hom).app _

/-- The localizations of two isomorphic modules vanish together. -/
private lemma subsingleton_localizedModule_congr {R : Type*} [CommRing R] (S : Submonoid R)
    {M N : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) :
    Subsingleton (LocalizedModule S M) ↔ Subsingleton (LocalizedModule S N) :=
  Equiv.subsingleton_congr (IsLocalizedModule.iso S
    ((LocalizedModule.mkLinearMap S N).comp (e : M →ₗ[R] N))).toEquiv

/-- The stalk of a quasi-coherent module at a point of an affine open vanishes if and only if the
localization of its module of sections does. -/
private lemma subsingleton_stalk_iff_subsingleton_localizedSpecModule {X : Scheme.{u}}
    (F : X.Modules) [F.IsQuasicoherent] {U : X.Opens} (hU : IsAffineOpen U) {x : X}
    (hx : x ∈ U) :
    Subsingleton (F.presheaf.stalk x) ↔
      Subsingleton (LocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
        (specModule F hU)) := by
  let := DCAG.ModuleStalkSpecialization.sectionsStalkModule F hx
  have : IsLocalizedModule (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
      (DCAG.ModuleStalkSpecialization.germₗ F hx) :=
    DCAG.ModuleStalkSpecialization.isLocalizedModule_germₗ F hU hx
  exact (Equiv.subsingleton_congr (IsLocalizedModule.iso
    (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    ((DCAG.ModuleStalkSpecialization.germₗ F hx).comp
      (specModuleIsoSections F ⟨U, hU⟩).toLinearEquiv.toLinearMap)).toEquiv).symm

/-- On an affine open `U` there is a dualizing complex `ω` over `Γ(X, U)` such that for every point
`y` of `U` and every `i` the stalk at `y` of the `i`-th cohomology sheaf of `K` vanishes if and only
if `H^i(ω)` localizes to zero at the prime of `y`. -/
private lemma exists_model_stalk_translation {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : IsDualizingComplex K) {U : X.Opens} (hU : IsAffineOpen U) :
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    letI := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), Dualizing.IsDualizingComplex ω ∧
      ∀ (i : ℤ) (y : X) (hy : y ∈ U),
        (Subsingleton (((DerivedCategory.homologyFunctor X.Modules i).obj K).presheaf.stalk y) ↔
          Subsingleton (LocalizedModule (hU.primeIdealOf ⟨y, hy⟩).asIdeal.primeCompl
            ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, U)) i).obj ω))) := by
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, hiso⟩ := exists_specModule_homology_iso hU (hK U hU)
  refine ⟨ω, hω, fun i y hy ↦ ?_⟩
  have : _root_.SheafOfModules.IsCoherent ((DerivedCategory.homologyFunctor X.Modules i).obj K) :=
    isCoherent_homology_of_isDualizingComplex hK i
  have : ((DerivedCategory.homologyFunctor X.Modules i).obj K).IsQuasicoherent :=
    (isQuasicoherent_isFiniteType_of_isCoherent _).1
  exact (subsingleton_stalk_iff_subsingleton_localizedSpecModule _ hU hy).trans
    (subsingleton_localizedModule_congr _ (hiso i).some.toLinearEquiv)

/-- **[Stacks, Tag 0AWT], part (2).** The local ring at `x` is Cohen–Macaulay if and only if all but
one of the cohomology sheaves of the dualizing complex `K` have vanishing stalk at `x`. -/
theorem isCohenMacaulayLocalRing_stalk_iff_stalkwise {X : Scheme.{u}}
    [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]
    (K : DerivedCategory X.Modules) (hK : IsDualizingComplex K) (x : X) :
    IsCohenMacaulayLocalRing (X.presheaf.stalk x) ↔
      ∃ n : ℤ, ∀ i : ℤ, i ≠ n →
        Subsingleton (((DerivedCategory.homologyFunctor X.Modules i).obj K).presheaf.stalk x) := by
  obtain ⟨-, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  let := HasDerivedCategory.standard (ModuleCat.{u} Γ(X, U))
  obtain ⟨ω, hω, htr⟩ := exists_model_stalk_translation hK hU
  let : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.IsPrime := (hU.primeIdealOf ⟨x, hxU⟩).isPrime
  rw [isCohenMacaulayLocalRing_stalk_iff_localization hU hxU,
    isCohenMacaulayLocalRing_localization_iff ω hω (hU.primeIdealOf ⟨x, hxU⟩).asIdeal]
  exact exists_congr fun n ↦ forall_congr' fun i ↦ imp_congr_right fun _ ↦
    (htr i x hxU).symm

end StalkwiseCriterion

end DCAG.Duality
