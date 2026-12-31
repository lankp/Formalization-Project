/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CohomologyFinitenessNoetherian/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.CechCohomologyInTheDerivedCategory
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import SchemeTheory.CohomologyOfSchemes.IdealPowerCohomologySequence
public import SchemeTheory.LimitsOfSchemes.SituationProjective
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Openness
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# Finiteness of cohomology by descending induction

Let `X` be proper over the spectrum of a Noetherian ring `A`.

## Main results

* `AlgebraicGeometry.forall_moduleFinite_cohomology_ringBase_of_exists_epi`: if every coherent
  module on `X` is a quotient of a coherent module with cohomology finite over `A`, then the
  cohomology of every coherent module is finite over `A`.
* `AlgebraicGeometry.exists_isZero_rightDerived_moduleGlobalSections_of_isProper`: there is a degree
  from which on the cohomology of every quasi-coherent module vanishes.
* `AlgebraicGeometry.moduleFinite_cohomology_ringBase_three_of_shortExact`: finiteness of the
  cohomology of a quotient.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.AffineBase

universe u

namespace Module

/-- Over a Noetherian ring, the middle module of an exact sequence of three modules is finite if the
two others are. -/
theorem finite_of_exact_of_isNoetherianRing {A : Type*} [CommRing A] [IsNoetherianRing A]
    {M N P : Type*} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [AddCommGroup P] [Module A P] (hM : Module.Finite A M) (hP : Module.Finite A P)
    (a : M →ₗ[A] N) (b : N →ₗ[A] P) (h : Function.Exact a b) : Module.Finite A N :=
  have := hM
  have := hP
  have : IsNoetherian A M := isNoetherian_of_isNoetherianRing_of_finite A M
  have : IsNoetherian A P := isNoetherian_of_isNoetherianRing_of_finite A P
  have : IsNoetherian A N := isNoetherian_of_range_eq_ker a b (LinearMap.exact_iff.mp h).symm
  inferInstance

/-- The zero module is finite. -/
theorem finite_of_isZero {A : Type u} [CommRing A] {M : ModuleCat.{u} A}
    (h : CategoryTheory.Limits.IsZero M) : Module.Finite A M :=
  have : Subsingleton M := ModuleCat.subsingleton_of_isZero h
  have : Finite M := Finite.of_subsingleton
  inferInstance

end Module

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable (A : Type u) [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-! ### Propagation across a short exact sequence -/

/-- Let `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence of modules on a scheme over a Noetherian
ring `A`.  If `Hⁿ(X, ℱ₂)` and `Hⁿ⁺¹(X, ℱ₁)` are finite over `A`, then so is `Hⁿ(X, ℱ₃)`. -/
theorem moduleFinite_cohomology_ringBase_three_of_shortExact [IsNoetherianRing A]
    {S : ShortComplex X.Modules} (hS : S.ShortExact) (n : ℕ)
    (h₂ : Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj S.X₂)))
    (h₁ : Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived (n + 1)).obj S.X₁))) :
    Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj S.X₃)) :=
  have hex : Function.Exact
      (((DCAG.Cohomology.FormalFunctions.cohomologyDeltaFunctor X).functor n).map S.g)
      ((DCAG.Cohomology.FormalFunctions.cohomologyDeltaFunctor X).δ hS n) :=
    (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
      ((DCAG.Cohomology.FormalFunctions.cohomologyDeltaFunctor X).exact_δ₁ hS n)
  Module.finite_of_exact_of_isNoetherianRing h₂ h₁
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).map
      (((DCAG.Cohomology.FormalFunctions.cohomologyDeltaFunctor X).functor n).map S.g)).hom
    ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).map
      ((DCAG.Cohomology.FormalFunctions.cohomologyDeltaFunctor X).δ hS n)).hom
    (fun x => hex x)

/-! ### Above the vanishing bound there is nothing to assume -/

/-- For `X` proper over `Spec A` there is a degree from which on the cohomology of every
quasi-coherent module vanishes. -/
theorem exists_isZero_rightDerived_moduleGlobalSections_of_isProper [IsProper f] :
    ∃ N : ℕ, ∀ F : X.Modules, F.IsQuasicoherent →
      ∀ n : ℕ, N ≤ n → IsZero (((moduleGlobalSections X).rightDerived n).obj F) := by
  have : CompactSpace X := (AlgebraicGeometry.quasiCompact_iff_compactSpace f).mp inferInstance
  have hsep : IsSeparated (terminal.from X) := by
    have : IsSeparated (f ≫ terminal.from (Spec (.of A))) := inferInstance
    simpa using this
  have : IsAffineHom (pullback.diagonal (terminal.from X)) := inferInstance
  obtain ⟨t, U, hU, hcover⟩ :=
    exists_fin_affine_cover_of_isCompact (⊤ : X.Opens) (by
      change IsCompact (Set.univ : Set X); exact isCompact_univ)
  refine ⟨t, fun F hF n hn => ?_⟩
  have := hF
  exact (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff (moduleGlobalSections X) n F).2
    ((isZero_rightDerivedPlus_moduleGlobalSections_iff_isZero_Hgroup X F n).2
      (DCAG.Cohomology.FiniteCover.isZero_Hgroup_of_finite_affine_cover X F U hU ⊤ hcover n hn))

/-- For `X` proper over `Spec A` there is a degree from which on the cohomology of every
quasi-coherent module is finite over `A`. -/
theorem exists_forall_moduleFinite_cohomology_ringBase_of_le_of_isProper [IsProper f] :
    ∃ N : ℕ, ∀ F : X.Modules, F.IsQuasicoherent → ∀ n : ℕ, N ≤ n → Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F)) := by
  obtain ⟨N, hN⟩ := exists_isZero_rightDerived_moduleGlobalSections_of_isProper A f
  exact ⟨N, fun F hF n hn => Module.finite_of_isZero
    (((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom)).map_isZero
      (hN F hF n hn))⟩

/-! ### The descending induction -/

/-- **Stacks 02O6.** Suppose that the cohomology of every coherent module on `X` is finite over `A`
in the degrees `≥ N`, and that every coherent module is a quotient of a coherent module with
cohomology finite over `A` in every degree.  Then the cohomology of every coherent module is finite
over `A` in every degree. -/
theorem forall_moduleFinite_cohomology_ringBase_of_exists_epi_of_le [IsNoetherianRing A] (N : ℕ)
    (hN : ∀ G : X.Modules, SheafOfModules.IsCoherent G → ∀ n : ℕ, N ≤ n → Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj G)))
    (hgen : ∀ G : X.Modules, SheafOfModules.IsCoherent G →
      ∃ E : X.Modules, SheafOfModules.IsCoherent E ∧
        (∀ n : ℕ, Module.Finite A
          ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
            (((moduleGlobalSections X).rightDerived n).obj E))) ∧ ∃ φ : E ⟶ G, Epi φ) :
    ∀ G : X.Modules, SheafOfModules.IsCoherent G → ∀ n : ℕ, Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj G)) := by
  have key : ∀ d : ℕ, ∀ G : X.Modules, SheafOfModules.IsCoherent G →
      ∀ n : ℕ, N ≤ n + d → Module.Finite A
        ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
          (((moduleGlobalSections X).rightDerived n).obj G)) := by
    intro d
    induction d with
    | zero => exact fun G hG n hn => hN G hG n (by lia)
    | succ d ih =>
      intro G hG n hn
      by_cases hnd : N ≤ n + d
      · exact ih G hG n hnd
      obtain ⟨E, hE, hEfin, φ, hφ⟩ := hgen G hG
      have := hE
      have := hG
      have hker : SheafOfModules.IsCoherent (kernel φ) := DCAG.SheafOfModules.isCoherent_kernel φ
      have hSE : (ShortComplex.kernelSequence φ).ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.kernelSequence_exact φ) inferInstance hφ
      exact moduleFinite_cohomology_ringBase_three_of_shortExact A f hSE n (hEfin n)
        (ih (kernel φ) hker (n + 1) (by lia))
  exact fun G hG n => key N G hG n (by lia)

/-- **Stacks 02O6.** Let `X` be proper over the spectrum of a Noetherian ring `A`.  If every
coherent module on `X` is a quotient of a coherent module with cohomology finite over `A` in every
degree, then the cohomology of every coherent module is finite over `A` in every degree. -/
theorem forall_moduleFinite_cohomology_ringBase_of_exists_epi [IsNoetherianRing A] [IsProper f]
    (hgen : ∀ G : X.Modules, SheafOfModules.IsCoherent G →
      ∃ E : X.Modules, SheafOfModules.IsCoherent E ∧
        (∀ n : ℕ, Module.Finite A
          ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
            (((moduleGlobalSections X).rightDerived n).obj E))) ∧ ∃ φ : E ⟶ G, Epi φ) :
    ∀ G : X.Modules, SheafOfModules.IsCoherent G → ∀ n : ℕ, Module.Finite A
      ((ModuleCat.restrictScalars ((Scheme.ΓSpecIso (.of A)).inv ≫ f.appTop).hom).obj
        (((moduleGlobalSections X).rightDerived n).obj G)) := by
  obtain ⟨N, hN⟩ := exists_forall_moduleFinite_cohomology_ringBase_of_le_of_isProper A f
  refine forall_moduleFinite_cohomology_ringBase_of_exists_epi_of_le A f N
    (fun G hG n hn => hN G ?_ n hn) hgen
  have := hG
  exact SheafOfModules.isQuasicoherent_of_isCoherent G

end AlgebraicGeometry

end
