/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianTorsion/Cube/OpenAtUnit/FormalNeighbourhood.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.CohomologyOnSites.Cech.DegreeZeroAndSheafCondition
public import Preliminaries.CohomologyOnSites.Cech.FirstVanishingAndSections
public import Preliminaries.CohomologyOnSites.Cech.InjectivePresheafVanishing
public import Preliminaries.CohomologyOnSites.Cech.IntegralComplexIsAResolution
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.StalkFormalFunctionsComparison
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Descent.NonvanishingSectionNearFibre
public import SchemeTheory.Descent.TrivialModulePullback
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TorsionQuasicoherent.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.SemistableReduction.Curves.Models.PicardTorsionInjective
public import SchemeTheory.Varieties.FreeStalkBasis.BiprodPowStalk

/-!
# The thickenings of a fibre, and sections on them

Let `R` be a Noetherian ring, `I ⊆ R` an ideal, `f : P ⟶ Spec R` a proper morphism and `ℒ` a
coherent `𝒪_P`-module. Write `P_n = P ×_{Spec R} Spec(R / I^{n+1})`. By the theorem on formal
functions ([Stacks, Tag 02OB](https://stacks.math.columbia.edu/tag/02OB)) the images in
`Γ(ℒ / Iℒ)` of `Γ(ℒ / I^{c+1}ℒ)` and of `Γ(ℒ)` agree for some `c`.

## Main definitions

* `DCAG.FormalNeighbourhood.truncation`: the thickening `P_n`.

## Main results

* `DCAG.FormalNeighbourhood.ker_truncationι`: the ideal sheaf of `P_n` is `(I · 𝒪_P)ⁿ⁺¹`.
* `DCAG.FormalNeighbourhood.exists_forall_exists_π_eq_drop`: the images above agree.

## References

* [Stacks Project, Tag 02OB](https://stacks.math.columbia.edu/tag/02OB)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.FormalFunctions (baseIdealSheaf baseIdealSheaf_pow
  moduleGlobalSectionsRightDerivedZeroIso)
open DCAG.Algebraization (idealPowerQuotient idealPowerMultiple idealPowerQuotientDrop
  idealQuotientPushforwardIso idealQuotientPushforwardMap_π idealPowerQuotientDrop_π
  idealPowerQuotientDrop_π_assoc)

universe u

namespace DCAG.FormalNeighbourhood

variable {R : Type u} [CommRing R] {P : Scheme.{u}} (f : P ⟶ Spec (.of R)) (I : Ideal R)

/-! ### The thickenings -/

/-- The closed immersion `Spec(R / I^{n+1}) ⟶ Spec R`. -/
abbrev truncationBase (n : ℕ) : Spec (.of (R ⧸ I ^ (n + 1))) ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I ^ (n + 1))))

/-- The thickening `P_n = P ×_{Spec R} Spec(R / I^{n+1})`. -/
abbrev truncation (n : ℕ) : Scheme.{u} := pullback f (truncationBase I n)

/-- The closed immersion `P_n ⟶ P`. -/
abbrev truncationι (n : ℕ) : truncation f I n ⟶ P := pullback.fst f (truncationBase I n)

/-- `Spec(R / I^{n+1}) ⟶ Spec R` is a closed immersion. -/
instance isClosedImmersion_truncationBase (n : ℕ) :
    IsClosedImmersion (truncationBase I n) :=
  IsClosedImmersion.spec_of_quotient_mk (R := .of R) _

/-- `P_n ⟶ P` is a closed immersion. -/
instance isClosedImmersion_truncationι (n : ℕ) : IsClosedImmersion (truncationι f I n) :=
  inferInstanceAs (IsClosedImmersion (pullback.fst f (truncationBase I n)))

/-- The ideal sheaf of `P_n ⊆ P` is `(I · 𝒪_P) ^ (n + 1)`. -/
theorem ker_truncationι (n : ℕ) :
    (truncationι f I n).ker = baseIdealSheaf R I f ^ (n + 1) := by
  rw [← baseIdealSheaf_pow]
  exact (DCAG.PuncturedSpectrumPicard.baseIdealSheaf_eq_ker_pullback_fst _ _ _).symm

variable (L : P.Modules) [L.IsQuasicoherent]

/-- The theorem on formal functions at `p = 0`. For a coherent `ℒ` there is a `c` such that
every global section of `ℒ / I^{c+1}ℒ` agrees in `ℒ / Iℒ` with a global section of `ℒ`. -/
theorem exists_forall_exists_π_eq_drop [IsNoetherianRing R] [IsProper f] (L : P.Modules)
    (hL : SheafOfModules.IsCoherent L) :
    ∃ c : ℕ, ∀ t : Γ(idealPowerQuotient (baseIdealSheaf R I f) (c + 1) L, ⊤),
      ∃ s : Γ(L, ⊤),
        (cokernel.π (C := P.Modules)
            (idealPowerMultiple (baseIdealSheaf R I f) (0 + 1) L).ι).app ⊤ s =
          (idealPowerQuotientDrop (baseIdealSheaf R I f) (Nat.le_add_left 1 c) L).app ⊤ t := by
  obtain ⟨c, -, -, hrange⟩ :=
    DCAG.Cohomology.FormalFunctions.exists_uniform_bound_cohomology_idealPowerQuotient
      R f inferInstance I L hL 0
  refine ⟨c, fun t ↦ ?_⟩
  have hr := hrange 1 (c + 1) (by lia)
  set E := moduleGlobalSectionsRightDerivedZeroIso P
  set t' := (E.inv.app _).hom t
  have hmem : (((AlgebraicGeometry.moduleGlobalSections P).rightDerived 0).map
      (idealPowerQuotientDrop (baseIdealSheaf R I f) (Nat.le_add_left 1 c) L)).hom t' ∈
      LinearMap.range (((AlgebraicGeometry.moduleGlobalSections P).rightDerived 0).map
        (cokernel.π (C := P.Modules)
          (idealPowerMultiple (baseIdealSheaf R I f) 1 L).ι)).hom := by
    rw [← hr]
    exact ⟨t', rfl⟩
  obtain ⟨s', hs'⟩ := hmem
  refine ⟨(E.hom.app L).hom s', ?_⟩
  have nat {A B : P.Modules} (g : A ⟶ B) (u) := LinearMap.congr_fun
    (ModuleCat.hom_ext_iff.1 (E.hom.naturality g)) u
  have h1 := nat (cokernel.π (C := P.Modules)
    (idealPowerMultiple (baseIdealSheaf R I f) 1 L).ι) s'
  have h2 := nat (idealPowerQuotientDrop (baseIdealSheaf R I f) (Nat.le_add_left 1 c) L) t'
  have h3 : (E.hom.app _).hom t' = t := LinearMap.congr_fun (ModuleCat.hom_ext_iff.1
    (E.inv_hom_id_app (idealPowerQuotient (baseIdealSheaf R I f) (c + 1) L))) t
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at h1 h2
  exact h1.symm.trans ((congrArg _ hs').trans (h2.trans (congrArg _ h3)))

end DCAG.FormalNeighbourhood

end
