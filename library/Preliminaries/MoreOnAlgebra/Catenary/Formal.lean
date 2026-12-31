/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Catenary/Formal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Catenary
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Localization
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.DimensionFormula.Basic
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FibrewiseCriterionEssFPBase
public import Preliminaries.CommutativeAlgebra.Ideal.Over.HeightOne
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.KrullAkizuki.DominatingDimOne
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.MoreOnAlgebra.Ideal.RelationsOfSequence
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
import Mathlib.RingTheory.AdicCompletion.Noetherian
import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
import Preliminaries.Topology.Dimension.DimensionFunction
import Preliminaries.Topology.Noetherian.Defs

/-!
# Complete local rings are universally catenary

A complete Noetherian local ring is a quotient of a regular local ring, and regular local rings are
universally catenary.

## Main results

* `isUniversallyCatenary_of_isRegularLocalRing`: a regular local ring is universally catenary.
* `isUniversallyCatenary_of_isPrecomplete_maximalIdeal`: a complete Noetherian local ring is
  universally catenary.

## References

* [Stacks Project, Tag 00NM](https://stacks.math.columbia.edu/tag/00NM)
* [Stacks Project, Tag 032C](https://stacks.math.columbia.edu/tag/032C)
* [Ratliff]
-/

@[expose] public section

universe u

/-- A Noetherian ring whose local rings are Cohen-Macaulay is universally catenary. -/
theorem isUniversallyCatenary_of_forall_isMaximalCohenMacaulay
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (hR : ∀ (p : Ideal R) [p.IsPrime],
      Module.IsMaximalCohenMacaulay (Localization.AtPrime p) (Localization.AtPrime p)) :
    Ring.IsUniversallyCatenary R := by
  apply Ring.IsUniversallyCatenary.of_isCohenMacaulay_of_support_eq_univ (M := R)
  · intro p _
    let e : LocalizedModule p.asIdeal.primeCompl R ≃ₗ[Localization.AtPrime p.asIdeal]
        Localization.AtPrime p.asIdeal :=
      (IsLocalizedModule.linearEquiv p.asIdeal.primeCompl
        (LocalizedModule.mkLinearMap p.asIdeal.primeCompl R)
        (Algebra.linearMap R (Localization.AtPrime p.asIdeal))).extendScalarsOfIsLocalization
          p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
    rw [Module.depth_eq_depth_of_linearEquiv _ e, Module.supportDim_eq_of_equiv e,
      Module.supportDim_self_eq_ringKrullDim]
    exact hR p.asIdeal
  · rw [Module.support_eq_zeroLocus,
      Module.annihilator_eq_bot.2 (inferInstance : FaithfulSMul R R),
      PrimeSpectrum.zeroLocus_bot]

/-- A regular local ring is universally catenary. -/
@[ega "IV 5.6.4" "special case", ega "IV 7.1.11" "clause (i), special case"]
theorem isUniversallyCatenary_of_isRegularLocalRing
    (R : Type u) [CommRing R] [IsRegularLocalRing R] : Ring.IsUniversallyCatenary R :=
  isUniversallyCatenary_of_forall_isMaximalCohenMacaulay R fun p _ ↦
    ((IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
      R).2).of_isLocalization_atPrime p (Localization.AtPrime p)

/-- A complete Noetherian local ring is universally catenary. -/
theorem isUniversallyCatenary_of_isPrecomplete_maximalIdeal
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsPrecomplete (IsLocalRing.maximalIdeal R) R] : Ring.IsUniversallyCatenary R := by
  have : IsAdicComplete (IsLocalRing.maximalIdeal R) R := IsAdicComplete.mk
  obtain ⟨n, Λ, _, _, hΛ, f, hf⟩ :=
    (IsLocalRing.exists_isCoefficientRing_and_exists_surjective_mvPowerSeries R).2
      (Ideal.fg_of_isNoetherianRing _)
  have : IsRegularLocalRing Λ := by
    rcases hΛ with hΛ | hΛ
    · let : Field Λ := hΛ.toField
      infer_instance
    · have : IsCohenRing Λ := hΛ
      infer_instance
  have : IsRegularLocalRing (MvPowerSeries (Fin n) Λ) := MvPowerSeries.isRegularLocalRing Λ n
  exact Ring.IsUniversallyCatenary.of_surjective hf
    (isUniversallyCatenary_of_isRegularLocalRing (MvPowerSeries (Fin n) Λ))
