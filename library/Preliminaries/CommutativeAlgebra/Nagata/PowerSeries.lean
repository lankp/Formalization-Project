/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/PowerSeries.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.PowerSeries.Ideal

public import Preliminaries.CommutativeAlgebra.PowerSeries.IntegrallyClosed
public import Preliminaries.CommutativeAlgebra.Nagata.Basic
public import Preliminaries.CommutativeAlgebra.Nagata.Tate
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The condition N-2 for power series rings

## Main results

* `DCAG.Nagata.PowerSeriesAscent.module_finite_powerSeries`: `B⟦X⟧` is finite over `A⟦X⟧` if `B` is
  finite over `A`.
* `PowerSeries.isJapaneseRing`: `R⟦X⟧` is N-2 for a Noetherian N-2 domain `R`.

## References

* [Stacks Project, Tag 032Q](https://stacks.math.columbia.edu/tag/032Q)
-/

@[expose] public section

universe u

@[expose] public section

namespace DCAG.Nagata.PowerSeriesAscent

open PowerSeries

section Coefficients

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Scaling a constant power series `C b` by `g : A⟦X⟧` scales `b` by each coefficient of `g`. -/
private theorem coeff_smul_C (g : A⟦X⟧) (b : B) (k : ℕ) :
    coeff k (g • (C b : B⟦X⟧)) = coeff k g • b := by
  rw [Algebra.smul_def, algebraMap_apply'' (A := B) g, coeff_mul_C, coeff_map, Algebra.smul_def]

/-- If `B` is a finite `A`-module, then `B⟦X⟧` is a finite `A⟦X⟧`-module: generators of `B`
over `A` are again generators of `B⟦X⟧` over `A⟦X⟧`, the coefficients of a power series being
free to be chosen one at a time. -/
theorem module_finite_powerSeries [Module.Finite A B] : Module.Finite A⟦X⟧ B⟦X⟧ := by
  classical
  obtain ⟨n, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := B)
  refine Module.finite_def.mpr (Submodule.fg_def.mpr ⟨Set.range fun i => (C (s i) : B⟦X⟧),
    Set.finite_range _, eq_top_iff.mpr fun f _ => ?_⟩)
  have hcoeff : ∀ k : ℕ, ∃ c : Fin n → A, ∑ i, c i • s i = coeff k f := fun k =>
    (Submodule.mem_span_range_iff_exists_fun A).mp (by rw [hs]; trivial)
  choose c hc using hcoeff
  have hf : f = ∑ i, (mk fun k => c k i) • (C (s i) : B⟦X⟧) := by
    ext k
    rw [map_sum, ← hc k]
    simp only [coeff_smul_C, coeff_mk]
  rw [hf]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end Coefficients

/-- In a tower `R → S → L` with `S` integral over `R`, the integral closures of `R` and of `S`
in `L` have the same elements; so if the first is a finite `R`-module, the second is a finite
`S`-module. -/
private theorem module_finite_integralClosure_of_isIntegral {R S L : Type*} [CommRing R]
    [CommRing S] [CommRing L] [Algebra R S] [Algebra R L] [Algebra S L] [IsScalarTower R S L]
    [Algebra.IsIntegral R S] (h : Module.Finite R (integralClosure R L)) :
    Module.Finite S (integralClosure S L) := by
  have : Module.Finite R ↥(integralClosure S L) :=
    Module.Finite.of_surjective
      ({ toFun := fun z : ↥(integralClosure R L) => (⟨z, z.2.tower_top⟩ : ↥(integralClosure S L))
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } : ↥(integralClosure R L) →ₗ[R] ↥(integralClosure S L))
      fun z => ⟨⟨z, isIntegral_trans (z : L) z.2⟩, rfl⟩
  exact Module.Finite.of_restrictScalars_finite R S _

/-- N-2 passes from a domain `R` to a domain `S` that is integral over `R` and has the same
field of fractions `K`. -/
private theorem isJapaneseRing_of_isIntegral {R S : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Algebra.IsIntegral R S] (K : Type u) [Field K]
    [Algebra R K] [Algebra S K] [IsScalarTower R S K] [IsFractionRing R K] [IsFractionRing S K]
    (hR : IsJapaneseRing R) : IsJapaneseRing S := by
  have : IsFractionRing R (FractionRing S) :=
    IsLocalization.isLocalization_of_algEquiv (nonZeroDivisors R)
      ((FractionRing.algEquiv S K).restrictScalars R).symm
  refine { finite := fun L _ _ _ _ _ => ?_ }
  let : Algebra R L := ((algebraMap S L).comp (algebraMap R S)).toAlgebra
  have : IsScalarTower R S L := .of_algebraMap_eq fun _ => rfl
  have : IsScalarTower R (FractionRing S) L := .of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R S (FractionRing S) r,
      ← IsScalarTower.algebraMap_apply S (FractionRing S) L,
      IsScalarTower.algebraMap_apply R S L]
  exact module_finite_integralClosure_of_isIntegral
    (isN2_apply_of_isFractionRing R (fun L _ _ _ _ _ => hR.finite L) (FractionRing S) L)

/-- The ideal `(X)` of `R⟦X⟧` is the kernel of `constantCoeff`. Mathlib proves this inside
`PowerSeries.span_X_isPrime` without naming it. -/
private theorem span_X_eq_ker_constantCoeff {R : Type*} [CommRing R] :
    Ideal.span {(X : R⟦X⟧)} = RingHom.ker (constantCoeff (R := R)) := by
  ext f
  simp [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]

/-- **Tate's theorem at the variable of a power series ring.** If `R` is a Noetherian normal
N-2 domain, then `R⟦X⟧` is N-2: it is a Noetherian normal domain, `X` generates a prime ideal
with quotient `R`, and `R⟦X⟧` is `X`-adically complete. -/
@[ega "0 23.1.3" "A = R[[T]], x = T"]
private theorem isJapaneseRing_powerSeries {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (hR : IsJapaneseRing R) : IsJapaneseRing R⟦X⟧ :=
  have : (Ideal.span {(X : R⟦X⟧)}).IsPrime := span_X_isPrime
  IsJapaneseRing.of_quotient_span_singleton X (IsJapaneseRing.of_ringEquiv
    ((Ideal.quotEquivOfEq span_X_eq_ker_constantCoeff).trans
      (RingHom.quotientKerEquivOfSurjective constantCoeff_surj)).symm hR)

/-- **Tag 032Q.** If `R` is a Noetherian N-2 (Japanese) domain, then so is the formal power
series ring `R⟦X⟧`: the integral closure of `R⟦X⟧` in every finite extension of `Frac R⟦X⟧` is
a finite `R⟦X⟧`-module.

Together with `PowerSeries.instIsNoetherianRing` and `PowerSeries.instIsDomain` this says that
`R⟦X⟧` is a Noetherian N-2 domain. -/
@[stacks 032Q, ega "0 23.1.4" "case r = 1"]
public theorem _root_.PowerSeries.isJapaneseRing {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R]
    (hR : IsJapaneseRing R) : IsJapaneseRing R⟦X⟧ := by
  -- `R'`, the integral closure of `R` in `K = Frac R`, is a Noetherian normal domain, finite
  -- over `R` and with the same fraction field, hence N-2.
  have hfin : Module.Finite R ↥(integralClosure R (FractionRing R)) :=
    hR.finite (FractionRing R)
  have : IsNoetherianRing ↥(integralClosure R (FractionRing R)) := IsNoetherianRing.of_finite R _
  have : IsIntegrallyClosed ↥(integralClosure R (FractionRing R)) :=
    integralClosure.isIntegrallyClosedOfFiniteExtension (K := FractionRing R) (L := FractionRing R)
  have : IsFractionRing ↥(integralClosure R (FractionRing R)) (FractionRing R) :=
    isFractionRing_integralClosure R (FractionRing R) (FractionRing R)
  -- Tate's theorem makes `R'⟦X⟧` N-2, and `R'⟦X⟧` is a finite extension of `R⟦X⟧`.
  refine { finite := fun L _ _ _ _ _ => ?_ }
  exact isN2_of_finite_of_isN2 R⟦X⟧ (↥(integralClosure R (FractionRing R)))⟦X⟧
    (PowerSeries.map_injective _ (FaithfulSMul.algebraMap_injective R _))
    module_finite_powerSeries
    (fun L _ _ _ _ _ =>
      (isJapaneseRing_powerSeries
        (isJapaneseRing_of_isIntegral (FractionRing R) hR)).finite L) L

end DCAG.Nagata.PowerSeriesAscent

end

@[expose] public section

namespace PowerSeries

end PowerSeries

end
