/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegrallyClosed/Polynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs

/-!
# Polynomial rings over normal rings

## Main results

* `isNormalRing_polynomial`: the polynomial ring over a normal ring is normal.

## References

* [Stacks Project, Tag 00H1](https://stacks.math.columbia.edu/tag/00H1)
-/

@[expose] public section

open Polynomial

/-- The polynomial ring over a normal ring is normal. -/
@[stacks 00H1]
theorem isNormalRing_polynomial (R : Type*) [CommRing R] (hR : IsNormalRing R) :
    IsNormalRing (Polynomial R) := by
  intro q hq
  set p : Ideal R := q.comap (Polynomial.C : R →+* Polynomial R)
  have : p.IsPrime := Ideal.IsPrime.comap _
  obtain ⟨_, _⟩ := hR p
  let : Algebra (Polynomial R) (Polynomial (Localization.AtPrime p)) :=
    Polynomial.algebra R (Localization.AtPrime p)
  set M : Submonoid (Polynomial R) := (p.primeCompl).map (Polynomial.C : R →+* Polynomial R)
  have : IsLocalization M (Polynomial (Localization.AtPrime p)) :=
    Polynomial.isLocalization p.primeCompl (Localization.AtPrime p)
  have hMN : M ≤ q.primeCompl := fun x ⟨r, hr, hx⟩ ↦ hx ▸ hr
  let : Algebra (Polynomial (Localization.AtPrime p)) (Localization.AtPrime q) :=
    IsLocalization.localizationAlgebraOfSubmonoidLe _ _ M q.primeCompl hMN
  have : IsScalarTower (Polynomial R) (Polynomial (Localization.AtPrime p))
      (Localization.AtPrime q) :=
    IsLocalization.localization_isScalarTower_of_submonoid_le _ _ M q.primeCompl hMN
  have : IsLocalization
      (q.primeCompl.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime p))))
      (Localization.AtPrime q) :=
    IsLocalization.isLocalization_of_submonoid_le _ _ M q.primeCompl hMN
  have hle : q.primeCompl.map (algebraMap (Polynomial R) (Polynomial (Localization.AtPrime p)))
      ≤ nonZeroDivisors (Polynomial (Localization.AtPrime p)) := by
    rintro y ⟨x, hxN, rfl⟩
    refine mem_nonZeroDivisors_of_ne_zero fun h ↦
      not_isUnit_zero (M₀ := Localization.AtPrime q) ?_
    rw [← map_zero (algebraMap (Polynomial (Localization.AtPrime p)) (Localization.AtPrime q)),
      ← h, ← IsScalarTower.algebraMap_apply]
    exact IsLocalization.map_units _ (⟨x, hxN⟩ : q.primeCompl)
  exact ⟨IsLocalization.isDomain_of_le_nonZeroDivisors (Localization.AtPrime q) hle,
    isIntegrallyClosed_of_isLocalization (Localization.AtPrime q) _ hle⟩
