/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/UnitsNormalProper/Hartogs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import SchemeTheory.PropertiesOfSchemes.Normal

/-!
# Algebraic Hartogs for a normal scheme

Let `X` be a normal integral locally Noetherian scheme.  This file proves that an element of
`X.functionField` whose order of vanishing `AlgebraicGeometry.Scheme.ord` is zero at every point
of codimension one is the image of a global section of the structure sheaf: the scheme-level form
of algebraic Hartogs.

## Main results

* `DCAG.AlgebraicGeometry.UnitsNormalProper.exists_algebraMap_eq_of_forall_height_eq_one`:
  the ring form.  An element of the fraction field of a Noetherian normal domain whose
  denominator can be chosen outside every height-one prime lies in the ring.
* `DCAG.AlgebraicGeometry.UnitsNormalProper.isDiscreteValuationRing_stalk`:  the local ring at
  a codimension-one point of a normal integral locally Noetherian scheme is a discrete
  valuation ring.

## References

* [Stacks Project, Tag 031T](https://stacks.math.columbia.edu/tag/031T)
* [Stacks Project, Tag 00PD](https://stacks.math.columbia.edu/tag/00PD)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Order

universe u

namespace DCAG.AlgebraicGeometry.UnitsNormalProper

/-- **Algebraic Hartogs, ring form.** An element of the fraction field of a Noetherian normal
domain whose denominator can be chosen outside every height-one prime lies in the ring. -/
theorem exists_algebraMap_eq_of_forall_height_eq_one {R : Type u} [CommRing R] [IsDomain R]
    [IsNoetherianRing R] [IsIntegrallyClosed R] (K : Type u) [Field K] [Algebra R K]
    [IsFractionRing R K] {z : K}
    (hz : ∀ q : PrimeSpectrum R, q.asIdeal.height = 1 →
      ∃ a s : R, s ∉ q.asIdeal ∧ z * algebraMap R K s = algebraMap R K a) :
    ∃ r : R, algebraMap R K r = z := by
  have hbot := (associatedPrimes_minimal_and_height_eq_one_and_iInf_localization_eq_bot
    (R := R) K).2.1
  have hmem : z ∈ (⊥ : Subalgebra R K) := by
    rw [← hbot]
    refine Algebra.mem_iInf.mpr fun q => Algebra.mem_iInf.mpr fun hq => ?_
    obtain ⟨a, s, hs, hzas⟩ := hz q hq
    have hs0 : algebraMap R K s ≠ 0 := by
      simpa using fun h : s = 0 => hs (h ▸ q.asIdeal.zero_mem)
    exact ⟨a, s, hs, by rw [← hzas, mul_assoc, mul_inv_cancel₀ hs0, mul_one]⟩
  exact Algebra.mem_bot.mp hmem

/-- The local ring of a normal integral locally Noetherian scheme at a point of codimension one
is a discrete valuation ring. -/
theorem isDiscreteValuationRing_stalk {X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [AlgebraicGeometry.IsNormal X] {x : X} (hx : coheight x = 1) :
    IsDiscreteValuationRing (X.presheaf.stalk x) := by
  have hdim : ringKrullDim (X.presheaf.stalk x) = 1 := by
    rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, hx]; rfl
  have h5 : IsNoetherianRing (X.presheaf.stalk x) ∧ IsLocalRing (X.presheaf.stalk x) ∧
      IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x) ∧
      ringKrullDim (X.presheaf.stalk x) = 1 :=
    ⟨inferInstance, inferInstance, inferInstance,
      AlgebraicGeometry.IsNormal.stalk_normal x, hdim⟩
  have h1 : ∃ _ : IsDomain (X.presheaf.stalk x), IsDiscreteValuationRing (X.presheaf.stalk x) :=
    ((isDiscreteValuationRing_tfae (X.presheaf.stalk x)).out 5 1).mp h5
  exact h1.choose_spec

end DCAG.AlgebraicGeometry.UnitsNormalProper
