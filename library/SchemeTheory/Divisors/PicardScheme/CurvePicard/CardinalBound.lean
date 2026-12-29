/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/CurvePicard/CardinalBound.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.Divisors.Reflexive.HullExtension
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.LocalProperties.Exactness
public import SchemeTheory.Divisors.AssociatedPointPrime.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.RegularSectionAssociatedPoints
public import SchemeTheory.Divisors.WeilDivisorClass.FirstChernClass
public import SchemeTheory.Divisors.Reflexive.ExtensionChain.StalkCriterion
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.SetTheory.Basic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback

/-!
# A cardinality bound for the Picard group of a normal integral scheme

On a locally Noetherian normal integral scheme `X` the first Chern class `Pic(X) → Cl(X)` is
injective ([Stacks, Tag 0BE8]), and the Weil divisors are integer-valued functions on the prime
divisors, which are determined by their ideal sheaves. This bounds the Picard group by
`2 ^ 2 ^ size X`.

## Main results

* `AlgebraicGeometry.Scheme.mk_idealSheafData_le`: `#X.IdealSheafData ≤ 2 ^ size X`.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Cardinal

universe u

namespace AlgebraicGeometry.Scheme

/-- **There are at most `2 ^ size Y` quasi-coherent ideal sheaves on a scheme `Y`.** -/
theorem mk_idealSheafData_le (Y : Scheme.{u}) : #Y.IdealSheafData ≤ 2 ^ Y.size := by
  let φ : Y.IdealSheafData → Set (Σ U : Y.affineOpens, Γ(Y, U.1)) :=
    fun I => {p | p.2 ∈ I.ideal p.1}
  have hφ : Function.Injective φ := by
    intro I J h
    ext U x
    exact Iff.of_eq (congrArg (fun S => (⟨U, x⟩ : Σ U : Y.affineOpens, Γ(Y, U.1)) ∈ S) h)
  refine (Cardinal.mk_le_of_injective hφ).trans ?_
  rw [Cardinal.mk_set]
  refine Cardinal.power_le_power_left two_ne_zero ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_mk_mul_iSup _).trans ?_
  calc #Y.affineOpens * (⨆ U : Y.affineOpens, #Γ(Y, U.1)) ≤ Y.size * Y.size :=
        mul_le_mul' Y.mk_affineOpens_le_size (ciSup_le' fun U => Y.mk_sections_le_size U)
    _ = Y.size := Cardinal.mul_eq_self Y.aleph0_le_size

end AlgebraicGeometry.Scheme
