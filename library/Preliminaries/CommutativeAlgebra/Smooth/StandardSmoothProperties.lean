/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Smooth/StandardSmoothProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Smooth.StandardSmoothCotangent
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Relative
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs

/-!
# Properties of standard smooth algebras

Let `S = R[x_1, …, x_n]/(f_1, …, f_c)` be a standard smooth algebra, given by a submersive
presentation `P`. Then `R → S` is smooth, `Ω_{S/R}` is free on the `dx_i` for the variables not
paired with a relation, `I/I²` is free on the classes of the `f_j`, standard smoothness is
preserved by principal localization of `S`, by base change and by passing to `R_f → S` when `f`
becomes invertible in `S`, and `S` is a relative global complete intersection over `R`.

## References

* [Stacks Project, Tag 00T7](https://stacks.math.columbia.edu/tag/00T7)
-/

@[expose] public section

open TensorProduct

namespace Algebra.SubmersivePresentation

/-- A nonzero algebra over a field with a submersive presentation by `n` variables and `c`
relations has Krull dimension `n - c`, written additively. -/
theorem ringKrullDim_add_natCard_eq {K T : Type*} [Field K] [CommRing T] [Algebra K T]
    [Nontrivial T] {ι σ : Type*} [Finite ι] [Finite σ] (Q : SubmersivePresentation K T ι σ) :
    ringKrullDim T + ((Nat.card σ : ℕ) : WithBot ℕ∞) = ((Nat.card ι : ℕ) : WithBot ℕ∞) := by
  have : IsStandardSmooth K T := Q.isStandardSmooth
  have hcn : Nat.card σ ≤ Nat.card ι := Nat.card_le_card_of_injective Q.map Q.map_inj
  have hrank : Module.finrank T Ω[T⁄K] = Nat.card ι - Nat.card σ := by
    classical
    rw [Module.finrank_eq_nat_card_basis Q.basisKaehler]
    have h := Nat.card_congr (Equiv.Set.sumCompl (Set.range Q.map))
    rw [Nat.card_sum, Nat.card_range_of_injective Q.map_inj] at h
    omega
  have hloc (x : PrimeSpectrum T) : topologicalKrullDimAt (PrimeSpectrum T) x =
      ((Nat.card ι - Nat.card σ : ℕ) : WithBot ℕ∞) := by
    have hsm : IsSmoothAt K x.asIdeal := inferInstance
    have h3 := (isSmoothAt_tfae_topologicalKrullDimAt_and_isRegularLocalRing (k := K) x
      (Localization.AtPrime x.asIdeal)).1
    have h4 := (h3.out 1 3).mp hsm
    rw [← h4, Module.finrank_baseChange, hrank]
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
    TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt, iSup_congr hloc, iSup_const]
  norm_cast
  omega

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {ι σ : Type*} [Finite ι]
  [Finite σ] (P : SubmersivePresentation R S ι σ)

/-- A submersive presentation is a relative global complete intersection: every nonempty fibre
has dimension `n - c`. -/
theorem isRelativeGlobalCompleteIntersection :
    P.toPresentation.IsRelativeGlobalCompleteIntersection :=
  ⟨fun p _ _ ↦ (P.baseChange p.ResidueField).ringKrullDim_add_natCard_eq⟩

end Algebra.SubmersivePresentation
