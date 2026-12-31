/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/RegularLocalRing/MvPolynomialFiber.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Preliminaries.Tags.StacksAttribute
import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Topology.Sheaves.Presheaf

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.Topology.Dimension.Equidimensional
import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The fibres of a polynomial ring

Let `F` be the fibre of `R → R[x_i, i ∈ ι]` over a prime `𝔭` of `R`, that is, `κ(𝔭)[x_i, i ∈ ι]`.

## Main results

* `Ideal.isRegularRing_fiber_mvPolynomial`: `F` is a regular ring for finite `ι`.
* `Ideal.isDomain_fiber_mvPolynomial`: `F` is a domain.
* `Ideal.ringKrullDim_fiber_mvPolynomial`: `F` has dimension `#ι`.
* `Ideal.isMaximalCohenMacaulay_and_equidimensional_and_ringKrullDim_fiber_mvPolynomial`: `F` is
  Cohen–Macaulay and equidimensional of dimension `n` for `ι = Fin n`.
-/

@[expose] public section

namespace Ideal

variable {R : Type*} [CommRing R] (p : Ideal R) [p.IsPrime]

/-- The fibres of a polynomial ring are regular. -/
@[ega "0 17.3.7" "coefficient ring a field"]
theorem isRegularRing_fiber_mvPolynomial (ι : Type*) [Finite ι] :
    IsRegularRing (p.Fiber (MvPolynomial ι R)) :=
  IsRegularRing.of_ringEquiv
    (MvPolynomial.algebraTensorAlgEquiv R p.ResidueField (σ := ι)).symm.toRingEquiv

/-- The fibres of a polynomial ring are domains. -/
theorem isDomain_fiber_mvPolynomial (ι : Type*) : IsDomain (p.Fiber (MvPolynomial ι R)) :=
  let e := (MvPolynomial.algebraTensorAlgEquiv R p.ResidueField (σ := ι)).toRingEquiv
  e.injective.isDomain e

/-- The spectrum of a fibre of a polynomial ring is equidimensional. -/
theorem equidimensional_primeSpectrum_fiber_mvPolynomial (ι : Type*) :
    TopologicalSpace.Equidimensional (PrimeSpectrum (p.Fiber (MvPolynomial ι R))) :=
  have := p.isDomain_fiber_mvPolynomial ι
  .of_preirreducibleSpace _

/-- The fibres of a polynomial ring in `#ι` variables have dimension `#ι`. -/
theorem ringKrullDim_fiber_mvPolynomial (ι : Type*) [Finite ι] :
    ringKrullDim (p.Fiber (MvPolynomial ι R)) = (Nat.card ι : WithBot ℕ∞) := by
  rw [ringKrullDim_eq_of_ringEquiv
      (MvPolynomial.algebraTensorAlgEquiv R p.ResidueField (σ := ι)).toRingEquiv,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite]
  simp

/-- The local rings of the fibres of a polynomial ring are regular. -/
theorem isRegularLocalRing_localization_fiber_mvPolynomial (ι : Type*) [Finite ι]
    (Q : Ideal (p.Fiber (MvPolynomial ι R))) [Q.IsPrime] :
    IsRegularLocalRing (Localization.AtPrime Q) :=
  have := p.isRegularRing_fiber_mvPolynomial ι
  IsRegularRing.isRegularLocalRing_localization Q

/-- The local rings of the fibres of a polynomial ring are Cohen-Macaulay. -/
theorem isMaximalCohenMacaulay_localization_fiber_mvPolynomial (ι : Type*) [Finite ι]
    (Q : Ideal (p.Fiber (MvPolynomial ι R))) [Q.IsPrime] :
    Module.IsMaximalCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q) :=
  have := p.isRegularLocalRing_localization_fiber_mvPolynomial ι Q
  (IsRegularLocalRing.isRegular_and_isRegularLocalRing_quotient_and_isMaximalCohenMacaulay
    (Localization.AtPrime Q)).2

/-- The local rings of a fibre of `R → R[x_1, …, x_n]` have dimension at most `n`. -/
theorem ringKrullDim_localization_fiber_mvPolynomial_le {n : ℕ}
    (Q : Ideal (p.Fiber (MvPolynomial (Fin n) R))) [Q.IsPrime] :
    ringKrullDim (Localization.AtPrime Q) ≤ (n : WithBot ℕ∞) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height Q (Localization.AtPrime Q)]
  refine le_trans Ideal.height_le_ringKrullDim_of_isPrime ?_
  simpa using (p.ringKrullDim_fiber_mvPolynomial (Fin n)).le

/-- Every fibre of `R → R[x_1, …, x_n]` is Cohen–Macaulay and equidimensional of dimension `n`. -/
theorem isMaximalCohenMacaulay_and_equidimensional_and_ringKrullDim_fiber_mvPolynomial (n : ℕ) :
    (∀ (Q : Ideal (p.Fiber (MvPolynomial (Fin n) R))) [Q.IsPrime],
        Module.IsMaximalCohenMacaulay (Localization.AtPrime Q) (Localization.AtPrime Q)) ∧
      TopologicalSpace.Equidimensional (PrimeSpectrum (p.Fiber (MvPolynomial (Fin n) R))) ∧
      ringKrullDim (p.Fiber (MvPolynomial (Fin n) R)) = (n : WithBot ℕ∞) :=
  ⟨fun Q _ ↦ p.isMaximalCohenMacaulay_localization_fiber_mvPolynomial (Fin n) Q,
    p.equidimensional_primeSpectrum_fiber_mvPolynomial (Fin n), by
      simpa using p.ringKrullDim_fiber_mvPolynomial (Fin n)⟩

end Ideal
