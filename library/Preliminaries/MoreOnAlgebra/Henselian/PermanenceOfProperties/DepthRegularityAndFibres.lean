/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Henselian/PermanenceOfProperties/DepthRegularityAndFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
import Preliminaries.MoreOnAlgebra.Properties.PrincipalOpens.GeometricBranches
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Preliminaries.CommutativeAlgebra.Depth.Nakayama

/-!
# Permanence under henselization: depth, Cohen–Macaulayness, regularity, and fibres

Stacks Project, Chapter 15 "More on Algebra". The tags treated here are

06LL, 06LM, 06LN, 0AP3, 07QQ.

## Tag 06LL — Depth of henselizations

The depth of a Noetherian local ring agrees with the depths of its henselization and its strict
henselization.

### Main definitions

There are no new definitions.

### Implementation notes

Henselizations are represented by `IsLocalRing.IsHenselization`. A strict henselization is a
henselization whose residue field is a separable closure of the residue field of the original
ring. The chain of equalities in the source is represented by a conjunction of two equalities.

### References

* [Stacks Project, Tag 06LL](https://stacks.math.columbia.edu/tag/06LL)

## Tag 06LM — Cohen–Macaulay henselizations

A Noetherian local ring is Cohen–Macaulay if and only if its henselization is
Cohen–Macaulay, and if and only if its strict henselization is Cohen–Macaulay.

### Main definitions

There are no new definitions.

### Implementation notes

Henselizations are represented by `IsLocalRing.IsHenselization`. A strict henselization is a
henselization whose residue field is a separable closure of the residue field of the original
ring. Cohen–Macaulayness of a local ring `A` is expressed as
`Module.IsMaximalCohenMacaulay A A`. The three equivalent conditions in the source are
represented by two equivalences having the condition on the original ring as their common side.

### References

* [The Stacks Project, Tag 06LM](https://stacks.math.columbia.edu/tag/06LM)

## Tag 06LN — Regularity of henselizations

A Noetherian local ring is regular if and only if its henselization is regular, and if and only
if its strict henselization is regular.

### Main definitions

There are no new definitions.

### Implementation notes

Henselizations are represented by `IsLocalRing.IsHenselization`. A strict henselization is a
henselization whose residue field is a separable closure of the residue field of the original
ring. The equivalence of the three conditions in the source is represented by the conjunction
of the two equivalences with the original ring.

### References

* [Stacks Project, Tag 06LN](https://stacks.math.columbia.edu/tag/06LN)

## Tag 0AP3 — Discrete valuation rings and henselizations

A Noetherian local ring is a discrete valuation ring if and only if its henselization is a
discrete valuation ring, and if and only if its strict henselization is a discrete valuation ring.

### Main definitions

There are no new definitions.

### Implementation notes

Henselizations are represented by `IsLocalRing.IsHenselization`. A strict henselization is a
henselization whose residue field is a separable closure of the residue field of the original
ring. Since Mathlib's `IsDiscreteValuationRing` takes an `IsDomain` instance as input, each
discrete valuation ring condition existentially packages that instance. The equivalence of the
three conditions in the source is represented by the conjunction of the two equivalences with
the original ring.

### References

* [Stacks Project, Tag 0AP3](https://stacks.math.columbia.edu/tag/0AP3)

## Tag 07QQ — Fibres of henselizations

The fibre of a henselization or strict henselization of a Noetherian local ring over a prime is
the finite product of the residue fields at the primes lying over it. Each of the resulting
residue-field extensions is separable algebraic.

### Main definitions

There are no new definitions.

### Main results

* `henselization_fibres_equiv_pi_residueFields` gives the product decompositions for
  both henselization and strict henselization, including the separable algebraicity of every
  residue-field extension.

### Implementation notes

Henselizations are represented abstractly by `IsLocalRing.IsHenselization`. The fibre is written
as `κ(p) ⊗[R] Rh`, canonically isomorphic by symmetry to the source's `Rh ⊗[R] κ(p)`.
The finite families are required to enumerate exactly the primes lying over the given prime.

### References

* [Stacks Project, Tag 07QQ](https://stacks.math.columbia.edu/tag/07QQ)
-/

@[expose] public section

/-! ### Stacks Tag 06LL -/

section

section

@[expose] public section

end

end

end

/-! ### Stacks Tag 06LM -/

section

section

@[expose] public section

end

end

end

/-! ### Stacks Tag 06LN -/

section

section

@[expose] public section

end

end

end

/-! ### Stacks Tag 0AP3 -/

section

section

@[expose] public section

end

end

end

/-! ### Stacks Tag 07QQ -/

section

section

open IsLocalRing

universe u v

open CategoryTheory CategoryTheory.Limits

/-- Let `Rh` and `Rsh` be respectively a henselization and a strict henselization of a
Noetherian local ring `R`. Over every prime `p` of `R`, their fibres are finite products of the
residue fields at exactly the primes lying over `p`, and all the corresponding residue-field
extensions are separable algebraic. -/
@[stacks 07QQ, ega "IV 18.8.12" "(ii), special case"]
public theorem henselization_fibres_equiv_pi_residueFields
    (R Rh Rsh : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    [CommRing Rh] [IsLocalRing Rh] [Algebra R Rh]
    [CommRing Rsh] [IsLocalRing Rsh] [Algebra R Rsh]
    [IsHenselization R (ResidueField R) Rh]
    (κsep : Type v) [Field κsep] [Algebra (ResidueField R) κsep]
    [IsSepClosure (ResidueField R) κsep]
    [IsHenselization R κsep Rsh]
    (p : Ideal R) [p.IsPrime] :
    (∃ (t : ℕ) (q : Fin t → Ideal Rh) (hq : ∀ i, (q i).IsPrime)
        (hlo : ∀ i, (q i).LiesOver p),
      (letI : ∀ i, (q i).IsPrime := hq
       letI : ∀ i, Algebra p.ResidueField (q i).ResidueField := fun i ↦
         (Ideal.ResidueField.map p (q i) (algebraMap R Rh) (hlo i).over).toAlgebra
       Nonempty
         (TensorProduct R p.ResidueField Rh ≃ₐ[p.ResidueField]
           (∀ i, (q i).ResidueField)) ∧
       (∀ i, Algebra.IsSeparable p.ResidueField (q i).ResidueField) ∧
       (∀ i, Algebra.IsAlgebraic p.ResidueField (q i).ResidueField)) ∧
      Function.Injective q ∧
      (∀ q' : Ideal Rh, ∀ _ : q'.IsPrime, q'.LiesOver p ↔ ∃ i, q i = q')) ∧
    (∃ (s : ℕ) (r : Fin s → Ideal Rsh) (hr : ∀ i, (r i).IsPrime)
        (hlo : ∀ i, (r i).LiesOver p),
      (letI : ∀ i, (r i).IsPrime := hr
       letI : ∀ i, Algebra p.ResidueField (r i).ResidueField := fun i ↦
         (Ideal.ResidueField.map p (r i) (algebraMap R Rsh) (hlo i).over).toAlgebra
       Nonempty
         (TensorProduct R p.ResidueField Rsh ≃ₐ[p.ResidueField]
           (∀ i, (r i).ResidueField)) ∧
       (∀ i, Algebra.IsSeparable p.ResidueField (r i).ResidueField) ∧
       (∀ i, Algebra.IsAlgebraic p.ResidueField (r i).ResidueField)) ∧
      Function.Injective r ∧
      (∀ r' : Ideal Rsh, ∀ _ : r'.IsPrime, r'.LiesOver p ↔ ∃ i, r i = r')) := by
  have hnoeth := isNoetherianRing_iff_henselizations R Rh Rsh κsep
  have : IsNoetherianRing Rh := hnoeth.1.mp inferInstance
  have : IsNoetherianRing Rsh := hnoeth.2.mp inferInstance
  constructor
  · exact IsFilteredColimitEtale.exists_fiber_algEquiv_pi_residueField
      (DCAG.Henselization.Shared.isFilteredColimitEtale_of_ind R Rh
        (IsHenselization.ind_etale_of_universe_le (R := R) (ResidueField R) (Rh := Rh))) p
  · exact IsFilteredColimitEtale.exists_fiber_algEquiv_pi_residueField
      (DCAG.Henselization.Shared.isFilteredColimitEtale_of_ind R Rsh
        (IsHenselization.ind_etale_of_universe_le (R := R) κsep (Rh := Rsh))) p

end

end

end
