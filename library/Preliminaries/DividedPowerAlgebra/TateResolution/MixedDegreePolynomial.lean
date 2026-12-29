/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/MixedDegreePolynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomialMap
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.OneVariableLift
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence

/-!
# Graded divided-power polynomial algebras with variables in every degree

Let `A` be a strictly graded-commutative nonnegatively graded algebra over a commutative ring
`R`, with divided powers `γ` on its positive even part, and let `ι : P → A` be a map of its
degree-zero coefficient algebra into it.  `A` is a *graded divided-power polynomial algebra*
over `P` when it is the directed union of the finite-variable stages of a family of homogeneous
variables, one family in each positive degree, each successor stage being the odd exterior or
even divided-power one-variable extension of its predecessor.

This file proves the mapping property of such an algebra: prescribing an algebra map on `P` and
a homogeneous value for each variable determines a unique map of graded algebras with divided
powers out of `A`.  Tag 0F4I gives the corresponding statement for a family of variables of one
fixed degree, for the algebra it constructs; what is proved here is the statement for variables
of all degrees at once, and for an *arbitrary* algebra satisfying the axioms rather than for a
particular construction.

## Main definitions

* `DividedPowers.TateResolution.RestrictedStageGradedDividedPowerPolynomial` — the axioms
  above: homogeneous variables indexed by degree, an injective coefficient map into degree
  zero, covering by finite stages, and the identification of each successor stage with a
  one-variable extension whose `R`-algebra structure is restricted from the ambient algebra.

## Implementation notes

The map is built one stage at a time and then glued.  For each finite set `S` of variables there
is a unique ring homomorphism out of the stage `S` taking the prescribed values, preserving
degrees, and carrying `γ` to the divided powers of the target wherever an element and its
divided power both lie in the stage (`IsStageLift`); uniqueness is proved first, from the fact
that the coefficients, the variables and their divided powers generate the stage, and existence
then follows by induction on `S`, the step being the universal property of the one-variable
extension transported along the successor identification.  Because each stage lift is unique,
the family is automatically compatible, so the glued map comes from
`finiteVariableStages_directedColimit` with no coherence argument.

The divided-power clause of `IsStageLift` is conditional — it relates `φ x` and `φ y` for
elements of the stage with `y = γₙ x` — rather than asserting that a stage is closed under
divided powers.  Closure holds, but the available proof of it
(`finiteVariableStage_dpow_mem`) assumes all variables have one and the same degree, which is
exactly the hypothesis dropped here.  The conditional form needs no closure: at the point of
use one passes to the union of two stages.

Each finite stage carries an `R`-algebra structure, and the successor axiom requires that its
structure map be the one restricted from `A`.  Without that requirement the structure map is
unconstrained — it may be twisted by any ring endomorphism of `R` without affecting any other
clause, since the ring structures involved do not refer to `R` — and no `R`-algebra map out of a
stage can then be produced.  `stageAlgebra` together with `coe_stageAlgebraMap` exhibits the
required structure, and the algebra structure produced by the construction of Tag 0F4I satisfies
the requirement, since its structure map factors through the coefficient algebra.

`RestrictedStageGradedDividedPowerPolynomial` is therefore *not* the same object as
`GradedDividedPowerPolynomial` of
`Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial`, which states the same
axioms without the clause on the stage structure maps and reaches the same mapping property by
running the induction on ring homomorphisms instead of on algebra maps.  The two differ exactly in
that clause: a `RestrictedStageGradedDividedPowerPolynomial` is in particular a
`GradedDividedPowerPolynomial`, so the mapping property proved here is the weaker of the two,
while the existence statement that produces this structure
(`exists_gradedDividedPowerPolynomial`) is the stronger of the two, and that is why the clause is
kept: Tag 0F4I's construction supplies it, and dropping it would weaken what is known about the
algebra it builds.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

/-! ### Graded divided-power polynomial algebras -/

/-- A graded divided-power polynomial algebra over `P`, obtained as the directed union of
finite successive odd exterior and even divided-power variable extensions, with variables in
every positive degree.

Each finite-variable stage carries the `R`-algebra structure restricted from the ambient
algebra, `stageAlgebra`; the successor condition says that adjoining one further variable to
a stage produces precisely the odd or even divided-power one-variable extension of that
stage, with its grading and its divided powers.

This is the form of the axioms in which Tag 0F4I's construction delivers them, and it is
strictly stronger than `GradedDividedPowerPolynomial` of
`Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial`: the successor condition
here also records that each stage's structure map `R → S` is the restriction of `R → A`, which that
version leaves unconstrained. Everything else is the same, up to quantifying over a finite set
`U` characterized by `k ∈ U ↔ k = j ∨ k ∈ S` instead of over `insert j S`, which spares the
index type a `DecidableEq`. -/
public structure RestrictedStageGradedDividedPowerPolynomial
    {R : Type u} {P : Type v} {A : Type w}
    [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A]
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    [IsStrictlyGradedComm Aᵢ] (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) where
  /-- Indices of the new variables in degree `n + 1`. -/
  indices : ℕ → Type w
  /-- The homogeneous new variables, indexed together with their degrees. -/
  generator : (Σ n : ℕ, indices n) → A
  generator_mem : ∀ j, generator j ∈ Aᵢ (j.1 + 1)
  coefficient_mem : ∀ p : P, ι p ∈ Aᵢ 0
  coefficient_injective : Function.Injective ι
  /-- The finite variable stages cover the algebra. -/
  finite_support : ∀ x : A, ∃ S : Finset (Σ n : ℕ, indices n),
    x ∈ finiteVariableStage γ ι generator S
  /-- Adjoining one variable to a finite stage is precisely the relevant odd or even
  divided-power extension, not merely an abstract universal-property algebra. -/
  successor : ∀ (S U : Finset (Σ n : ℕ, indices n)) (j : Σ n : ℕ, indices n), j ∉ S →
      (∀ k : Σ n : ℕ, indices n, k ∈ U ↔ k = j ∨ k ∈ S) →
      ∃ aS : Algebra R (finiteVariableStage γ ι generator S),
      letI : Algebra R (finiteVariableStage γ ι generator S) := aS
      (∀ r : R,
        ((algebraMap R (finiteVariableStage γ ι generator S) r :
          finiteVariableStage γ ι generator S) : A) = algebraMap R A r) ∧
      ∃ (Sᵢ : ℕ → Submodule R (finiteVariableStage γ ι generator S))
        (gS : GradedAlgebra Sᵢ),
        letI : GradedAlgebra Sᵢ := gS
        ∃ cS : IsStrictlyGradedComm Sᵢ,
          letI : IsStrictlyGradedComm Sᵢ := cS
          ∃ δS : DividedPowerStructure Sᵢ,
            (∀ (n : ℕ) (b : finiteVariableStage γ ι generator S),
              b ∈ positiveEvenPart Sᵢ →
                (δS.dpow n b : A) = γ.dpow n (b : A)) ∧
            (∀ hodd : Odd (j.1 + 1),
              ∃ e : OddVariableExtension Sᵢ (j.1 + 1) ≃+*
                  finiteVariableStage γ ι generator U,
                (∀ b : finiteVariableStage γ ι generator S,
                  ((e (OddVariableExtension.inclusion Sᵢ (j.1 + 1) b) :
                    finiteVariableStage γ ι generator U) : A) = b) ∧
                ((e (OddVariableExtension.generator Sᵢ (j.1 + 1)) :
                  finiteVariableStage γ ι generator U) : A) = generator j ∧
                (∀ (m : ℕ) (x : OddVariableExtension Sᵢ (j.1 + 1)),
                  x ∈ OddVariableExtension.grade Sᵢ (j.1 + 1) m ↔ (e x : A) ∈ Aᵢ m) ∧
                (∀ (n : ℕ) (x : OddVariableExtension Sᵢ (j.1 + 1)),
                  x ∈ positiveEvenPart (OddVariableExtension.grade Sᵢ (j.1 + 1)) →
                  γ.dpow n (e x : A) =
                    (e ((oddVariableDividedPowerStructure Sᵢ δS (j.1 + 1)
                      (Nat.zero_lt_succ j.1) hodd).dpow n x) : A))) ∧
            (∀ heven : Even (j.1 + 1),
              letI : Fact (Even (j.1 + 1)) := ⟨heven⟩
              ∃ e : EvenVariableAlgebra (finiteVariableStage γ ι generator S) ≃+*
                  finiteVariableStage γ ι generator U,
                (∀ b : finiteVariableStage γ ι generator S,
                  ((e (EvenVariableAlgebra.coeffEmbedding b) :
                    finiteVariableStage γ ι generator U) : A) = b) ∧
                ((e (EvenVariableAlgebra.monomial 1 1) :
                  finiteVariableStage γ ι generator U) : A) = generator j ∧
                (∀ (m : ℕ) (x : EvenVariableAlgebra (finiteVariableStage γ ι generator S)),
                  x ∈ EvenVariableAlgebra.grade Sᵢ (j.1 + 1) m ↔ (e x : A) ∈ Aᵢ m) ∧
                (∀ (n : ℕ) (x : EvenVariableAlgebra (finiteVariableStage γ ι generator S)),
                  x ∈ positiveEvenPart (EvenVariableAlgebra.grade Sᵢ (j.1 + 1)) →
                  γ.dpow n (e x : A) =
                    (e ((evenVariableDividedPowerStructure (j.1 + 1)
                      (Nat.zero_lt_succ j.1) δS).dpow n x) : A)))

end DividedPowers.TateResolution

end
