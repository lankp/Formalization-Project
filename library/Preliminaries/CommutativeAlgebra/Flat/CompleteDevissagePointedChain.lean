/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/CompleteDevissagePointedChain.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.CompleteDevissageChain

/-!
# Constructing a complete dévissage at a prime stage by stage

## Main definitions

* `Module.PointedCompleteDevissage R S N r q`: a complete dévissage of `N/S/R` over `r` with primes
  of the stages that are compatible with the prime `q` of `S`.
* `Module.PointedCompleteDevissage.ofStage`, `Module.PointedCompleteDevissage.cons`: the dévissage
  with one stage, and a stage followed by a dévissage of its cokernel.
* `Module.PointedCompleteDevissage.toNonemptyCompleteDevissageAt`: for `r = q.under R` the complete
  dévissage at `q`.

## Implementation notes

The prime `r` is a parameter, and not `q.under R`, so that it is the same for all stages.

## References

* [Stacks Project, Tag 05HX](https://stacks.math.columbia.edu/tag/05HX)
* [Stacks Project, Tag 05HZ](https://stacks.math.columbia.edu/tag/05HZ)
-/

@[expose] public noncomputable section

universe u v w

namespace Module

/-- A complete dévissage of `N/S/R` over a prime `r` of `R` with primes of its stages as in Stacks
05HZ that are compatible with a prime `q` of `S`. -/
structure PointedCompleteDevissage (R : Type u) (S : Type v) (N : Type w) [CommRing R]
    [CommRing S] [Algebra R S] [Algebra.FiniteType R S] [AddCommGroup N] [Module S N]
    [Module.Finite S N] (r : Ideal R) [r.IsPrime] (q : Ideal S) [q.IsPrime] where
  /-- The underlying complete dévissage over `r`. -/
  toCompleteDevissage : CompleteDevissage R S N r
  /-- The pointed datum of each stage. -/
  pointed : ∀ i, (toCompleteDevissage.stages i).Pointed
  /-- The prime `q` is the contraction of the first upper prime. -/
  initial_under : (pointed 0).upperPrime.comap toCompleteDevissage.toA₀.toRingHom = q
  /-- Consecutive stages carry compatible primes. -/
  transition_under : ∀ i : Fin toCompleteDevissage.stepCount,
    (pointed i.succ).upperPrime.comap (toCompleteDevissage.toRight i).toRingHom =
      (pointed i.castSucc).lowerPrime

namespace PointedCompleteDevissage

variable {R : Type u} {S : Type v} {N : Type w} [CommRing R] [CommRing S] [Algebra R S]
  [Algebra.FiniteType R S] [AddCommGroup N] [Module S N] [Module.Finite S N] {r : Ideal R}
  [r.IsPrime] {q : Ideal S} [q.IsPrime]

/-- A stage with primes, with `α` surjective, a surjection `S → A` of finite presentation that pulls
the prime of `A` back to `q` and an isomorphism `N ≅ M` give a pointed complete dévissage of `N`. -/
def ofStage (st : DevissageStageData.{u, w} R r) (P : st.Pointed) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    (hfinal : Function.Surjective st.alpha)
    (hinit : P.upperPrime.comap toA.toRingHom = q) :
    PointedCompleteDevissage R S N r q where
  toCompleteDevissage := CompleteDevissage.ofStage st toA hsurj hfp equiv hfinal
  pointed := fun _ ↦ P
  initial_under := hinit
  transition_under := fun i ↦ i.elim0

/-- A stage with primes, a surjection `S → A` of finite presentation, an isomorphism `N ≅ M` and a
pointed complete dévissage, at the prime of `B`, of a module `N'` isomorphic to the cokernel of `α`
give a pointed complete dévissage of `N`. -/
def cons (st : DevissageStageData.{u, w} R r) (P : st.Pointed) (toA : S →ₐ[R] st.A)
    (hsurj : Function.Surjective toA) (hfp : toA.toRingHom.FinitePresentation)
    (equiv : letI : Module S st.M := Module.compHom st.M toA.toRingHom
      N ≃ₗ[S] st.M)
    {N' : Type w} [AddCommGroup N'] [Module st.B N'] [Module.Finite st.B N']
    (e : st.coker ≃ₗ[st.B] N')
    (E : letI := P.lowerPrime_isPrime
      PointedCompleteDevissage R st.B N' r P.lowerPrime)
    (hinit : P.upperPrime.comap toA.toRingHom = q) :
    PointedCompleteDevissage R S N r q :=
  letI := P.lowerPrime_isPrime
  { toCompleteDevissage :=
      CompleteDevissage.consStageData st toA hsurj hfp equiv e E.toCompleteDevissage
    pointed := st.consPointed E.toCompleteDevissage.stages P E.pointed
    initial_under := hinit
    transition_under := Fin.cons E.initial_under E.transition_under }

/-- This is where the base prime recorded independently is identified with the one
`Module.NonemptyCompleteDevissageAt` computes, and it is the only point of the construction at which
that identification is used. -/
def toNonemptyCompleteDevissageAt (hrq : q.under R = r)
    (E : PointedCompleteDevissage R S N r q) : NonemptyCompleteDevissageAt R S N q := by
  subst hrq
  exact
    { toCompleteDevissage := E.toCompleteDevissage
      lowerPrime := fun i ↦ (E.pointed i).lowerPrime
      lowerPrime_isPrime := fun i ↦ (E.pointed i).lowerPrime_isPrime
      lowerPrime_liesOver := fun i ↦ (E.pointed i).lowerPrime_liesOver
      residueField_purelyTranscendental := fun i ↦
        (E.pointed i).residueField_purelyTranscendental
      upperPrime := fun i ↦ (E.pointed i).upperPrime
      upperPrime_isPrime := fun i ↦ (E.pointed i).upperPrime_isPrime
      upperPrime_under := fun i ↦ (E.pointed i).upperPrime_under
      upperPrime_unique := fun i ↦ (E.pointed i).upperPrime_unique
      initial_under := E.initial_under
      transition_under := E.transition_under
      lowerPrime_mem_fiberSupport := fun i ↦ (E.pointed i).lowerPrime_mem_fiberSupport
      relativeDimension_eq_support := fun i ↦ (E.pointed i).relativeDimension_eq_support }

end PointedCompleteDevissage

end Module
