/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/ResidueFieldColimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import Preliminaries.CommutativeAlgebra.AdjoinRoot.LocalRing
public import Preliminaries.CommutativeAlgebra.Flat.LocalConstruction
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Finite étale algebras with a given residue field extension

Let `R` be a local ring with residue field `k` and `K/k` a separable algebraic extension.

## Main results

* `DCAG.Etale.ResidueFieldColimit.etale_adjoinRoot`: `R[X]/(f)` is étale over `R` if the derivative
  of `f` is invertible in it.
* `DCAG.Etale.ResidueFieldColimit.etale_adjoinRoot_of_separable`: `R[X]/(f)` is étale over `R` if
  `f` has a separable irreducible reduction.

## References

* [Stacks Project, Tag 03C3](https://stacks.math.columbia.edu/tag/03C3)
-/

@[expose] public section

universe u v w

@[expose] public section

open Polynomial IsLocalRing

namespace DCAG.Etale.ResidueFieldColimit

/-- **A monogenic algebra with invertible derivative is étale.** If `p : A[X]` is monic and the
derivative of `p` is a unit in `AdjoinRoot p`, then `AdjoinRoot p` is étale over `A`.

This is the standard étale algebra `A[X][1/g] ⧸ (p)` of the pair `(p, derivative p)`, whose
localization is trivial because `derivative p` is already invertible. -/
@[ega "IV 18.4.3" "(F)"]
theorem etale_adjoinRoot {A : Type*} [CommRing A] {p : A[X]} (hp : p.Monic)
    (hu : IsUnit (AdjoinRoot.mk p (derivative p))) : Algebra.Etale A (AdjoinRoot p) :=
  let P : StandardEtalePair A := ⟨p, hp, derivative p, ⟨1, 0, 1, by ring⟩⟩
  Algebra.Etale.of_equiv (P.equivAwayAdjoinRoot.trans
    ((IsLocalization.atUnit (AdjoinRoot p)
      (Localization.Away (AdjoinRoot.mk p (derivative p))) _ hu).restrictScalars A).symm)

section Monogenic

variable {A : Type u} [CommRing A] [IsLocalRing A] {p : A[X]}

/-- **The derivative is invertible in a monogenic algebra with separable irreducible reduction.**
If `AdjoinRoot p` is local and the reduction `p̄` of `p` is irreducible and separable, then
`derivative p` is a unit in `AdjoinRoot p`: otherwise it lies in the maximal ideal
`𝔪 · AdjoinRoot p`, so `p̄ ∣ derivative p̄` in `κ(A)[X]`, and coprimality of `p̄` with
`derivative p̄` would make `p̄` a unit. -/
private theorem isUnit_mk_derivative (hirr : Irreducible (p.map (residue A)))
    (hsep : (p.map (residue A)).Separable) [IsLocalRing (AdjoinRoot p)] :
    IsUnit (AdjoinRoot.mk p (derivative p)) := by
  by_contra hu
  have hmem : AdjoinRoot.mk p (derivative p) ∈ (maximalIdeal A).map (AdjoinRoot.of p) := by
    rw [← AdjoinRoot.maximalIdeal_eq_map_maximalIdeal hirr]
    exact (IsLocalRing.mem_maximalIdeal _).mpr (mem_nonunits_iff.mpr hu)
  have h0 : (Ideal.Quotient.mk ((maximalIdeal A).map (AdjoinRoot.of p)))
      (AdjoinRoot.mk p (derivative p)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have key := AdjoinRoot.quotEquivQuotMap_apply_mk p (derivative p) (maximalIdeal A)
  rw [h0, map_zero] at key
  have hdvd : p.map (residue A) ∣ (derivative p).map (residue A) := by
    rw [← Ideal.mem_span_singleton]
    exact Ideal.Quotient.eq_zero_iff_mem.mp key.symm
  have hc : IsCoprime (p.map (residue A)) (derivative (p.map (residue A))) := hsep
  rw [Polynomial.derivative_map] at hc
  exact hirr.not_isUnit (hc.isUnit_of_dvd' dvd_rfl hdvd)

/-- **A monogenic algebra with separable irreducible reduction over a local ring is étale.** -/
theorem etale_adjoinRoot_of_separable (hp : p.Monic)
    (hirr : Irreducible (p.map (residue A))) (hsep : (p.map (residue A)).Separable)
    [IsLocalRing (AdjoinRoot p)] : Algebra.Etale A (AdjoinRoot p) :=
  etale_adjoinRoot hp (isUnit_mk_derivative hirr hsep)

end Monogenic

/-! ### The category of étale lifts, and the transfinite assembly

The transfinite recursion of the source is run as Mathlib's transfinite iteration of a successor
structure (`CategoryTheory.SmallObject.SuccStruct.iterationFunctor`): a hand-rolled well-founded
recursion cannot express it, because the transition maps at a stage have types depending on the
stages below. Étale lifts are therefore organized into a category, in which a directed system is
a functor (so the cocycle is functoriality) and the colimit engine of
[StacksProject 03C3]'s infrastructure provides the colimits of well-ordered shape.
-/

end DCAG.Etale.ResidueFieldColimit

end

@[expose] public section

end
