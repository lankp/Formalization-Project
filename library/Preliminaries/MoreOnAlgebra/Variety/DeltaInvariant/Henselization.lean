/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/DeltaInvariant/Henselization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationMinimalPrimes
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.MoreOnAlgebra.Excellent.Basic
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuasiFinite
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuotientCompletion
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension

/-!
# The dimension of a strict henselization

A local ring and a strict henselization of it have the same Krull dimension.

## Main results

* `IsLocalRing.strictHenselization_ringKrullDim`: the dimensions are equal.

## References

* [Stacks Project, Tag 0C3V](https://stacks.math.columbia.edu/tag/0C3V)
-/

@[expose] public section

open CategoryTheory IsLocalRing
open scoped TensorProduct

universe u v w U

namespace IsLocalRing

/-- An ind-étale algebra is ind-étale after the lift of the ring and the algebra to one universe. -/
private theorem ind_etale_ulift {A : Type u} {Ash : Type w} [CommRing A] [CommRing Ash]
    [Algebra A Ash] (hind : (CommAlgCat.etale.{max u w} A).ind.{max u w}
      (CommAlgCat.of A (ULift.{u} Ash))) :
    letI : Algebra (ULift.{w} A) (ULift.{u} Ash) :=
      ((ULift.ringEquiv (R := Ash)).symm.toRingHom.comp
        ((algebraMap A Ash).comp (ULift.ringEquiv (R := A)).toRingHom)).toAlgebra
    (CommAlgCat.etale.{max u w} (ULift.{w} A)).ind.{max u w}
      (CommAlgCat.of (ULift.{w} A) (ULift.{u} Ash)) :=
  DCAG.Henselization.Shared.ind_etale_restrictScalars (ULift.ringEquiv (R := A))
    (CommAlgCat.of A (ULift.{u} Ash)) hind

variable {A : Type u} {Ash : Type w} [CommRing A] [IsLocalRing A]
  [CommRing Ash] [IsLocalRing Ash] [Algebra A Ash]

/-- A local ring `A` and a henselization of it with residue field `ksep` have the same Krull
dimension; for a separable closure `ksep` it is a strict henselization. See also
[SGA, 5 I 3.1.3]. -/
@[stacks 0C3V "strict_henselization_properties"]
lemma strictHenselization_ringKrullDim
    (ksep : Type v) [Field ksep] [Algebra (IsLocalRing.ResidueField A) ksep]
    [IsLocalRing.IsHenselization A ksep Ash] : ringKrullDim Ash = ringKrullDim A := by
  have : Module.FaithfullyFlat A Ash :=
    IsLocalRing.IsHenselization.faithfullyFlat (R := A) (L := ksep) (Rh := Ash)
  let A' := ULift.{w} A
  let Ash' := ULift.{u} Ash
  let eA : A' ≃+* A := ULift.ringEquiv
  let eAsh : Ash' ≃+* Ash := ULift.ringEquiv
  have : IsLocalRing A' := eA.symm.isLocalRing
  have : IsLocalRing Ash' := eAsh.symm.isLocalRing
  let : Algebra A' Ash' :=
    (eAsh.symm.toRingHom.comp ((algebraMap A Ash).comp eA.toRingHom)).toAlgebra
  have hind := ind_etale_ulift
    (IsLocalRing.IsHenselization.ind_etale (R := A) (L := ksep) (Rh := Ash))
  refine le_antisymm ?_ (ringKrullDim_le_of_faithfullyFlat A Ash)
  rw [← ringKrullDim_eq_of_ringEquiv eAsh, ← ringKrullDim_eq_of_ringEquiv eA]
  exact ringKrullDim_le_of_ind_etale A' Ash' hind

end IsLocalRing
