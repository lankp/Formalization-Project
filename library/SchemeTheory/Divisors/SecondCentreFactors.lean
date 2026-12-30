/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/AdmissibleComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; reduced to the declarations that this library needs; names of
modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.QuasiSeparated
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.ReesAlgebra.BlowUp
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# The centre of a second blow-up
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Blowup

/-- **The second-centre factorization of the cited Stacks Lemma 31.32.5 ([Stacks, Tag 0803]).**
For a finitely presented centre `I` on a quasi-compact and quasi-separated scheme `Y` and a
finitely presented centre `Z'` on its blowup, there are `d > 0` and a finite-type ideal sheaf
`J ≤ I ^ d` on `Y`, agreeing with `I ^ d` outside `Supp I ∪ b(Supp Z')`, whose inverse image on
the blowup is `E ^ d · Z'`.

This is the input that turns two successive blowups into one. It is proved by
`AlgebraicGeometry.secondCentreFactorization`.  It is quantified over all quasi-compact
quasi-separated base schemes, because it is applied to bases produced inside the proofs that use
it. -/
def SecondCentreFactorization : Prop :=
  ∀ {Y : Scheme.{u}} [CompactSpace Y] [QuasiSeparatedSpace Y]
    (I : Y.IdealSheafData), FinitePresentation I.subschemeι →
    ∀ Z' : (AlgebraicGeometry.blowUp I).IdealSheafData, FinitePresentation Z'.subschemeι →
      ∃ (d : ℕ) (J : Y.IdealSheafData), 0 < d ∧
        Scheme.IdealSheafData.IsFiniteType J ∧ J ≤ I ^ d ∧
        (∀ x : Y, x ∉ I.supportSet ∪
            (AlgebraicGeometry.blowUpToBase I).base '' Z'.supportSet →
          AlgebraicGeometry.IdealSheafData.stalk J x =
            AlgebraicGeometry.IdealSheafData.stalk (I ^ d) x) ∧
        J.comap (AlgebraicGeometry.blowUpToBase I) =
          AlgebraicGeometry.exceptionalIdeal I ^ d * Z'

end DCAG.Blowup

end
