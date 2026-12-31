/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/EvaluatingSectionsSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.EvaluatingSections

/-!
# Values of sums of sections of an internal Hom complex

Let `(C, O)` be a ringed site and `L`, `M` complexes of `O`-modules. The value `f(x)` of a local
section `f` of `SheafHom(L, M)` at a local section `x` of `L` is additive in `f` and `x`. This file
states this for finite sums.

## Main results

* `AlgebraicGeometry.RingedSite.applyHomSectionOver_sum_left`,
  `AlgebraicGeometry.RingedSite.applyHomSectionOver_sum_right`: the two statements.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  {L M : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ}
  (H : SheafHomComplex X L M)

/-- The value of the zero section is zero. -/
theorem applyHomSectionOver_zero_left (U V : X.C) (i : V ⟶ U) (n p q : ℤ) (hpq : p + n = q)
    (x : (L.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq 0 x = 0 :=
  congrArg (fun z : CochainComplex.HomComplex.Cochain _ _ n ↦
    ((z.v p q hpq).val.app (op (Over.mk i))) x) (map_zero (H.sectionsEquiv U n))

/-- The value of a finite sum of sections of `SheafHom(L, M)` is the sum of the values. -/
theorem applyHomSectionOver_sum_left {κ : Type*} (t : Finset κ) (U V : X.C) (i : V ⟶ U)
    (n p q : ℤ) (hpq : p + n = q) (f : κ → (H.obj.X n).val.obj (op U))
    (x : (L.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq (∑ l ∈ t, f l) x =
      ∑ l ∈ t, applyHomSectionOver X H U V i n p q hpq (f l) x := by
  classical
  induction t using Finset.induction with
  | empty => exact applyHomSectionOver_zero_left X H U V i n p q hpq x
  | insert b u hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, applyHomSectionOver_add_left, ih]

/-- The value at a finite sum of sections of `L` is the sum of the values. -/
theorem applyHomSectionOver_sum_right {κ : Type*} (t : Finset κ) (U V : X.C) (i : V ⟶ U)
    (n p q : ℤ) (hpq : p + n = q) (f : (H.obj.X n).val.obj (op U))
    (x : κ → (L.X p).val.obj (op V)) :
    applyHomSectionOver X H U V i n p q hpq f (∑ l ∈ t, x l) =
      ∑ l ∈ t, applyHomSectionOver X H U V i n p q hpq f (x l) :=
  map_sum _ _ _

end AlgebraicGeometry.RingedSite

end
