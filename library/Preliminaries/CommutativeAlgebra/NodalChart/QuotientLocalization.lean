/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/NodalChart/QuotientLocalization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.AtPrime.Basic

/-!
# Localization of a quotient by one element

## Main results

* `DCAG.isLocalization_quotient_atPrime_of_mem_iff`: let `q` be a prime of `A ⧸ (f)` with inverse
  image `p` in `A`. Then `A_p ⧸ (f)` is the localization of `A ⧸ (f)` at `q`.

## References

* [Stacks Project, Tag 0CDC](https://stacks.math.columbia.edu/tag/0CDC)
* [Stacks Project, Tag 07PF](https://stacks.math.columbia.edu/tag/07PF)
-/

@[expose] public noncomputable section

universe u

namespace DCAG

/-- Let `q` be a prime of `A ⧸ (f)` with inverse image `p` in `A`. Then `A_p ⧸ (f)` is the
localization of `A ⧸ (f)` at `q`. -/
theorem isLocalization_quotient_atPrime_of_mem_iff
    {A : Type u} [CommRing A] (f : A) {p : Ideal A} [p.IsPrime]
    {q : Ideal (A ⧸ Ideal.span {f})} [q.IsPrime]
    (hpq : ∀ r : A, Ideal.Quotient.mk (Ideal.span {f}) r ∈ q ↔ r ∈ p) :
    IsLocalization q.primeCompl
      (Localization.AtPrime p ⧸
        (Ideal.span {f}).map (algebraMap A (Localization.AtPrime p))) := by
  have hloc : IsLocalization
      (Algebra.algebraMapSubmonoid (A ⧸ Ideal.span {f}) p.primeCompl)
      (Localization.AtPrime p ⧸
        (Ideal.span {f}).map (algebraMap A (Localization.AtPrime p))) :=
    IsLocalization.of_surjective p.primeCompl (Localization.AtPrime p)
      (Ideal.Quotient.mk (Ideal.span {f})) Ideal.Quotient.mk_surjective
      (Ideal.Quotient.mk _) Ideal.Quotient.mk_surjective rfl
      (fun a ha ↦ by rw [Ideal.mk_ker] at ha ⊢; assumption)
  have hsub : Algebra.algebraMapSubmonoid (A ⧸ Ideal.span {f}) p.primeCompl = q.primeCompl := by
    ext y
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨?_, fun hr ↦ ⟨r, fun hrp ↦ hr ((hpq r).mpr hrp), rfl⟩⟩
    rintro ⟨s, hs, heq⟩ hqr
    refine hs ((hpq s).mp ?_)
    change algebraMap A (A ⧸ Ideal.span {f}) s ∈ q
    rwa [heq]
  rwa [hsub] at hloc

end DCAG
