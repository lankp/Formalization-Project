/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.Localization.Ideal
public import Preliminaries.CommutativeAlgebra.Blowup.Defs
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.CommutativeAlgebra.NodalChart.QuotientLocalization
public import Preliminaries.CommutativeAlgebra.NodalChart.Regularity
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Colimit
public import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
public import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk

/-!
# Hypersurfaces in regular local rings

Let `A` be a regular local ring with maximal ideal $\mathfrak{m}$ and `h` a nonzero element of
$\mathfrak{m}$.  The quotient `A ⧸ (h)` has dimension $\dim A - 1$.  Its maximal ideal needs as many
generators as $\mathfrak{m}$ if $h \in \mathfrak{m}^2$, and one fewer otherwise.

## Main results

* `IsRegularLocalRing.quotient_span_singleton_iff`: `A ⧸ (h)` is regular if and only if
  $h \notin \mathfrak{m}^2$.
* `IsRegularRing.isRegularLocalRing_atPrime_quotient_iff`,
  `IsRegularRing.isRegularLocalRing_atPrime_quotient_iff_of_isMaximal`: the localizations of the
  quotient of a regular domain by one element.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 8.4.
-/

public section

universe u

open IsLocalRing

/-- Lemma 8.4 (`lem:hypersurface_regular`). Let `A` be a regular local ring with maximal ideal
$\mathfrak{m}$ and `h` a nonzero element of $\mathfrak{m}$. Then `A ⧸ (h)` is regular if and only if
$h \notin \mathfrak{m}^2$. The two implications are AxiomMath's
`DCAG.not_isRegularLocalRing_quotient_span_singleton_of_mem_sq` and
`DCAG.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton`. -/
@[paper Lan26g "lem:hypersurface_regular"]
theorem IsRegularLocalRing.quotient_span_singleton_iff {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {h : A} (hm : h ∈ maximalIdeal A) (h0 : h ≠ 0) :
    IsRegularLocalRing (A ⧸ Ideal.span {h}) ↔ h ∉ maximalIdeal A ^ 2 :=
  have : IsDomain A := IsRegularLocalRing.isDomain A
  ⟨fun H h2 ↦ DCAG.not_isRegularLocalRing_quotient_span_singleton_of_mem_sq
    (mem_nonZeroDivisors_of_ne_zero h0) h2 H,
    DCAG.RegularLocalRing.DirectedColimit.isRegularLocalRing_quotient_span_singleton hm⟩

/-- Let `Q` be a prime ideal of `A` containing `f`. -/
theorem Ideal.exists_localization_quotient_ringEquiv {A : Type u} [CommRing A] {f : A}
    (Q : Ideal A) [Q.IsPrime] (hf : f ∈ Q) :
    ∃ (q : Ideal (A ⧸ Ideal.span {f})) (_ : q.IsPrime),
      (∀ r : A, Ideal.Quotient.mk (Ideal.span {f}) r ∈ q ↔ r ∈ Q) ∧
      Nonempty (Localization.AtPrime q ≃+*
        Localization.AtPrime Q ⧸ Ideal.span {algebraMap A (Localization.AtPrime Q) f}) := by
  have hker : RingHom.ker (Ideal.Quotient.mk (Ideal.span {f})) ≤ Q := by
    rw [Ideal.mk_ker]; exact (Ideal.span_singleton_le_iff_mem _).2 hf
  have hq := Ideal.map_isPrime_of_surjective (I := Q) Ideal.Quotient.mk_surjective hker
  have hqQ (r : A) : Ideal.Quotient.mk (Ideal.span {f}) r ∈
      Q.map (Ideal.Quotient.mk (Ideal.span {f})) ↔ r ∈ Q := by
    rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, sup_eq_left.2 hker]
  have := DCAG.isLocalization_quotient_atPrime_of_mem_iff f hqQ
  have e := (IsLocalization.algEquiv (Q.map (Ideal.Quotient.mk (Ideal.span {f}))).primeCompl
    (Localization.AtPrime Q ⧸ (Ideal.span {f}).map (algebraMap A (Localization.AtPrime Q)))
    (Localization.AtPrime (Q.map (Ideal.Quotient.mk (Ideal.span {f}))))).toRingEquiv
  rw [Ideal.map_span, Set.image_singleton] at e
  exact ⟨_, hq, hqQ, ⟨e.symm⟩⟩

namespace IsRegularRing
variable {A : Type u} [CommRing A] [IsRegularRing A] [IsDomain A] {f : A} (hf : f ≠ 0) {p : Ideal A}
  {q : Ideal (A ⧸ Ideal.span {f})} [q.IsPrime]

include hf in
/-- Let `A` be a regular domain, `f` a nonzero element and `q` a prime ideal of `A ⧸ (f)` with
preimage `p` in `A`. Then the localization of `A ⧸ (f)` at `q` is regular if and only if the image
of `f` in `A_p` is not in the square of the maximal ideal. -/
theorem isRegularLocalRing_atPrime_quotient_iff [p.IsPrime]
    (hpq : ∀ r : A, Ideal.Quotient.mk (Ideal.span {f}) r ∈ q ↔ r ∈ p) :
    IsRegularLocalRing (Localization.AtPrime q) ↔
      algebraMap A (Localization.AtPrime p) f ∉ maximalIdeal (Localization.AtPrime p) ^ 2 := by
  have hfp : f ∈ p := (hpq f).1 (by
    rw [Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self f)]
    exact q.zero_mem)
  have := DCAG.isLocalization_quotient_atPrime_of_mem_iff f hpq
  have e := (IsLocalization.algEquiv q.primeCompl
    (Localization.AtPrime p ⧸ (Ideal.span {f}).map (algebraMap A (Localization.AtPrime p)))
    (Localization.AtPrime q)).toRingEquiv
  rw [Ideal.map_span, Set.image_singleton] at e
  have h : IsRegularLocalRing (Localization.AtPrime q) ↔ IsRegularLocalRing
      (Localization.AtPrime p ⧸ Ideal.span {algebraMap A (Localization.AtPrime p) f}) :=
    ⟨fun _ ↦ .of_ringEquiv e.symm, fun _ ↦ .of_ringEquiv e⟩
  refine h.trans (IsRegularLocalRing.quotient_span_singleton_iff ?_ ?_)
  · rw [← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p)]
    exact Ideal.mem_map_of_mem _ hfp
  · exact fun h ↦ hf (IsLocalization.injective (Localization.AtPrime p)
      (Ideal.primeCompl_le_nonZeroDivisors p) (h.trans (map_zero _).symm))

include hf in
/-- Let `A` be a regular domain, `f` a nonzero element and `q` a prime ideal of `A ⧸ (f)` whose
preimage `p` in `A` is maximal.  Then the localization of `A ⧸ (f)` at `q` is regular if and only if
`f ∉ p ^ 2`. -/
theorem isRegularLocalRing_atPrime_quotient_iff_of_isMaximal [hp : p.IsMaximal]
    (hpq : ∀ r : A, Ideal.Quotient.mk (Ideal.span {f}) r ∈ q ↔ r ∈ p) :
    IsRegularLocalRing (Localization.AtPrime q) ↔ f ∉ p ^ 2 := by
  have hprim : (p ^ 2).IsPrimary := Ideal.isPrimary_of_isMaximal_radical (by
    rwa [Ideal.radical_pow _ two_ne_zero, hp.isPrime.radical])
  have hdisj : Disjoint (p.primeCompl : Set A) (p ^ 2 : Ideal A) :=
    Set.disjoint_left.2 fun x hx h ↦ hx (Ideal.pow_le_self two_ne_zero h)
  rw [isRegularLocalRing_atPrime_quotient_iff hf hpq,
    ← IsLocalization.AtPrime.map_eq_maximalIdeal p (Localization.AtPrime p), ← Ideal.map_pow]
  exact not_congr (iff_of_eq (congrArg (f ∈ ·)
    (IsLocalization.under_map_of_isPrimary_disjoint p.primeCompl (Localization.AtPrime p) hprim
      hdisj)))
end IsRegularRing
