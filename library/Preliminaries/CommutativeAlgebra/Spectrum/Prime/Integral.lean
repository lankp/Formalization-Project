/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Prime/Integral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# Integral ring maps and prime spectra

## Main results

* `not_le_and_not_le_of_comap_eq_of_ne`: in an integral extension distinct primes with the same
  contraction are incomparable.

Lying over for integral maps is `RingHom.IsIntegral.comap_surjective` (Stacks 00GQ), going up is
`Ideal.exists_ideal_gt_liesOver_of_lt` (Stacks 00GU), and finiteness of the fibres of finite maps is
`Algebra.QuasiFinite.finite_comap_preimage_singleton` (Stacks 05DR).

## References

* [EGA, IV 6.15.5]
* [Stacks Project, Tag 00GQ](https://stacks.math.columbia.edu/tag/00GQ)
* [Stacks Project, Tag 00GT](https://stacks.math.columbia.edu/tag/00GT)
-/

@[expose] public section

add_to_stacks 00GQ RingHom.IsIntegral.comap_surjective
add_to_stacks 00GU Ideal.exists_ideal_gt_liesOver_of_lt
add_to_stacks 05DR "in the generality of a quasi-finite algebra"
  Algebra.QuasiFinite.finite_comap_preimage_singleton

/-- Under an integral extension, two primes with equal contractions along `algebraMap R S` cannot
satisfy `q ≤ q'` unless they are equal. -/
private lemma eq_of_le_of_comap_eq_of_isIntegral
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (q q' : Ideal S) [q.IsPrime]
    (hcomap : q.comap (algebraMap R S) = q'.comap (algebraMap R S))
    (hsub : q ≤ q') : q = q' := by
  by_contra hne
  obtain ⟨x, hx_mem, hx_nmem⟩ := IsConcreteLE.exists_of_lt (lt_of_le_of_ne hsub hne)
  have hmap_ne_bot : q'.map (Ideal.Quotient.mk q) ≠ ⊥ := fun hbot ↦ hx_nmem <| by
    have hmem := Ideal.mem_map_of_mem (Ideal.Quotient.mk q) hx_mem
    rwa [hbot, Ideal.mem_bot, Ideal.Quotient.eq_zero_iff_mem] at hmem
  refine Ideal.under_ne_bot (R ⧸ q.comap (algebraMap R S)) hmap_ne_bot ?_
  rw [Ideal.under_def, eq_bot_iff]
  intro y hy
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  rw [Ideal.mem_comap, Ideal.Quotient.algebraMap_mk_of_liesOver,
      Ideal.mem_quotient_iff_mem_sup, sup_of_le_left hsub] at hy
  rwa [Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem, hcomap, Ideal.mem_comap]

/-- In an integral extension there are no inclusions between distinct primes with the same
contraction: if `q ≠ q'` are primes of `S` with equal contractions along `algebraMap R S`, then
neither contains the other. -/
@[stacks 00GT]
theorem not_le_and_not_le_of_comap_eq_of_ne
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S] [Algebra.IsIntegral R S]
    (q q' : Ideal S) [q.IsPrime] [q'.IsPrime]
    (hcomap : q.comap (algebraMap R S) = q'.comap (algebraMap R S))
    (hne : q ≠ q') : ¬ q ≤ q' ∧ ¬ q' ≤ q :=
  ⟨fun h ↦ hne (eq_of_le_of_comap_eq_of_isIntegral R S q q' hcomap h),
   fun h ↦ hne (eq_of_le_of_comap_eq_of_isIntegral R S q' q hcomap.symm h).symm⟩
