/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/SliceNonZeroDivisor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria

/-!
# The quotient of a flat algebra by a nonzerodivisor on a fibre

Let `A → B` be a flat map of finite type of Noetherian rings, let `q` be a prime of `B` over `p` and
let `h ∈ B` be a nonzerodivisor on `B_q / p B_q`. Then for some `g ∉ q` the element `h` is a
nonzerodivisor in `B_g` and `(B/hB)_{q'}` is flat over `A` for every prime `q'` with `g ∉ q'`.

## Main results

* `DCAG.Flatness.mem_nonZeroDivisors_atPrime_and_flat_quotient_of_fibre`: `h` is a nonzerodivisor in
  `B_q` and `B_q / h B_q` is flat over `A`.
* `DCAG.Flatness.localizedModuleQuotientSpanEquiv`: the localization of `B / hB` is the quotient of
  the localization of `B` by `h`.

## References

* [Stacks Project, Tag 056Y](https://stacks.math.columbia.edu/tag/056Y)
* [Stacks Project, Tag 00MF](https://stacks.math.columbia.edu/tag/00MF)
* [Stacks Project, Tag 00RC](https://stacks.math.columbia.edu/tag/00RC)
* [Stacks Project, Tag 061L](https://stacks.math.columbia.edu/tag/061L)
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence

namespace DCAG.Flatness

section Bridge

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] (pm : Submonoid B) (h : B)

/-- The isomorphism between the quotient of the localization of `B` at `pm` by the image of `h` and
the localization of `B / hB`. -/
noncomputable def localizedModuleQuotientSpanEquiv :
    (Localization pm ⧸ Ideal.span {algebraMap B (Localization pm) h}) ≃ₗ[A]
      LocalizedModule pm (B ⧸ Ideal.span {h}) :=
  let N : Submodule B B := Ideal.span {h}
  have hspan : N.localized' (Localization pm) pm (Algebra.linearMap B (Localization pm)) =
      Ideal.span {algebraMap B (Localization pm) h} := by
    rw [show N = Ideal.span {h} from rfl, Submodule.localized'_span]
    simp
  ((Submodule.quotEquivOfEq _ _ hspan.symm).restrictScalars A).trans
    ((IsLocalizedModule.linearEquiv pm
      (N.toLocalizedQuotient' (Localization pm) pm (Algebra.linearMap B (Localization pm)))
      (LocalizedModule.mkLinearMap pm (B ⧸ N))).restrictScalars A)

/-- Flatness over the base of the quotient of `Localization pm` by the image of `h` is the same
as flatness of the localization at `pm` of the ring quotient `B / hB`. -/
theorem flat_localizedModule_quotient_iff :
    Module.Flat A (Localization pm ⧸ Ideal.span {algebraMap B (Localization pm) h}) ↔
      Module.Flat A (LocalizedModule pm (B ⧸ Ideal.span {h})) :=
  ⟨fun _ ↦ Module.Flat.of_linearEquiv (localizedModuleQuotientSpanEquiv pm h).symm,
    fun _ ↦ Module.Flat.of_linearEquiv (localizedModuleQuotientSpanEquiv pm h)⟩

end Bridge

section Local

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
  [IsNoetherianRing A] [IsNoetherianRing B] [Module.Flat A B]

open Module.Flat

omit [IsNoetherianRing A] in
/-- Let `A → B` be a flat ring map with `B` Noetherian and let `q` be a prime of `B` over `p`. If
`h` is a nonzerodivisor on `B_q / p B_q`, then it is one in `B_q` and `B_q / h B_q` is flat over
`A`. See also [SGA, 3 V 7.2]. -/
theorem mem_nonZeroDivisors_atPrime_and_flat_quotient_of_fibre (q : Ideal B) [q.IsPrime] {h : B}
    (hreg : Ideal.Quotient.mk (Ideal.map (algebraMap A (Localization.AtPrime q))
        (q.comap (algebraMap A B))) (algebraMap B (Localization.AtPrime q) h) ∈
      nonZeroDivisors (Localization.AtPrime q ⧸
        Ideal.map (algebraMap A (Localization.AtPrime q)) (q.comap (algebraMap A B)))) :
    algebraMap B (Localization.AtPrime q) h ∈ nonZeroDivisors (Localization.AtPrime q) ∧
      Module.Flat A (Localization.AtPrime q ⧸
        Ideal.span {algebraMap B (Localization.AtPrime q) h}) := by
  set p : Ideal A := q.comap (algebraMap A B)
  have : p.IsPrime := Ideal.comap_isPrime _ _
  have : q.LiesOver p := ⟨rfl⟩
  let _ := Localization.AtPrime.algebraOfLiesOver p q
  have hmap : Ideal.map (algebraMap (Localization.AtPrime p) (Localization.AtPrime q))
      (maximalIdeal (Localization.AtPrime p)) =
      Ideal.map (algebraMap A (Localization.AtPrime q)) p := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map,
      ← IsScalarTower.algebraMap_eq A (Localization.AtPrime p) (Localization.AtPrime q)]
  have : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) := by
    rw [Localization.AtPrime.algebraMap_eq]
    infer_instance
  have key :=
    mem_nonZeroDivisors_and_flat_quotient_span_singleton
      (R := Localization.AtPrime p) (S := Localization.AtPrime q)
      (f := algebraMap B (Localization.AtPrime q) h) (by rwa [hmap])
  exact ⟨key.1, (Module.flat_iff_of_isLocalization (R := A) (Localization.AtPrime p)
    p.primeCompl _).mp key.2⟩

end Local

end DCAG.Flatness
