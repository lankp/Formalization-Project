/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/SupportedSectionsProZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Preliminaries.MoreOnAlgebra.LocalCohomology.ModulesSupportedIn

/-!
# Pro-vanishing of sections with support from its local counterparts

Let `A` be a Noetherian ring, `T ⊆ Spec(A)` a subset and `(M_k)` an inverse system of finite
`A`-modules with transition maps `M_k → M_m` for `m ≤ k`. This file proves that the inverse
system `{H⁰_T(M_k)}` of sections with support in `T` is *pro-zero* — for every `m` there is a
`k ≥ m` such that `H⁰_T(M_k) → M_m` vanishes — as soon as the analogous statement holds at every
prime `𝔮 ∈ T` for the sections of the localizations supported at the closed point: for every `m`
there is an `m₂ ≥ m` such that an element of `M_{m₂}` whose annihilator has no prime strictly
between itself and `𝔮` maps to an element of `M_m` killed by some `t ∉ 𝔮`.

## References

* [Stacks Project, Tag 0EJE](https://stacks.math.columbia.edu/tag/0EJE)
* [Stacks Project, Tag 0EF9](https://stacks.math.columbia.edu/tag/0EF9), for the shape of the
  argument.
-/

@[expose] public section

universe u v

namespace DCAG.LocalCohomology

variable {A : Type u} [CommRing A]

/-- A section with support in `T` is killed by an element outside every prime not in `T`. -/
theorem exists_smul_eq_zero_of_mem_sectionsWithSupportIn {T : Set (PrimeSpectrum A)}
    {M : Type v} [AddCommGroup M] [Module A M] {x : M} (hx : x ∈ sectionsWithSupportIn A T M)
    {q : PrimeSpectrum A} (hq : q ∉ T) : ∃ t ∉ q.asIdeal, t • x = 0 := by
  rw [mem_sectionsWithSupportIn_iff] at hx
  by_contra h
  push Not at h
  exact hq (hx fun a ha => by_contra fun hn => h a hn ha)

end DCAG.LocalCohomology

end
