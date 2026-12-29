/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FlatLocusFiniteModuleOpenness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

import SchemeTheory.MorphismsOfSchemes.Flat.StalkFinitePresentationAffine

public import Preliminaries.CommutativeAlgebra.Flat.FlatLocusFiniteModule
public import Preliminaries.Tags.StacksAttribute

/-!
# Openness of the relative flat locus of a finite module, and finite presentation on it

Let `R → S` be a ring map of finite presentation and let `M` be a *finite* `S`-module. The
relative flat locus `U = {q ⊂ S prime | M_q flat over R}` is open in `Spec S` as soon as `R` has
only finitely many weakly associated primes, and `M` becomes finitely presented on every basic
open contained in `U`. Those are two of the three assertions of Stacks 05IL.

Both are formal consequences of the affine content of Stacks 05IK,
`DCAG.Flatness.ExistsAwayFlatFinitePresentationOfFlatAtPrime`: openness because flatness on a
basic open gives flatness at each of its primes
(`Module.Flat.localizedModule_atPrime_of_away`), and finite presentation because finite
presentation is Zariski-local (`Module.FinitePresentation.of_localizationSpan`), which turns the
local statement into finite presentation of a module flat at every prime; the assertion on a
basic open `D(g)` is that statement applied to `R → S_g` and `M_g`, for which the primes of `S_g`
are the primes of `S` in `D(g)` and `(M_g)_P` is `M_{P ∩ S}` by composing two localizations.

## Main results

* `DCAG.Flatness.isOpen_setOf_flat_localizedModule_atPrime_of_finite_weaklyAssociatedPrimes`
  is the openness assertion of Stacks 05IL.

Flatness over `R` on a basic open contained in `U` is the remaining assertion of Stacks 05IL and
needs none of this: it is
`DCAG.Flatness.OpenFlatLocus.flat_localizedModule_away_of_forall_flat_atPrime`.

## Implementation notes

These three statements live here rather than beside
`DCAG.Flatness.ExistsAwayFlatFinitePresentationOfFlatAtPrime` in
`library/Preliminaries/CommutativeAlgebra/Flat/FlatLocusFiniteModule.lean`, where that definition is
made, because
the theorem that discharges it —
`DCAG.Flatness.existsAwayFlatFinitePresentationOfFlatAtPrime` — is proved through the geometry
of Stacks 05I5 and 05I7, and therefore *below* the module making the definition. A file stating
the definition cannot import its own proof.

That proof is reached by a non-`public` import, so the instances of the geometric development do
not propagate to the ring-theoretic consumers of this file; in particular the module structure on
the stalk of a sheaf of modules does not become visible to them.

## References

* [Stacks Project, Tag 05IL](https://stacks.math.columbia.edu/tag/05IL)
* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
-/

public section

universe u v w

namespace DCAG.Flatness

variable {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
  [Algebra.FinitePresentation R S] {M : Type w} [AddCommGroup M] [Module S M] [Module R M]
  [IsScalarTower R S M] [Module.Finite S M]

/-- **Stacks Project, Tag 05IL (openness).** For a ring map `R → S` of finite presentation and a
finite `S`-module `M`, the locus of primes `q` of `S` at which `M_q` is flat over `R` is open in
`Spec S`, provided `R` has only finitely many weakly associated primes. -/
@[stacks 05IL "openness of the relative flat locus",
  ega "IV 11.1.6" "case C = B",
  ega "IV 11.3.3" "WeakAss finite"]
theorem isOpen_setOf_flat_localizedModule_atPrime_of_finite_weaklyAssociatedPrimes
    (hR : (weaklyAssociatedPrimes R R).Finite) :
    IsOpen {q : PrimeSpectrum S | Module.Flat R (LocalizedModule.AtPrime q.asIdeal M)} := by
  rw [isOpen_iff_forall_mem_open]
  intro q hq
  obtain ⟨g, hgq, -, hflat⟩ := existsAwayFlatFinitePresentationOfFlatAtPrime R S M hR q hq
  refine ⟨PrimeSpectrum.basicOpen g, fun q' hq' => ?_, (PrimeSpectrum.basicOpen g).2, hgq⟩
  have : Module.Flat R (LocalizedModule.Away g M) := hflat
  exact Module.Flat.localizedModule_atPrime_of_away q'.asIdeal g
    ((PrimeSpectrum.mem_basicOpen g q').mp hq')

end DCAG.Flatness

end
