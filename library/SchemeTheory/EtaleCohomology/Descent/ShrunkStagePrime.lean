/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/Descent/ShrunkStagePrime.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Localization.Finiteness
public import SchemeTheory.EtaleCohomology.Descent.FiniteCaseTrivialize

/-!
# Primes of a shrunk base and of the algebras over it

The finite case of property (B) for the étale topology, [Stacks, Tag 04DQ], shrinks its base: the
étale local structure theorem [Stacks, Tag 00UL] produces an étale `A`-algebra `A'` with a prime
`p'`, and the decomposition it supplies is then trimmed by inverting an element `a ∉ p'`, so that
the base becomes `A'' = A'[1/a]` and the module-finite side becomes `P'' = P[1/a]` for
`P = A' ⊗[A] B`. The argument must then be *re-entered* over `A''`, because the per-index
trivialisation `DCAG.EtaleCohomology.exists_notMem_bijective_awayMap_algebraMap_of_etale_pair`
is applied to the trimmed decomposition and returns an element of the shrunk base.

Re-entering needs a prime of the shrunk base and primes of the shrunk algebras above it. Neither
can be obtained by pulling a prime back along the shrinking map: `Spec A'' → Spec A'` is an open
immersion and not surjective, and localising away from an element can empty an entire factor of a
decomposition. They are instead *pushed forward*: a prime avoiding the element inverted survives
in the localisation, as the ideal it generates there. This file records that production and the
facts about it that the re-entry consumes — the prime lies over the shrunk prime, it contracts
back to the prime it came from, uniqueness over the shrunk prime follows from uniqueness
downstairs, and the shrunk algebra is still module-finite over the shrunk base.

Everything here is stated for arbitrary localisations `IsLocalization.Away a A''` and
`IsLocalization.Away (algebraMap A' P a) P''` rather than for `Localization.Away`, so that the two
shrinkings the finite case performs — one of the base and one of a factor — can be composed
without rewriting along the comparison isomorphisms of the models.

The prime of the shrunk *base* itself needs nothing new: it is
`DCAG.EtaleCohomology.isPrime_map_algebraMap_of_notMem` together with
`DCAG.EtaleCohomology.under_map_algebraMap_of_notMem` and
`DCAG.EtaleCohomology.liesOver_map_algebraMap_of_notMem`, applied to the localisation
`A' → A'[1/a]`. What is new here is the comparison of the primes of an *algebra* over the shrunk
base with the primes of that algebra over `p'`.

## Main results

* `DCAG.EtaleCohomology.notMem_algebraMap_of_liesOver`: an element of the base outside a prime
  is outside every prime lying over it. This is what makes the element inverted automatically
  avoid every prime of the module-finite side over `p'`, so that no further hypothesis is needed
  to push those primes into the shrunk algebra.

## References

* [Stacks Project, Tag 04DQ](https://stacks.math.columbia.edu/tag/04DQ)
* [Stacks Project, Tag 00UL](https://stacks.math.columbia.edu/tag/00UL)
-/

@[expose] public section

namespace DCAG.EtaleCohomology

/-- **An element of the base outside a prime avoids every prime over it.** If `q` lies over `p`
and `x ∉ p`, then the image of `x` in the algebra is outside `q`, because `p` is by definition the
contraction of `q`.

In the finite case of property (B), [Stacks, Tag 04DQ], this is what makes the shrinking of the
base harmless for the primes that matter: the element inverted is chosen outside `p'`, so it
automatically avoids every prime of the module-finite side lying over `p'`, and each of those
primes therefore survives in the shrunk algebra. -/
theorem notMem_algebraMap_of_liesOver {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (p : Ideal A) (q : Ideal R) [q.LiesOver p] {x : A} (hx : x ∉ p) :
    algebraMap A R x ∉ q := fun hmem => hx (by
  rw [q.over_def p, Ideal.under_def]
  exact Ideal.mem_comap.mpr hmem)

end DCAG.EtaleCohomology

end
