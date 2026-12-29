/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Nagata/QuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.Quotient
public import Preliminaries.CommutativeAlgebra.Nagata.JapaneseCriteria

/-!
# Quasi-finite algebras over a Nagata ring

## Main results

* `isNagataRing_of_quasiFinite`: a quasi-finite algebra over a Nagata ring is a Nagata ring.

## References

* [Stacks Project, Tag 00PL](https://stacks.math.columbia.edu/tag/00PL)
* [Stacks Project, Tag 032T](https://stacks.math.columbia.edu/tag/032T)
-/

@[expose] public section

universe u

@[expose] public section

namespace DCAG.Nagata.QuasiFiniteAscent

/-- `S ⧸ q` is a quasi-finite `R ⧸ p`-algebra if `S` is a quasi-finite `R`-algebra and `q` lies
over `p`. This is the quasi-finite sibling of `algebra_finiteType_of_liesOver`. -/
private theorem algebra_quasiFinite_of_liesOver {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] (q : Ideal S) (p : Ideal R) [q.LiesOver p] [Algebra.QuasiFinite R S] :
    Algebra.QuasiFinite (R ⧸ p) (S ⧸ q) :=
  .of_restrictScalars R (R ⧸ p) (S ⧸ q)

/-- **A quasi-finite algebra over a Nagata ring is a Nagata ring.** If `R` is a Nagata ring —
Noetherian, with every quotient `R ⧸ p` by a prime N-2 — and `R → S` is quasi-finite, that is of
finite type with finite-dimensional fibres (for example module-finite), then `S` is a Nagata ring.

Quasi-finiteness in the sense of [Stacks, Tag 00PL] is the conjunction
`[Algebra.FiniteType R S] [Algebra.QuasiFinite R S]`, Mathlib's `Algebra.QuasiFinite` omitting the
finite type condition. No injectivity is required: the map `R → S` is arbitrary. -/
@[stacks 032T]
public theorem _root_.isNagataRing_of_quasiFinite {R S : Type u} [CommRing R] [CommRing S]
    [Algebra R S]
    [Algebra.FiniteType R S] [Algebra.QuasiFinite R S] (hR : IsNagataRing R) :
    IsNagataRing S := by
  have : IsNoetherianRing R := hR.1
  refine ⟨Algebra.FiniteType.isNoetherianRing R S, fun q _ ↦ ?_⟩
  have := algebra_quasiFinite_of_liesOver q (q.under R)
  exact isJapaneseRing_of_quasiFinite (hR.2 (q.under R))

end DCAG.Nagata.QuasiFiniteAscent

end

@[expose] public section

end
