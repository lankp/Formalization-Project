/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormallySmooth/FieldCotangent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.FormallySmooth.Presentation

/-!
# Formally smooth field extensions and the cotangent complex

## Main results

* `Algebra.formallySmooth_iff_subsingleton_h1Cotangent`: a field `K` is formally smooth over `R` if
  and only if `H₁(L_{K/R}) = 0`.

## References

* [StacksProject 031Z](https://stacks.math.columbia.edu/tag/031Z)
* [StacksProject 031J](https://stacks.math.columbia.edu/tag/031J)

## Tags

formally smooth, field extension, cotangent complex, naive cotangent complex, Kähler differentials
-/

@[expose] public section

namespace DCAG.FormallySmooth.CotangentVanishing

/-- A field `K` over a commutative ring `R` is formally smooth over `R` if and only if
`H₁(L_{K/R}) = 0`. -/
@[stacks 031Z]
theorem _root_.Algebra.formallySmooth_iff_subsingleton_h1Cotangent
    (R K : Type*) [CommRing R] [Field K] [Algebra R K] :
    Algebra.FormallySmooth R K ↔ Subsingleton (Algebra.H1Cotangent R K) :=
  ((Algebra.FormallySmooth.tfae_of_surjective
      (Algebra.Generators.self R K).algebraMap_surjective).out 1 4).trans
    (and_iff_right Module.Projective.of_free)

end DCAG.FormallySmooth.CotangentVanishing
