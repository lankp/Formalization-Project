/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/ResolutionOfAnyAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.NaiveCotangent.Complex
public import Preliminaries.DividedPowerAlgebra.TateResolution.TateColimitResolution

/-!
# Every algebra has a Tate resolution

## Main results

* `DividedPowers.TateResolution.exists_tateResolution`: every algebra has a Tate resolution along
  a surjection from a polynomial ring.

## References

* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u

/-- For every $R$-algebra $S$ there are a surjection $\varphi : R[x_i] \to S$, with variables
indexed in the universe of $S$, and a Tate resolution of $S$ along $\varphi$. -/
theorem exists_tateResolution (R S : Type u) [CommRing R] [CommRing S] [Algebra R S] :
    ∃ (σ : Type u) (φ : MvPolynomial σ R →ₐ[R] S),
      Function.Surjective φ ∧ Nonempty (Resolution R S σ φ) :=
  have hsurj : Function.Surjective (MvPolynomial.aeval (R := R) (id : S → S)) :=
    DCAG.CommAlg.NaiveCotangentComplex.canonical_presentation_surjective
  ⟨S, _, hsurj, ⟨tateResolution _ hsurj⟩⟩

end DividedPowers.TateResolution
