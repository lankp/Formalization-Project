/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesCohomologyFiniteReduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ReesSmulCompatible

/-!
# Cohomology of the powers of an ideal over the Rees algebra

Let `X` be proper over `Spec A` with `A` Noetherian, `I` an ideal of `A` and `ℱ` a coherent module
on `X`.  The cohomology groups of the `Iⁿℱ` form a finite module over the Rees algebra of `I`.

## Main results

* `DCAG.Cohomology.FormalFunctions.isCohomologyReesFinite`: `⨁_{n ≥ 0} Hᵖ(X, Iⁿℱ)` is finite over
  `⨁_{n ≥ 0} Iⁿ`.

## References

* [Stacks Project, Tag 02O8](https://stacks.math.columbia.edu/tag/02O8)
* [Stacks Project, Tag 0897](https://stacks.math.columbia.edu/tag/0897)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Blowup DCAG.AlgebraicGeometry.GradedProperCohomology

universe u

namespace DCAG.Cohomology.FormalFunctions

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-- Let `A` be Noetherian, `f : X ⟶ Spec A` proper and `ℱ` coherent.  The graded module
`⨁_{n ≥ 0} Hᵖ(X, Iⁿℱ)` is finite over the Rees algebra `⨁_{n ≥ 0} Iⁿ`. -/
@[stacks 02O8, ega "III 3.3.2", ega "III 4.1.7.12" "more general"]
theorem isCohomologyReesFinite [IsNoetherianRing A]
    (F : X.left.Modules) [F.IsCoherent] (p : ℕ)
    (hX : AlgebraicGeometry.IsProper X.hom) :
    IsCohomologyReesFinite I X F p :=
  isCohomologyReesFinite_of_isCoherent I X F p hX
    (fun N _ hX' hft hqc hneg ↦
      isCohomologyReesFiniteOfGradedModule I X N hqc hneg p hX' hft)

end DCAG.Cohomology.FormalFunctions
