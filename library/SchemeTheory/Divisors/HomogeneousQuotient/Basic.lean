/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HomogeneousQuotient/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import SchemeTheory.Divisors.HomogeneousQuotient.Defs

/-!
# The quotient map of a homogeneous ideal as a graded ring homomorphism

Let `A` be a graded ring and `I` a homogeneous ideal, with `A ⧸ I` carrying the grading
`quotientGrading 𝒜 I`. The quotient map `A → A ⧸ I` is a graded ring homomorphism
`𝒜 →+*ᵍ quotientGrading 𝒜 I`; it is surjective in every degree, its kernel is `I`, and it
commutes with taking graded components. For `ℕ`-graded `A`, `projQuotient` is the scheme
`Proj (A ⧸ I)`.

## Main definitions

* `DCAG.RingTheory.HomogeneousQuotient.quotientMk`: the quotient map `A → A ⧸ I`, for `I` a
  homogeneous ideal, as a graded ring homomorphism `𝒜 →+*ᵍ quotientGrading 𝒜 I`

## Main results

* `DCAG.RingTheory.HomogeneousQuotient.surjective_gradedAddHom_quotientMk`: the quotient map is
  surjective in every degree: the degree-`i` piece of `A ⧸ I` is by construction the image of `𝒜 i`

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0BXL](https://stacks.math.columbia.edu/tag/0BXL)
-/

@[expose] public noncomputable section

open DirectSum

universe u v w

namespace DCAG.RingTheory.HomogeneousQuotient

variable {ι : Type v} {R : Type u} {A : Type w} [DecidableEq ι] [AddMonoid ι]
  [CommRing R] [CommRing A] [Algebra R A] (𝒜 : ι → Submodule R A) [GradedAlgebra 𝒜]
  (I : HomogeneousIdeal 𝒜)

/-- The quotient map `A → A ⧸ I`, for `I` a homogeneous ideal, as a graded ring homomorphism
`𝒜 →+*ᵍ quotientGrading 𝒜 I`. -/
def quotientMk : 𝒜 →+*ᵍ quotientGrading 𝒜 I where
  __ := Ideal.Quotient.mk I.toIdeal
  map_mem h := quotientGrading_mk_mem 𝒜 I h

/-- The graded quotient map sends `a` to its class `Ideal.Quotient.mk I.toIdeal a`. -/
@[simp]
theorem quotientMk_apply (a : A) : quotientMk 𝒜 I a = Ideal.Quotient.mk I.toIdeal a := rfl

/-- The quotient map is surjective in every degree: the degree-`i` piece of `A ⧸ I` is by
construction the image of `𝒜 i`. -/
theorem surjective_gradedAddHom_quotientMk (i : ι) :
    Function.Surjective (GradedRingHom.gradedAddHom (quotientMk 𝒜 I) i) := by
  intro y
  obtain ⟨a, ha, hay⟩ := (mem_quotientGrading_iff 𝒜 I).1 y.2
  exact ⟨⟨a, ha⟩, Subtype.ext hay⟩

end DCAG.RingTheory.HomogeneousQuotient

end
