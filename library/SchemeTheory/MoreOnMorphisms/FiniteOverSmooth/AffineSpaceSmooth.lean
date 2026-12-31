/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/AffineSpaceSmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Affine space of dimension `n` is smooth of relative dimension `n`

## Main results

* `AlgebraicGeometry.smoothOfRelativeDimension_specMap_C`: the spectrum of a polynomial ring in `n`
  variables is smooth of relative dimension `n` over the spectrum of the coefficients.
* `AlgebraicGeometry.SmoothOfRelativeDimension.comp_relativeDimension_zero`: composition with a
  morphism smooth of relative dimension `0` does not change the relative dimension.

## References

* [Stacks Project, Definition 29.35.13 (Tag 02G2)](https://stacks.math.columbia.edu/tag/02G2)
* [Stacks Project, Lemma 37.47.1 (Tag 052E)](https://stacks.math.columbia.edu/tag/052E)
-/

@[expose] public section

open CategoryTheory MvPolynomial

universe u

namespace AlgebraicGeometry

/-- The projection from affine `n`-space over `Spec A` to `Spec A` is smooth of relative dimension
`n`. -/
theorem smoothOfRelativeDimension_specMap_C (A : Type u) [CommRing A] (n : ℕ) :
    SmoothOfRelativeDimension n
      (Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := Fin n) (R := A)))) := by
  rw [HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension n)]
  refine RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _ ?_
  change (algebraMap A (MvPolynomial (Fin n) A)).IsStandardSmoothOfRelativeDimension n
  rw [RingHom.isStandardSmoothOfRelativeDimension_algebraMap]
  infer_instance

/-- Postcomposing a morphism smooth of relative dimension `n` with one smooth of relative dimension
`0` keeps the relative dimension `n`. -/
theorem SmoothOfRelativeDimension.comp_relativeDimension_zero {X Y Z : Scheme.{u}} (n : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ Z) [SmoothOfRelativeDimension n f]
    [SmoothOfRelativeDimension 0 g] :
    SmoothOfRelativeDimension n (f ≫ g) :=
  inferInstanceAs (SmoothOfRelativeDimension (n + 0) (f ≫ g))

/-- Precomposing a morphism smooth of relative dimension `n` with an étale morphism — in particular
an open immersion — keeps the relative dimension `n`. -/
theorem SmoothOfRelativeDimension.etale_comp {X Y Z : Scheme.{u}} (n : ℕ)
    (f : X ⟶ Y) (g : Y ⟶ Z) [Etale f] [SmoothOfRelativeDimension n g] :
    SmoothOfRelativeDimension n (f ≫ g) := by
  have h : SmoothOfRelativeDimension (0 + n) (f ≫ g) := inferInstance
  rwa [zero_add] at h

end AlgebraicGeometry
