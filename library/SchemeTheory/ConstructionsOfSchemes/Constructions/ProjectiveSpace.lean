/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective space

Projective `n`-space over the integers is `Proj ℤ[T₀, …, Tₙ]` for the grading by total degree.
Projective `n`-space over a scheme `S`, or over a commutative ring `R`, is its base change from
the integers: the terminal scheme is `Spec ℤ`, so a pullback over the terminal object expresses
exactly that base change, and the structure morphism of `ℙⁿ_S` is the first projection.

A base scheme in universe `u` forces its integral model into universe `u` as well, so the
coefficient ring of the model used for the base change is the canonical universe copy
`ULift.{u} ℤ`. At universe zero that model is canonically identified with the literal
`Proj ℤ[T₀, …, Tₙ]` by `projectiveSpaceIntegralIso`, which is `Proj` applied to the graded ring
isomorphism induced by `ULift.ringEquiv`.

## Main definitions

* `AlgebraicGeometry.projectiveSpaceAtUniverse`: The integral model of projective space in the
  universe of the base scheme.
* `AlgebraicGeometry.projectiveSpaceOver`: Projective `n`-space over `S`, by base change from the
  integers.
* `AlgebraicGeometry.projectiveSpaceOverRing`: Projective `n`-space over a commutative ring `R`.

## References

* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The integral model of projective space in the universe of the base scheme. -/
noncomputable def projectiveSpaceAtUniverse (n : ℕ) : Scheme.{u} := by
  let : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  exact AlgebraicGeometry.Proj
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))

/-- Projective `n`-space over `S`, by base change from the integers. -/
@[stacks 01NF "projective space over a scheme"]
noncomputable abbrev projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n))

namespace projectiveSpaceOver

/-- The canonical structure morphism of projective space over `S`. -/
noncomputable instance over (n : ℕ) (S : Scheme.{u}) :
    (projectiveSpaceOver n S).CanonicallyOver S where
  hom := pullback.fst _ _

/-- The projection to the integral model in the universe of `S`. -/
noncomputable abbrev toIntegralAtUniverse (n : ℕ) (S : Scheme.{u}) :
    projectiveSpaceOver n S ⟶ projectiveSpaceAtUniverse.{u} n :=
  pullback.snd _ _

end projectiveSpaceOver

/-- Projective `n`-space over a commutative ring `R`. -/
@[stacks 01NF "projective space over a ring"]
noncomputable abbrev projectiveSpaceOverRing (n : ℕ) (R : CommRingCat.{u}) : Scheme.{u} :=
  projectiveSpaceOver n (Spec R)

end AlgebraicGeometry
