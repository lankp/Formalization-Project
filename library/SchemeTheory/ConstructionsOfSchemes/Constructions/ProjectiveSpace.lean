/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Preliminaries.Tags.StacksAttribute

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

* `AlgebraicGeometry.projectiveSpaceAtUniverse`: its canonical universe copy.
* `AlgebraicGeometry.projectiveSpaceOver`: projective `n`-space over a scheme.
* `AlgebraicGeometry.projectiveSpaceOverRing`: projective `n`-space over a ring.

## Implementation notes

The grading is by total degree, with the variables indexed by `Fin (n + 1)`; the required
`GradedAlgebra` instance on `MvPolynomial.homogeneousSubmodule` is `MvPolynomial.gradedAlgebra`,
supplied locally at each use because it is not a global instance.

The comparison of integral models is built from `AlgebraicGeometry.Proj.map`, which needs the
irrelevant ideal of the target to be contained in the image of the irrelevant ideal of the
source; for a graded ring isomorphism that containment holds for both directions at once, which
is why it is proved once as a statement universally quantified over the coefficient rings.

`projectiveSpaceOver` and `projectiveSpaceOverRing` are abbreviations, so that the pullback API
applies to them directly; the structure morphism is recorded as a `CanonicallyOver` instance
rather than as a separate definition.

## References

* [Stacks Project, Tag 01NF](https://stacks.math.columbia.edu/tag/01NF)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- The integral model of projective space in the universe of the base scheme. -/
public noncomputable def projectiveSpaceAtUniverse (n : ℕ) : Scheme.{u} := by
  let : GradedAlgebra
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) :=
    MvPolynomial.gradedAlgebra
  exact AlgebraicGeometry.Proj
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ))

/-- Projective `n`-space over `S`, by base change from the integers. -/
@[stacks 01NF "projective space over a scheme"]
public noncomputable abbrev projectiveSpaceOver (n : ℕ) (S : Scheme.{u}) : Scheme.{u} :=
  pullback (terminal.from S) (terminal.from (projectiveSpaceAtUniverse.{u} n))

namespace projectiveSpaceOver

/-- The canonical structure morphism of projective space over `S`. -/
public noncomputable instance over (n : ℕ) (S : Scheme.{u}) :
    (projectiveSpaceOver n S).CanonicallyOver S where
  hom := pullback.fst _ _

/-- The projection to the integral model in the universe of `S`. -/
public noncomputable abbrev toIntegralAtUniverse (n : ℕ) (S : Scheme.{u}) :
    projectiveSpaceOver n S ⟶ projectiveSpaceAtUniverse.{u} n :=
  pullback.snd _ _

end projectiveSpaceOver

/-- Projective `n`-space over a commutative ring `R`. -/
@[stacks 01NF "projective space over a ring"]
public noncomputable abbrev projectiveSpaceOverRing (n : ℕ) (R : CommRingCat.{u}) : Scheme.{u} :=
  projectiveSpaceOver n (Spec R)

end AlgebraicGeometry
