/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/Twist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceNoetherian.Basic
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwist
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorSheafificationComparison
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentFinitePresentation
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally

/-!
# Twisting on projective space commutes with base change

`AlgebraicGeometry.projectiveTwist n F d` is `F ⊗_{𝒪} π^* 𝒪(d)`, where `π` is the projection of
`ℙⁿ_R` to the integral model and `𝒪(d)` is the integral twisting sheaf. Both factors are stable
under a base change `R ⟶ S` of the coefficient ring: the first tautologically, and the second
because the projection to the integral model is unchanged by
`AlgebraicGeometry.projectiveSpaceOverMap_snd`. So twisting commutes with pulling back along
`AlgebraicGeometry.projectiveSpaceOverRingMap`.

This is the non-cohomological half of [Stacks, Tag 08A4]. Combining it with the fact that
cohomology is a functor gives `AlgebraicGeometry.isMRegular_pullback_iff_forall_isZero`, which
rewrites `m`-regularity of the pulled-back sheaf on `ℙⁿ_{K}` as a vanishing statement about the
*pullbacks of the twists of the original sheaf*. That is the form flat base change for cohomology
consumes, so it isolates exactly what 08A4 still owes.

## Main definitions

* `AlgebraicGeometry.projectiveSpaceAtUniverseTwistingSheaf`: the integral twisting sheaf
  `𝒪(d)` on the integral model of projective space, with the total-degree grading supplied.

## Implementation notes

**No `@[stacks 08A4]` attribute is attached anywhere in this file, and 08A4 is not proved here.**
What 08A4 asserts is that `F` is `m`-regular if and only if its pullback to `ℙⁿ_{K}` is, and the
source's proof is flat base change for cohomology, [Stacks, Tag 02KH] part (2), in the degrees
`1 ≤ i ≤ n`. The results here remove everything *else* from 08A4: after
`isMRegular_pullback_iff_forall_isZero` the two sides of the tag differ by exactly
`IsZero (Hⁱ(ℙⁿ_k, G)) ↔ IsZero (Hⁱ(ℙⁿ_{K}, f^* G))` at `G = F(m - i)` — which is supplied, in
every degree, by `AlgebraicGeometry.isZero_Hgroup_projectiveSpace_baseChange_iff`, and the tag
itself by `isMRegular_iff_fieldExtension`, both in `ProjectiveSpaceBaseChange/FieldExtension.lean`.

Three spelling facts make this cheap, and each is `rfl`:

* `DCAG.SheafOfModules.TensorSheafification.tensorSheaf X.presheaf X.ringCatSheaf.2 A B` is
  `(DCAG.RingedSpace.tensorSheaf X.toSheafedSpace).obj (A, B)`, so `projectiveTwist` — which is
  written in the first spelling — is a value of the bifunctor the [Stacks, Tag 01CD]
  comparison `DCAG.RingedSpace.comparisonBifunctorIso` is stated for. No bridge between tensor
  constructions is needed; `projectiveTwist_eq` records the identification.
* `Scheme.Modules.pullback f` is `DCAG.RingedSpace.pullbackFunctor f.toLRSHom.toShHom`, so that
  comparison applies to the scheme-level pullback directly.
* The underlying ringed space of a scheme `X` is `X.toSheafedSpace`, `RingedSpace` being
  `SheafedSpace CommRingCat`.

The one obstacle is the heartbeat budget, and no option is set for it: writing
`(DCAG.RingedSpace.comparisonBifunctorIso _).app _` and leaving the pair to unification exhausts
the default heartbeat budget at `whnf`, because the metavariable has to be solved against an
unfolding of `projectiveTwist`. Supplying the pair explicitly — the closed-pattern cure — makes
the same term elaborate at once, and the final isomorphism is then assembled after `rw` by
`projectiveTwist_eq` so that nothing has to unfold `projectiveTwist` at all.

## References

* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01YS](https://stacks.math.columbia.edu/tag/01YS)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 08A4](https://stacks.math.columbia.edu/tag/08A4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The integral twisting sheaf `𝒪(d)` on the integral model `ℙⁿ_ℤ` of projective space, for the
total-degree grading of the polynomial ring in `n + 1` variables over `ULift ℤ`. -/
public noncomputable abbrev projectiveSpaceAtUniverseTwistingSheaf (n : ℕ) (d : ℤ) :
    (projectiveSpaceAtUniverse.{u} n).Modules :=
  ProjectiveSpectrum.Proj.twistingSheaf
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) d

end AlgebraicGeometry

end
