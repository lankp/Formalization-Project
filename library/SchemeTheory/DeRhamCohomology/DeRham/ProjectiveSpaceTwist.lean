/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DeRham/ProjectiveSpaceZeroHodge.lean
StacksFrontier/AlgebraicGeometry/DeRham/ProjectiveSpaceDeRhamClassPow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Categories.Abelian.InjectiveResolutionLift
public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.AbelianBaseChangeMap
public import Preliminaries.SheavesOfModules.ProjTwistFunctor.Basic
public import Preliminaries.SheavesOnSpaces.Sheaf.AbelianSheavesInLargerUniverses
public import SchemeTheory.ConstructionsOfSchemes.CommonDegreeTwist.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistRank.Basic
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FreeOnAffineOpen
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback

/-!
# The twisting sheaf of projective space

Let `A` be a commutative ring. The sheaf `𝒪(1)` on `ℙⁿ_A = Proj A[T₀, …, Tₙ]` is invertible for
every `n ≥ 0`.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjectiveSpaceHodge.projectiveSpace`: `ℙⁿ_A = Proj A[T₀, …, Tₙ]`, for
  every `n ≥ 0`.
* `DCAG.ProjectiveBundleDeRham.projectiveTwistOne`: `𝒪(1)` on `ℙⁿ_A`, as a module on the scheme.

## Main results

* `DCAG.AlgebraicGeometry.ProjectiveSpaceHodge.isInvertible_projectiveTwistingSheafOne`: `𝒪(1)` is
  an invertible sheaf on `ℙⁿ_A`, for every `n ≥ 0` [Stacks, Tag 01MT].
* `DCAG.ProjectiveBundleDeRham.isInvertible_projectiveTwistOne`: `𝒪(1)` is invertible on `ℙⁿ_A`, in
  the form in which Picard classes are formed.

## References

* [Stacks Project, Tag 01MT](https://stacks.math.columbia.edu/tag/01MT)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHodge

open DCAG.AlgebraicGeometry.ProjPolyChart

variable (A : Type u) [CommRing A] (n : ℕ)

section Setting

/-- `ℙⁿ_A = Proj A[T₀, …, Tₙ]`, for every `n ≥ 0`. -/
abbrev projectiveSpace : Scheme.{u} := AlgebraicGeometry.Proj (polyGrading A n)

end Setting

section ChernClass

/-- `𝒪(1)` is an invertible sheaf on `ℙⁿ_A`, for every `n ≥ 0` [Stacks, Tag 01MT]. -/
theorem isInvertible_projectiveTwistingSheafOne :
    DCAG.SheafOfModules.IsInvertible (projectiveSpace A n).toRingedSpace.presheaf
      (DCAG.RingedSpace.structureIsSheaf (projectiveSpace A n).toRingedSpace)
      (ProjectiveSpectrum.Proj.twistingSheaf (polyGrading A n) 1) :=
  DCAG.AlgebraicGeometry.ProjTwistDegreeOneCover.isInvertible_twistingSheaf
    (polyGrading A n) (DCAG.AlgebraicGeometry.ProjTwistRank.degreeOneCover_polyGrading A n) 1

end ChernClass

end DCAG.AlgebraicGeometry.ProjectiveSpaceHodge

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveBundleDeRham

section ProjectiveSpace

open DCAG.AlgebraicGeometry.ProjPolyChart
variable (A : Type u) [CommRing A] (n : ℕ)

/-- `𝒪(1)` on `ℙⁿ_A`, as a module on the scheme. -/
abbrev projectiveTwistOne : (AlgebraicGeometry.Proj (polyGrading A n)).Modules :=
  ProjectiveSpectrum.Proj.twistingSheaf (polyGrading A n) 1

/-- `𝒪(1)` is invertible on `ℙⁿ_A`, in the form in which Picard classes are formed. -/
theorem isInvertible_projectiveTwistOne :
    DCAG.SheafOfModules.IsInvertible
      (AlgebraicGeometry.Proj (polyGrading A n)).presheaf
      (AlgebraicGeometry.Proj (polyGrading A n)).ringCatSheaf.2 (projectiveTwistOne A n) :=
  DCAG.AlgebraicGeometry.ProjectiveSpaceHodge.isInvertible_projectiveTwistingSheafOne A n

end ProjectiveSpace

end DCAG.ProjectiveBundleDeRham
