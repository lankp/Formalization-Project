/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymGenDegreeOne/ProjectiveBundleTwists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.InvertibleTwists
public import SchemeTheory.Divisors.RelativeProjFlat.Basic

/-!
# The twists on a projective bundle

Let `ℰ` be a quasi-coherent sheaf on a scheme `X` and `ℙ(ℰ) = Proj_X(Sym ℰ)`.

## Main definitions

* `DCAG.SymGraded.projectiveBundleTwistData`: the sheaves `𝒪(n)` on `ℙ(ℰ)`, with their
  multiplication and the maps `Symⁿ ℰ ⟶ π_* 𝒪(n)`.

## Main results

* `DCAG.SymGraded.isInvertible_projectiveBundleTwist`: the sheaves `𝒪(n)` are invertible.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.SymGraded

universe u

variable {X : Scheme.{u}} (E : X.Modules) (hqc : IsQuasicoherentPieces E)

/-- The sheaves `𝒪(n)` on the projective bundle `ℙ(ℰ)`, with their multiplication and the maps from
the symmetric powers of `ℰ`. -/
def projectiveBundleTwistData : TwistData (schemeSheafGradedAlgebra E hqc) :=
  DCAG.AlgebraicGeometry.GluedTwistAlgebra.twistDataOfGradedAlgebra
    (schemeSheafGradedAlgebra E hqc)

/-- The sheaves `𝒪(n)` on the projective bundle of a quasi-coherent sheaf are invertible. -/
theorem isInvertible_projectiveBundleTwist [E.IsQuasicoherent] (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible
      (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.presheaf
      (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.ringCatSheaf.2
      ((projectiveBundleTwistData E hqc).algebra.piece n) :=
  twistData_isInvertible_schemeSheafGradedAlgebra E hqc (projectiveBundleTwistData E hqc) n

end DCAG.SymGraded

end
