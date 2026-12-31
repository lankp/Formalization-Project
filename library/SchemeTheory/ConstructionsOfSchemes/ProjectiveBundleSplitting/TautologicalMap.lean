/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveBundleSplitting/TautologicalMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.ProjectiveBundleTwists

/-!
# The tautological quotient on a projective bundle

Let `ℰ` be a quasi-coherent sheaf on a scheme `X` and `π : ℙ(ℰ) ⟶ X` its projective bundle.

## Main definitions

* `DCAG.ProjectiveBundleSplitting.tautologicalTwistMap`: the map `π^* Symⁿ ℰ ⟶ 𝒪(n)`.
* `DCAG.ProjectiveBundleSplitting.tautologicalTwist`: the sheaf `𝒪(1)`.
* `DCAG.ProjectiveBundleSplitting.tautologicalMap`: the map `π^*ℰ ⟶ 𝒪(1)`.

## Main results

* `DCAG.ProjectiveBundleSplitting.isInvertible_tautologicalTwist`: the sheaf `𝒪(1)` is invertible.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.SymGraded

universe u

namespace DCAG.ProjectiveBundleSplitting

variable {X : Scheme.{u}} (E : X.Modules) (hqc : IsQuasicoherentPieces E)

/-- The map `π^* Symⁿ ℰ ⟶ 𝒪(n)` on `ℙ(ℰ)`, adjoint to `Symⁿ ℰ ⟶ π_* 𝒪(n)`. -/
def tautologicalTwistMap (n : ℕ) :
    (Scheme.Modules.pullback (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase).obj
        ((schemeSheafGradedAlgebra E hqc).piece (n : ℤ)) ⟶
      (projectiveBundleTwistData E hqc).algebra.piece (n : ℤ) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction
    (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase).homEquiv _ _).symm
      ((projectiveBundleTwistData E hqc).ψ n)

/-- The sheaf `𝒪(1)` on `ℙ(ℰ)`. -/
def tautologicalTwist : (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.Modules :=
  (projectiveBundleTwistData E hqc).algebra.piece 1

/-- The map `π^*ℰ ⟶ 𝒪(1)` on `ℙ(ℰ)`. -/
def tautologicalMap :
    (Scheme.Modules.pullback (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase).obj E ⟶
      tautologicalTwist E hqc :=
  (Scheme.Modules.pullback (relativeProj (schemeSheafGradedAlgebra E hqc)).toBase).map
      (Scheme.Modules.symmetricAlgebraGen X E) ≫ tautologicalTwistMap E hqc 1

/-- The sheaf `𝒪(1)` on `ℙ(ℰ)` is invertible. -/
theorem isInvertible_tautologicalTwist [E.IsQuasicoherent] :
    DCAG.SheafOfModules.IsInvertible
      (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.presheaf
      (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.ringCatSheaf.2
      (tautologicalTwist E hqc) :=
  isInvertible_projectiveBundleTwist E hqc 1

end DCAG.ProjectiveBundleSplitting

end
