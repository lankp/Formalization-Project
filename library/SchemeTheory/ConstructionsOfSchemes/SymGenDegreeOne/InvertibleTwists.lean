/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymGenDegreeOne/Consumers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjDegreeOneTriv.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeTwistRigidity.Basic
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.GeneratedInDegreeOne
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistRigidity.Pointwise

/-!
# The twists on the projective bundle of a quasi-coherent sheaf

Let `E` be a quasi-coherent sheaf on a scheme `X`. The symmetric algebra of `E` is generated in
degree one. Hence the twisting sheaves on `ℙ(E) = Proj_X(Sym E)` are invertible.

## Main results

* `DCAG.SymGraded.twistData_isInvertible_schemeSheafGradedAlgebra`: every twist on `ℙ(E)` is
  invertible.

## References

* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01OB](https://stacks.math.columbia.edu/tag/01OB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists
open DCAG.AlgebraicGeometry.ProjRepresentsF1
open DCAG.AlgebraicGeometry.TwistMapsInvertible

namespace DCAG.SymGraded

universe u

variable {X : Scheme.{u}} (E : X.Modules) (hqc : IsQuasicoherentPieces E)

/-- The rings of sections of the symmetric algebra over affine opens are generated in degree one, as
an instance. -/
instance fact_isGeneratedInDegreeOne_schemeSheafGradedAlgebra [E.IsQuasicoherent] :
    Fact (∀ U : X.Opens, IsAffineOpen U →
      Algebra.adjoin ((schemeSheafGradedAlgebra E hqc).grading U 0)
        (((schemeSheafGradedAlgebra E hqc).grading U 1 :
          Set ((schemeSheafGradedAlgebra E hqc).sectionRing U))) = ⊤) :=
  ⟨isGeneratedInDegreeOne_schemeSheafGradedAlgebra E⟩

/-- Every twist on the projective bundle `ℙ(E)` of a quasi-coherent sheaf is invertible. -/
theorem twistData_isInvertible_schemeSheafGradedAlgebra [E.IsQuasicoherent]
    (D : TwistData (schemeSheafGradedAlgebra E hqc)) (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible
      (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.presheaf
      (relativeProj (schemeSheafGradedAlgebra E hqc)).scheme.ringCatSheaf.2
      (D.algebra.piece n) :=
  twistData_isInvertible D (isGeneratedInDegreeOne_schemeSheafGradedAlgebra E) n

end DCAG.SymGraded

end
