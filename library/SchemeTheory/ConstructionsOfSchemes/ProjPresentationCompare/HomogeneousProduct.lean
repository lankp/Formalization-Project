/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjPresentationCompare/HomogeneousProduct.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.ConstructionsOfSchemes.SymmetricFree.Presentation

/-!
# Homogeneous products in the two graded rings of sections

The graded ring `⨁ 𝒜ₙ(U)` of sections of a graded algebra is formed by
`DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra` and by
`DCAG.RelativeProj.Situation`.  In both, products of homogeneous sections and the unit are those of
the algebra.

## Main definitions

* `DCAG.SymGraded.symSituation`: the relative `Proj` situation of `Sym(E)` with base `X`.
* `DCAG.SymGraded.situationSheafGradedAlgebra`: its graded algebra, as a `SheafGradedAlgebra`.

## Implementation notes

`symSituation` is reducible, so that its base is `X` for instance search.

## References

* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-- The product of two homogeneous sections in `A.sectionRing U` is their product in the algebra. -/
theorem of_mul_of {i j : ℕ} (a : A.sectionPieces U i) (b : A.sectionPieces U j) :
    DirectSum.of (A.sectionPieces U) i a * DirectSum.of (A.sectionPieces U) j b =
      DirectSum.of (A.sectionPieces U) (i + j) ((A.mul (i : ℤ) (j : ℤ)).app U a b) :=
  DirectSum.of_mul_of a b

/-- The unit of `A.sectionRing U` is that of the algebra, in degree zero. -/
theorem one_eq : (1 : A.sectionRing U) = DirectSum.of (A.sectionPieces U) 0 (A.one U) :=
  DirectSum.one_def _

end DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u}) (U : s.base.Opens)

/-- The product of two homogeneous sections in `s.sectionRing U` is their product in the algebra. -/
theorem of_mul_of (i j : ℕ) (a : s.sectionPieces U i) (b : s.sectionPieces U j) :
    DirectSum.of (s.sectionPieces U) i a * DirectSum.of (s.sectionPieces U) j b =
      DirectSum.of (s.sectionPieces U) (i + j)
        ((s.algebra.mul (i : ℤ) (j : ℤ)).app (op U) a b) :=
  (DirectSum.of_mul_of a b).trans
    (congrArg (DirectSum.of (s.sectionPieces U) (i + j))
      (eq_of_heq ((sectionRingStructure s).mul_homogeneous U i j a b)))

/-- The unit of `s.sectionRing U` is that of the algebra, in degree zero. -/
theorem one_eq :
    (1 : s.sectionRing U) = DirectSum.of (s.sectionPieces U) 0 (s.algebra.one.eval (op U)) :=
  (DirectSum.one_def _).trans
    (congrArg (DirectSum.of (s.sectionPieces U) 0)
      ((sectionRingStructure s).one_homogeneous U))

end DCAG.RelativeProj.Situation

namespace DCAG.SymGraded

variable {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent] (hqc : IsQuasicoherentPieces E)

/-- The relative `Proj` situation of the symmetric algebra of `E`, with base `X`. -/
@[reducible] def symSituation : DCAG.RelativeProj.Situation.{u} where
  base := X
  algebra := (DCAG.RelativeProj.symmetricSituationOfQuasicoherent X E).algebra
  mul_comm := (DCAG.RelativeProj.symmetricSituationOfQuasicoherent X E).mul_comm
  negative_isZero := (DCAG.RelativeProj.symmetricSituationOfQuasicoherent X E).negative_isZero
  isQuasicoherent := (DCAG.RelativeProj.symmetricSituationOfQuasicoherent X E).isQuasicoherent

/-- The symmetric algebra of `E`, as a `SheafGradedAlgebra` on `X`. -/
def situationSheafGradedAlgebra :
    DCAG.AlgebraicGeometry.RelativeProjBridge.SheafGradedAlgebra X :=
  DCAG.AlgebraicGeometry.SheafSymmetricAlgebra.toSheafGradedAlgebra (symSituation E).algebra
    (isCommutative_symmetricAlgebra E) (vanishesInNegativeDegrees_symmetricAlgebra E) hqc

end DCAG.SymGraded
