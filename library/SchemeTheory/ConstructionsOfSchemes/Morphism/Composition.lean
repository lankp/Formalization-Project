/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphism/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.Hom

/-!
# Composition of homomorphisms of graded algebras

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom.comp`: the composite of two
  homomorphisms.

## References

* [Stacks Project, Tag 07ZH](https://stacks.math.columbia.edu/tag/07ZH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom

variable {S : Scheme.{u}} {A B C : SheafGradedAlgebra S}

/-- The composite of two homomorphisms of graded algebras on `S`. -/
def comp (ψ : SheafGradedAlgebraHom B C) (φ : SheafGradedAlgebraHom A B) :
    SheafGradedAlgebraHom A C where
  app n := φ.app n ≫ ψ.app n
  app_mul i j U a b := by
    change (ψ.app (i + j)).app U ((φ.app (i + j)).app U ((A.mul i j).app U a b)) =
      (C.mul i j).app U ((ψ.app i).app U ((φ.app i).app U a))
        ((ψ.app j).app U ((φ.app j).app U b))
    rw [φ.app_mul i j U a b, ψ.app_mul i j U ((φ.app i).app U a) ((φ.app j).app U b)]
  app_one U := by
    change (ψ.app 0).app U ((φ.app 0).app U (A.one U)) = C.one U
    rw [φ.app_one U, ψ.app_one U]

end DCAG.AlgebraicGeometry.RelativeProjMapDomain.SheafGradedAlgebraHom
