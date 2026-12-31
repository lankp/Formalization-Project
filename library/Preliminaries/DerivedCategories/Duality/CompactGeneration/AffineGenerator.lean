/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/AffineGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Defs

/-!
# The Koszul complex of the empty sequence

## Main definitions

* `DCAG.Duality.Affine.seqComplexEmptyIso`: the Koszul complex of the empty sequence in `A` is `A`
  in degree `0`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace DCAG.Duality.Affine

variable {A : Type u} [CommRing A]

/-- The Koszul complex of the empty sequence in `A` is `A` in degree `0`. -/
def seqComplexEmptyIso (f : Fin 0 → A) :
    Koszul.seqComplex f ≅
      (HomologicalComplex.single (ModuleCat.{u} A) (ComplexShape.down ℕ) 0).obj
        (ModuleCat.of A A) := by
  refine HomologicalComplex.Hom.isoOfComponents (fun n ↦ ?_) ?_
  · by_cases hn : n = 0
    · subst hn
      exact (exteriorPower.zeroEquiv A (Fin 0 → A)).toModuleIso ≪≫
        (HomologicalComplex.singleObjXSelf _ _ _).symm
    · exact (Koszul.seqComplex_isZero_of_lt f n (by lia)).iso
        (HomologicalComplex.isZero_single_obj_X _ _ _ _ hn)
  · intro i j hij
    exact (Koszul.seqComplex_isZero_of_lt f i (by change j + 1 = i at hij; lia)).eq_of_src _ _

end DCAG.Duality.Affine

end
