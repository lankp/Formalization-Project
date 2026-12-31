/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PseudoCoherent/SingleApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.Shift
public import Mathlib.Algebra.Homology.SingleHomology
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The morphism from a single complex given by a map to the cycles

A morphism $c : A \to Z^p(L)$ in an abelian category determines a morphism of complexes
$A[-p] \to L$.

## Main definitions

* `CochainComplex.homFromSingleOfCycles`: that morphism.

## Main results

* `CochainComplex.epi_homologyMap_homFromSingleOfCycles`: it is an epimorphism on cohomology in
  degree `p` if $A \to H^p(L)$ is one.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CochainComplex

variable {C : Type*} [Category* C] [Abelian C] (L : CochainComplex C ℤ) (p : ℤ) {A : C}
  (c : A ⟶ L.cycles p)

/-- The morphism $A[-p] \to L$ determined by a morphism $A \to Z^p(L)$. -/
def homFromSingleOfCycles : (HomologicalComplex.single C (ComplexShape.up ℤ) p).obj A ⟶ L :=
  HomologicalComplex.mkHomFromSingle (c ≫ L.iCycles p) fun k hk ↦ by
    rw [Category.assoc, L.iCycles_d, comp_zero]

/-- The component of `homFromSingleOfCycles` in degree `p`. -/
theorem homFromSingleOfCycles_f :
    (homFromSingleOfCycles L p c).f p =
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) p A).hom ≫ c ≫ L.iCycles p :=
  HomologicalComplex.mkHomFromSingle_f _ _

/-- If the composite $A \to Z^p(L) \to H^p(L)$ is an epimorphism, then so is
$H^p(A[-p]) \to H^p(L)$. -/
theorem epi_homologyMap_homFromSingleOfCycles (hc : Epi (c ≫ L.homologyπ p)) :
    Epi (HomologicalComplex.homologyMap (homFromSingleOfCycles L p c) p) := by
  have h : (HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) p A).inv ≫
      HomologicalComplex.cyclesMap (homFromSingleOfCycles L p c) p = c := by
    simp [← cancel_mono (L.iCycles p), homFromSingleOfCycles_f]
  rw [← h, Category.assoc, ← HomologicalComplex.homologyπ_naturality, ← Category.assoc] at hc
  exact epi_of_epi ((HomologicalComplex.singleObjCyclesSelfIso (ComplexShape.up ℤ) p A).inv ≫
    HomologicalComplex.homologyπ _ p) _

end CochainComplex
