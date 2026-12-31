/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/SingleMapNonzero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Morphisms from an object in one degree given by a cycle

Let `H` be a complex in an abelian category and `f : A ⟶ Z^p(H)`. It gives a morphism of complexes
`A[-p] ⟶ H`.

## Main results

* `HomologicalComplex.derivedMap_mkHomFromSingle_ne_zero`: if the composition `A ⟶ Z^p(H) ⟶ H^p(H)`
  is not zero, then `A[-p] ⟶ H` is not zero in the derived category.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

variable {C : Type*} [Category C] [Abelian C] (H : CochainComplex C ℤ) (p : ℤ) {A : C}

/-- If the composition `A ⟶ Z^p(H) ⟶ H^p(H)` is not zero, then the morphism `A[-p] ⟶ H` that it
gives is not zero on `H^p`. -/
theorem homologyMap_mkHomFromSingle_ne_zero
    (f : A ⟶ H.cycles p) (hf : f ≫ H.homologyπ p ≠ 0) :
    homologyMap (mkHomFromSingle (f ≫ H.iCycles p) (fun k _ ↦ by simp)) p ≠ 0 := by
  let φ := mkHomFromSingle (f ≫ H.iCycles p) (fun k _ ↦ by simp)
  have hcycles : (singleObjCyclesSelfIso (ComplexShape.up ℤ) p A).inv ≫
      cyclesMap φ p = f := by
    apply (cancel_mono (H.iCycles p)).mp
    simp [φ]
  intro h
  apply hf
  rw [← hcycles, Category.assoc, ← homologyπ_naturality, h, comp_zero, comp_zero]

/-- If the composition `A ⟶ Z^p(H) ⟶ H^p(H)` is not zero, then the morphism `A[-p] ⟶ H` that it
gives is not zero in the derived category. -/
theorem derivedMap_mkHomFromSingle_ne_zero [HasDerivedCategory C]
    (f : A ⟶ H.cycles p) (hf : f ≫ H.homologyπ p ≠ 0) :
    DerivedCategory.Q.map (mkHomFromSingle (f ≫ H.iCycles p) (fun k _ ↦ by simp)) ≠ 0 := by
  intro h
  apply homologyMap_mkHomFromSingle_ne_zero H p f hf
  have hn := (DerivedCategory.homologyFunctorFactors C p).hom.naturality
    (mkHomFromSingle (f ≫ H.iCycles p) (fun k _ ↦ by simp))
  dsimp at hn
  rw [h, Functor.map_zero, zero_comp] at hn
  have hb := zero_of_epi_comp
    ((DerivedCategory.homologyFunctorFactors C p).hom.app
      ((HomologicalComplex.single C (ComplexShape.up ℤ) p).obj A)) hn.symm
  rwa [HomologicalComplex.homologyFunctor_map] at hb

end HomologicalComplex

end
