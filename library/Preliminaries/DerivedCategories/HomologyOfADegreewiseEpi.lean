/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomologyOfADegreewiseEpi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# The homology of a morphism of complexes that is an epimorphism in one degree

Let `φ : K ⟶ L` be a morphism of complexes in an abelian category and let `i` be a degree.

## Main results

* `HomologicalComplex.epi_cyclesMap_of_epi_f`, `HomologicalComplex.epi_homologyMap_of_epi_f`: if `φ`
  is an epimorphism in degree `i` and a monomorphism in the next degree, then it is an epimorphism
  on cycles and on homology in degree `i`.
* `HomologicalComplex.isIso_homologyMap_of_epi_f`: if moreover `φ` is an isomorphism in degree `i`
  and an epimorphism in the degree before, then it is an isomorphism on homology in degree `i`.
-/

@[expose] public noncomputable section

open CategoryTheory Category CategoryTheory.Limits

namespace HomologicalComplex

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex C c}

/-- If `φ` is an epimorphism in degree `i` and a monomorphism in the next degree, then it is an
epimorphism on cycles in degree `i`. -/
theorem epi_cyclesMap_of_epi_f (φ : K ⟶ L) (i : ι)
    (h₂ : Epi (φ.f i)) (h₃ : Mono (φ.f (c.next i))) :
    Epi (cyclesMap φ i) := by
  have := h₂
  have := h₃
  have hfst : pullback.fst (φ.f i) (L.iCycles i) ≫ K.d i (c.next i) = 0 := by
    rw [← cancel_mono (φ.f (c.next i)), Category.assoc, zero_comp, ← φ.comm i (c.next i),
      ← Category.assoc, pullback.condition, Category.assoc, L.iCycles_d, comp_zero]
  set h : pullback (φ.f i) (L.iCycles i) ⟶ K.cycles i :=
    K.liftCycles (pullback.fst (φ.f i) (L.iCycles i)) (c.next i) rfl hfst with hh
  have key : h ≫ cyclesMap φ i = pullback.snd (φ.f i) (L.iCycles i) := by
    rw [← cancel_mono (L.iCycles i), Category.assoc, cyclesMap_i, hh, ← Category.assoc,
      liftCycles_i, pullback.condition]
  have : Epi (h ≫ cyclesMap φ i) := by
    rw [key]
    exact Abelian.epi_pullback_of_epi_f _ _
  exact epi_of_epi h (cyclesMap φ i)

/-- If `φ` is an epimorphism in degree `i` and a monomorphism in the next degree, then it is an
epimorphism on homology in degree `i`. -/
theorem epi_homologyMap_of_epi_f (φ : K ⟶ L) (i : ι)
    (h₂ : Epi (φ.f i)) (h₃ : Mono (φ.f (c.next i))) :
    Epi (homologyMap φ i) :=
  ShortComplex.epi_homologyMap_of_epi_cyclesMap' ((shortComplexFunctor C c i).map φ)
    (epi_cyclesMap_of_epi_f φ i h₂ h₃)

/-- If `φ` is an epimorphism in the degree before `i`, an isomorphism in degree `i` and a
monomorphism in the next degree, then it is an isomorphism on homology in degree `i`. -/
theorem isIso_homologyMap_of_epi_f (φ : K ⟶ L) (i : ι)
    (h₁ : Epi (φ.f (c.prev i))) (h₂ : IsIso (φ.f i)) (h₃ : Mono (φ.f (c.next i))) :
    IsIso (homologyMap φ i) := by
  have : IsIso ((shortComplexFunctor C c i).map φ).τ₂ := h₂
  have : Mono ((shortComplexFunctor C c i).map φ).τ₃ := h₃
  exact ShortComplex.isIso_homologyMap_of_isIso_cyclesMap_of_epi
    (φ := (shortComplexFunctor C c i).map φ)
    (ShortComplex.isIso_cyclesMap_of_isIso_of_mono _) h₁

end HomologicalComplex

end
