/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/BoundedWindows.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Tactic.Ring
public import Preliminaries.DerivedCategories.ExactFunctorBoundedOperations

/-!
# Shifts in a bounded interval and the closure operations

For a property `E` of objects of a pretriangulated category let `E[c, d]` be the union of the shifts
`E⟦-i⟧` with `c ≤ i ≤ d`. Let `smd`, `add` and `⋆ n` be the closures under direct summands, finite
direct sums and `n` extensions.

## Main results

* `DCAG.TriangulatedGenerators.retractClosure_extensionProductIter_biSup_shift_retractClosure_le`:
  the inclusion `smd(add(smd(add(E[c, d]))[c', d'])^{⋆ n}) ⊆ smd(add(E[c + c', d + d'])^{⋆ n})`.

## References

* [Stacks Project, Tag 0FX2](https://stacks.math.columbia.edu/tag/0FX2)
* [Stacks Project, Tag 0FX4](https://stacks.math.columbia.edu/tag/0FX4)
* [Stacks Project, Tag 0FX9](https://stacks.math.columbia.edu/tag/0FX9)
* [Stacks Project, Tag 0FZ7](https://stacks.math.columbia.edu/tag/0FZ7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace DCAG.TriangulatedGenerators

section BoundedWindows

variable {C : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The shifts of a property stable under retracts are stable under retracts. -/
private lemma isStableUnderRetracts_shift (R : ObjectProperty C) [R.IsStableUnderRetracts]
    (j : ℤ) : (R.shift j).IsStableUnderRetracts where
  of_retract h hY := R.prop_of_retract (h.map (shiftFunctor C j)) hY

/-- The shifts of a property closed under isomorphisms and binary products are closed under binary
products. -/
private lemma isClosedUnderBinaryProducts_shift (R : ObjectProperty C)
    [R.IsClosedUnderBinaryProducts] [R.IsClosedUnderIsomorphisms] (j : ℤ) :
    (R.shift j).IsClosedUnderBinaryProducts := by
  refine isClosedUnderBinaryProducts_of_prop_prod _ ?_
  intro A B hA hB
  exact R.prop_of_iso (PreservesLimitPair.iso (shiftFunctor C j) A B).symm
    (R.prop_prod _ _ hA hB)

/-- If `Y⟦j⟧` lies in `smd(add(E[c, d]))` with `c' ≤ j ≤ d'`, then `Y` lies in
`smd(add(E[c + c', d + d']))`. -/
private lemma shift_le_retractClosure_binaryProductsClosure (E : ObjectProperty C)
    (c d c' d' j : ℤ) (hj : j ∈ Set.Icc c' d') :
    (((⨆ i ∈ Set.Icc c d, E.isoClosure.shift i).binaryProductsClosure).retractClosure).shift j ≤
      (⨆ i ∈ Set.Icc (c + c') (d + d'),
        E.isoClosure.shift i).binaryProductsClosure.retractClosure := by
  have hprod := isClosedUnderBinaryProducts_retractClosure
    (⨆ i ∈ Set.Icc (c + c') (d + d'), E.isoClosure.shift i).binaryProductsClosure
  have h1 := isStableUnderRetracts_shift
    ((⨆ i ∈ Set.Icc (c + c') (d + d'),
      E.isoClosure.shift i).binaryProductsClosure.retractClosure) (-j)
  have h2 := isClosedUnderBinaryProducts_shift
    ((⨆ i ∈ Set.Icc (c + c') (d + d'),
      E.isoClosure.shift i).binaryProductsClosure.retractClosure) (-j)
  have key : ((⨆ i ∈ Set.Icc c d, E.isoClosure.shift i).binaryProductsClosure).retractClosure ≤
      ((⨆ i ∈ Set.Icc (c + c') (d + d'),
        E.isoClosure.shift i).binaryProductsClosure.retractClosure).shift (-j) := by
    rw [retractClosure_le_iff]
    refine limitsClosure_le (iSup₂_le fun i hi Z hZ ↦ ?_)
    have heq : (E.isoClosure.shift (i + j)).shift (-j) = E.isoClosure.shift i :=
      E.isoClosure.shift_shift (-j) (i + j) i (by ring)
    have hmem : ((E.isoClosure.shift (i + j)).shift (-j)) Z := by rw [heq]; exact hZ
    simp only [Set.mem_Icc] at hi hj
    exact le_retractClosure _ _ (le_limitsClosure _ _ _
      ((prop_iSup_iff _ _).2 ⟨i + j, (prop_iSup_iff _ _).2
        ⟨Set.mem_Icc.2 ⟨by lia, by lia⟩, hmem⟩⟩))
  intro Y hY
  exact ObjectProperty.prop_of_iso _ (shiftShiftNeg Y j) (key _ hY)

/-- If `P` lies in `smd(add(Q))`, then `smd(add(P)^{⋆ n})` lies in `smd(add(Q)^{⋆ n})`. -/
private lemma retractClosure_extensionProductIter_le_of_le_retractClosure {P Q : ObjectProperty C}
    (h : P ≤ Q.binaryProductsClosure.retractClosure) (n : ℕ) :
    (P.binaryProductsClosure.extensionProductIter n).retractClosure ≤
      (Q.binaryProductsClosure.extensionProductIter n).retractClosure := by
  have := isClosedUnderBinaryProducts_retractClosure Q.binaryProductsClosure
  refine (monotone_retractClosure (monotone_extensionProductIter
    (limitsClosure_le h) n)).trans ?_
  rw [retractClosure_extensionProductIter_retractClosure]

/-- A direct summand of an `n`-fold extension of finite direct sums of shifts, by the interval
`[c', d']`, of objects of `smd(add(E[c, d]))` is a direct summand of an `n`-fold extension of finite
direct sums of objects of `E[c + c', d + d']`: `smd(add(smd(add(E[c, d]))[c', d'])^{⋆ n}) ⊆
smd(add(E[c + c', d + d'])^{⋆ n})`. -/
theorem retractClosure_extensionProductIter_biSup_shift_retractClosure_le (E : ObjectProperty C)
    (c d c' d' : ℤ) (n : ℕ) :
    ((⨆ j ∈ Set.Icc c' d',
        ((⨆ i ∈ Set.Icc c d,
          E.isoClosure.shift i).binaryProductsClosure).retractClosure.isoClosure.shift j
      ).binaryProductsClosure.extensionProductIter n).retractClosure ≤
      ((⨆ i ∈ Set.Icc (c + c') (d + d'),
        E.isoClosure.shift i).binaryProductsClosure.extensionProductIter n).retractClosure := by
  refine retractClosure_extensionProductIter_le_of_le_retractClosure (iSup₂_le fun j hj ↦ ?_) n
  rw [ObjectProperty.isoClosure_eq_self]
  exact shift_le_retractClosure_binaryProductsClosure E c d c' d' j hj

end BoundedWindows

end DCAG.TriangulatedGenerators

end
