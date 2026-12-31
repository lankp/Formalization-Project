/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ExactFunctorBoundedOperations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Generators
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Preliminaries.Tags.StacksAttribute

/-!
# Exact functors and the subcategories generated in boundedly many steps

For a property `P` of objects of a pretriangulated category let `P[c, d]` be the union of the shifts
`P⟦-i⟧` with `c ≤ i ≤ d`. Let `smd`, `add` and `⋆ n` be the closures under direct summands, finite
direct sums and `n` extensions.

## Main results

* `DCAG.TriangulatedGenerators.retractClosure_extensionProductIter_biSup_shift_inverseImage_of_le`:
  an exact functor that maps `P` to `Q` maps `smd(add(P[c, d])^{⋆ n})` to `smd(add(Q[c, d])^{⋆ n})`.

## References

* [Stacks Project, Tag 0FX4](https://stacks.math.columbia.edu/tag/0FX4)
* [Stacks Project, Tag 0FX5](https://stacks.math.columbia.edu/tag/0FX5)
* [Stacks Project, Tag 0FX9](https://stacks.math.columbia.edu/tag/0FX9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

namespace DCAG.TriangulatedGenerators

/-! ### Transfer of the closure operations along a functor -/

section Shifts

variable {C D : Type*} [Category C] [Category D] [HasShift C ℤ] [HasShift D ℤ]
  (F : C ⥤ D) [F.CommShift ℤ]

/-- A functor that commutes with the shifts and maps `P` to `Q` maps `P[c, d]` to `Q[c, d]`. -/
private lemma biSup_shift_isoClosure_inverseImage_of_le {P : ObjectProperty C}
    {Q : ObjectProperty D} (h : ∀ ⦃X : C⦄, P X → Q (F.obj X)) (c d : ℤ) :
    (⨆ i ∈ Set.Icc c d, P.isoClosure.shift i) ≤
      (⨆ i ∈ Set.Icc c d, Q.isoClosure.shift i).inverseImage F := by
  refine iSup₂_le fun i hi X hX ↦ ?_
  obtain ⟨Y, hY, ⟨e⟩⟩ := hX
  simp only [prop_inverseImage_iff, prop_iSup_iff]
  exact ⟨i, hi, F.obj Y, h hY, ⟨((F.commShiftIso i).app X).symm ≪≫ F.mapIso e⟩⟩

end Shifts

section Transfer

variable {C D : Type*} [Category C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

variable (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

/-- An exact functor that maps `A₁` to `B₁` and `A₂` to `B₂` maps the extensions of objects of `A₂`
by objects of `A₁` to those of `B₂` by `B₁`. -/
private lemma extensionProduct_inverseImage_of_le {A₁ A₂ : ObjectProperty C}
    {B₁ B₂ : ObjectProperty D} (h₁ : A₁ ≤ B₁.inverseImage F) (h₂ : A₂ ≤ B₂.inverseImage F) :
    extensionProduct A₁ A₂ ≤ (extensionProduct B₁ B₂).inverseImage F := by
  rintro X ⟨Y, Z, f, g, w, hT, hY, hZ⟩
  exact ⟨F.obj Y, F.obj Z, F.map f, F.map g, _, F.map_distinguished _ hT, h₁ _ hY, h₂ _ hZ⟩

/-- An exact functor that maps `A` to `B` maps the `n`-fold extensions of objects of `A` to those of
`B`. -/
private lemma extensionProductIter_inverseImage_of_le {A : ObjectProperty C}
    {B : ObjectProperty D} (h : A ≤ B.inverseImage F) (n : ℕ) :
    A.extensionProductIter n ≤ (B.extensionProductIter n).inverseImage F := by
  induction n with
  | zero => simpa using h
  | succ n ih =>
    simp only [extensionProductIter_succ]
    exact extensionProduct_inverseImage_of_le F h ih

/-- Let `F` be an exact functor that maps the objects of `P` to objects of `Q`. Then `F` maps
`smd(add(P[c, d])^{⋆ n})` to `smd(add(Q[c, d])^{⋆ n})`, with the same interval and the same number
of extensions. -/
@[stacks 0FX5 "The composite `F(smd(add(𝒜[c, d])^{⋆ n})) ⊂ smd(add(F(𝒜)[c, d])^{⋆ n})`."]
theorem retractClosure_extensionProductIter_biSup_shift_inverseImage_of_le
    {P : ObjectProperty C} {Q : ObjectProperty D} (h : ∀ ⦃X : C⦄, P X → Q (F.obj X))
    (c d : ℤ) (n : ℕ) :
    ((⨆ i ∈ Set.Icc c d, P.isoClosure.shift i).binaryProductsClosure.extensionProductIter n
      ).retractClosure ≤
      ((((⨆ i ∈ Set.Icc c d, Q.isoClosure.shift i).binaryProductsClosure.extensionProductIter n
        ).retractClosure).inverseImage F) := by
  have hadd := IsClosedUnderLimitsOfShape.inverseImage (J := Discrete WalkingPair)
    (⨆ i ∈ Set.Icc c d, Q.isoClosure.shift i).binaryProductsClosure F
  have hsmd := isStableUnderRetracts_inverseImage
    (((⨆ i ∈ Set.Icc c d, Q.isoClosure.shift i).binaryProductsClosure.extensionProductIter n
      ).retractClosure) F
  rw [retractClosure_le_iff]
  refine (extensionProductIter_inverseImage_of_le F (limitsClosure_le ?_) n).trans
    fun X hX ↦ le_retractClosure _ _ hX
  exact (biSup_shift_isoClosure_inverseImage_of_le F h c d).trans
    fun X hX ↦ le_limitsClosure _ _ _ hX

end Transfer

end DCAG.TriangulatedGenerators

end
