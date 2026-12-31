/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/RightAdjointCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.RightAdjointCoproductsFamily

/-!
# Right adjoints that preserve coproducts, for one generator

## Main results

* `CategoryTheory.Pretriangulated.preservesCoproducts_of_isCompactObject_map`: let `L ⊣ R` be an
  adjunction of functors between pretriangulated categories, where `L` is compatible with the
  shifts. If `L` maps a compact weak generator to a compact object, then `R` preserves coproducts.

## References

* [Stacks Project, Tag 08DZ](https://stacks.math.columbia.edu/tag/08DZ)
* [Stacks Project, Tag 0A8G](https://stacks.math.columbia.edu/tag/0A8G)
* [Amnon Neeman, *The Grothendieck duality theorem via Bousfield's techniques and Brown
  representability*, Example 4.2][Neeman-Grothendieck]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Pretriangulated

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
  [HasShift C ℤ] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] [HasCoproducts.{w} C] [HasCoproducts.{w} D]
  {L : D ⥤ C} {R : C ⥤ D} [L.Additive] [R.Additive] [L.CommShift ℤ]

/-- Let `L ⊣ R` be an adjunction, where `L` is compatible with the shifts, and let `E` be a compact
weak generator of the source of `L`. If `L(E)` is compact, then `R` preserves coproducts. -/
theorem preservesCoproducts_of_isCompactObject_map (adj : L ⊣ R) (E : D)
    (hE : (ObjectProperty.singleton E).IsWeakTriangulatedGenerator)
    (hcompact : IsCompactObject.{w} E) (hmap : IsCompactObject.{w} (L.obj E)) :
    ∀ I : Type w, PreservesColimitsOfShape (Discrete I) R :=
  preservesColimitsOfShape_discrete_of_isCompactObject_map_ofObj adj (fun _ : Unit ↦ E) hE
    (fun _ ↦ hcompact) fun _ ↦ hmap

end CategoryTheory.Pretriangulated

end
