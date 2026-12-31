/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/NeemanThomason.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.CompactObjects.CellStructure
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.CompactObjects.ThickSubcategory
public import Preliminaries.DerivedCategories.LocalizingAdmissible

/-!
# Compact objects of a full subcategory that is closed under coproducts

## Main results

* `CategoryTheory.ObjectProperty.isCompactObject_fullSubcategory`: an object of a full subcategory
  closed under coproducts is compact in it if it is compact in the ambient category.
* `CategoryTheory.ObjectProperty.isCompactObject_localizingClosureGen`: compact generators of a
  localizing subcategory are compact in it.

## References

* [Stacks Project, Tag 09SR](https://stacks.math.columbia.edu/tag/09SR)
-/

@[expose] public section

universe v' u' v u

namespace CategoryTheory.ObjectProperty

open Category Limits Opposite Preadditive Pretriangulated ZeroObject

/-! ### Compactness inside a full subcategory -/

section FullSubcategory

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasCoproducts.{v} D]

/-- Let `P` be a full subcategory closed under coproducts. An object of `P` that is compact in the
ambient category is compact in `P`. -/
lemma isCompactObject_fullSubcategory (P : ObjectProperty D)
    [∀ J : Type v, P.IsClosedUnderColimitsOfShape (Discrete J)] (X : P.FullSubcategory)
    (hX : IsCompactObject.{v} X.obj) : IsCompactObject.{v} X := by
  have : ∀ J : Type v, PreservesColimitsOfShape (Discrete J) P.ι := fun _ ↦ inferInstance
  exact isCompactObject_of_fullyFaithful P.ι X hX

end FullSubcategory

/-! ### The preimage of a thick subcategory along an exact functor -/

/-! ### The theorem of Neeman and Thomason -/

section NeemanThomason

variable {D : Type u} [Category.{v} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [IsTriangulated D]
  [HasCoproducts.{v} D] {ι : Type v} (G : ι → D) [∀ i, IsCompactObject.{v} (G i)]

omit [IsTriangulated D] in
/-- The generators of a localizing subcategory are compact in it if they are compact in the ambient
category. -/
lemma isCompactObject_localizingClosureGen (i : ι) :
    IsCompactObject.{v} (localizingClosureGen G i) :=
  isCompactObject_fullSubcategory _ _ (show IsCompactObject.{v} (G i) from inferInstance)

end NeemanThomason

end CategoryTheory.ObjectProperty

end
