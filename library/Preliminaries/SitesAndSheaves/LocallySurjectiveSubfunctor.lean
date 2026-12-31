/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/QuasiCompactImageFlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Subsheaves and locally surjective morphisms

Whether a morphism of presheaves of sets maps into a subsheaf may be tested after a locally
surjective morphism to its source.

## Main results

* `CategoryTheory.Subfunctor.le_preimage_of_isLocallySurjective`: the general statement.
* `CategoryTheory.Subfunctor.le_of_preimage_le_of_isLocallySurjective`: containment of subfunctors.
* `CategoryTheory.Subfunctor.range_le_of_isLocallySurjective`: the range of a morphism.
-/

public section

open Opposite

universe w v u

namespace CategoryTheory.Subfunctor

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C) {F G H : Cᵒᵖ ⥤ Type w}

/-- Let `q : G ⟶ F` be a locally surjective morphism of presheaves of sets, `f : F ⟶ H` a morphism
to a sheaf and `A` a subsheaf of `H`.  A subfunctor `D` of `F` maps into `A` if the inverse image of
`D` in `G` does. -/
theorem le_preimage_of_isLocallySurjective (q : G ⟶ F) (f : F ⟶ H) {A : Subfunctor H}
    {D : Subfunctor F} (hH : Presheaf.IsSheaf J H) (hA : Presheaf.IsSheaf J A.toFunctor)
    [Presheaf.IsLocallySurjective J q] (h : D.preimage q ≤ A.preimage (q ≫ f)) :
    D ≤ A.preimage f := by
  intro U x hx
  refine (A.isSheaf_iff ((isSheaf_iff_isSheaf_of_type J H).mp hH)).1
    ((isSheaf_iff_isSheaf_of_type J A.toFunctor).mp hA) U (f.app U x)
    (J.superset_covering ?_ (Presheaf.imageSieve_mem J q x))
  rintro V k ⟨y, hy⟩
  have hy' : q.app (op V) y ∈ D.obj (op V) := by
    rw [hy]
    exact D.map k.op hx
  have hA' : f.app (op V) (q.app (op V) y) ∈ A.obj (op V) := h (op V) hy'
  rw [hy, NatTrans.naturality_apply] at hA'
  exact hA'

/-- Containment of a subfunctor of a sheaf in a subsheaf may be tested on the inverse images along a
locally surjective morphism. -/
theorem le_of_preimage_le_of_isLocallySurjective (q : G ⟶ F) {A D : Subfunctor F}
    (hF : Presheaf.IsSheaf J F) (hA : Presheaf.IsSheaf J A.toFunctor)
    [Presheaf.IsLocallySurjective J q] (h : D.preimage q ≤ A.preimage q) : D ≤ A := by
  simpa using le_preimage_of_isLocallySurjective J q (𝟙 F) hF hA (by simpa using h)

/-- The range of a morphism `f` to a sheaf lies in a subsheaf if the range of `q ≫ f` does, for a
locally surjective morphism `q`. -/
theorem range_le_of_isLocallySurjective (q : G ⟶ F) (f : F ⟶ H) {A : Subfunctor H}
    (hH : Presheaf.IsSheaf J H) (hA : Presheaf.IsSheaf J A.toFunctor)
    [Presheaf.IsLocallySurjective J q] (h : range (q ≫ f) ≤ A) : range f ≤ A := by
  rw [← image_top, image_le_iff] at h ⊢
  exact le_preimage_of_isLocallySurjective J q f hH hA h

end CategoryTheory.Subfunctor

end
