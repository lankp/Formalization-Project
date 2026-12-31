/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Adequate/AdequateModules/DerivedQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The morphisms that a triangulated functor inverts

## Main results

* `CategoryTheory.ObjectProperty.trW_isZero_iff_isIso`: a morphism of a pretriangulated category is
  an isomorphism if and only if its cone is zero.
* `CategoryTheory.Functor.trW_kernel_iff_isIso_map`: a triangulated functor inverts a morphism if
  and only if the cone of the morphism is in its kernel.

## References

* [Stacks Project, Tag 05QR](https://stacks.math.columbia.edu/tag/05QR)
* [Stacks Project, Tag 070X](https://stacks.math.columbia.edu/tag/070X)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace CategoryTheory

universe v v' u u'

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- A morphism of a pretriangulated category is an isomorphism if and only if its cone is zero. -/
theorem ObjectProperty.trW_isZero_iff_isIso {X Y : C} (f : X ⟶ Y) :
    ObjectProperty.trW (IsZero (C := C)) f ↔ IsIso f := by
  constructor
  · rintro ⟨Z, g, h, hT, hZ⟩
    exact ((Triangle.mk f g h).isZero₃_iff_isIso₁ hT).1 hZ
  · intro hf
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
    exact ⟨Z, g, h, hT, ((Triangle.mk f g h).isZero₃_iff_isIso₁ hT).2 hf⟩

/-- A triangulated functor inverts a morphism if and only if the cone of the morphism is in its
kernel. -/
theorem Functor.trW_kernel_iff_isIso_map (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    {X Y : C} (f : X ⟶ Y) :
    ObjectProperty.trW F.kernel f ↔ IsIso (F.map f) := by
  have : ObjectProperty.IsClosedUnderIsomorphisms (IsZero (C := D)) :=
    ⟨fun e hX ↦ hX.of_iso e.symm⟩
  exact (ObjectProperty.inverseImage_trW_iff (P := IsZero (C := D)) (F := F) f).trans
    (ObjectProperty.trW_isZero_iff_isIso _)

end CategoryTheory
