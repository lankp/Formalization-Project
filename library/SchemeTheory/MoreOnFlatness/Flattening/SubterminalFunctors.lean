/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Flattening/FreeAtGenericPointsRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Yoneda

/-!
# Functors that are represented by a monomorphism

## Main definitions

* `CategoryTheory.Over.representableByOfSubsingleton`: let `G` be a functor on the objects over `X`
  with at most one element in each value. An object whose structure morphism is a monomorphism
  represents `G` if both have the same objects with an element.
-/

@[expose] public section

open CategoryTheory Opposite

universe v u

namespace CategoryTheory.Over

/-- There is at most one morphism over `X` to an object whose structure morphism is a
monomorphism. -/
theorem subsingleton_hom_of_mono {C : Type*} [Category C] {X : C} (T W : Over X) [Mono W.hom] :
    Subsingleton (T ⟶ W) :=
  ⟨fun _ _ ↦ Over.OverMorphism.ext ((cancel_mono W.hom).mp (by rw [Over.w, Over.w]))⟩

/-- Let `G` be a functor on the objects over `X` with at most one element in each value, and `W` an
object whose structure morphism is a monomorphism.  If `G T` has an element if and only if there is
a morphism from `T` to `W`, then `W` represents `G`. -/
noncomputable def representableByOfSubsingleton {C : Type*} [Category C] {X : C}
    (G : (Over X)ᵒᵖ ⥤ Type v) [∀ T, Subsingleton (G.obj T)] (W : Over X) (hW : Mono W.hom)
    (h : ∀ T : Over X, Nonempty (G.obj (op T)) ↔ Nonempty (T ⟶ W)) : G.RepresentableBy W where
  homEquiv {T} :=
    letI := subsingleton_hom_of_mono T W
    { toFun a := ((h T).mpr ⟨a⟩).some
      invFun x := ((h T).mp ⟨x⟩).some
      left_inv _ := Subsingleton.elim _ _
      right_inv _ := Subsingleton.elim _ _ }
  homEquiv_comp _ _ := Subsingleton.elim _ _

end CategoryTheory.Over
