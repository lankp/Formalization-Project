/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AlgebraImageSurjective/Transport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.LocallySurjective

/-!
# Surjectivity along a factorization

A morphism which is a composite of two surjective ones is surjective, on elements and locally for a
topology. The corestriction of a morphism to its image is surjective if the corestriction to one
image factorization is.

## Main results

* `surjective_of_fac`: in a concrete category, `v = u ≫ a` is surjective if `u` and `a` are.
* `surjective_factorThruImage`: if the corestriction of `f` to some image factorization is
  surjective, so is the corestriction to the chosen image.
* `sheaf_isLocallySurjective_of_fac`: a morphism of sheaves `v = u ≫ a` is locally surjective if `u`
  and `a` are.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe w w₂ v' u' v u

namespace DCAG.AlgebraImageSurjective

section Concrete

variable {C : Type u} [Category.{v} C] {FC : C → C → Type w₂} {CC : C → Type w}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory.{w} C FC]

/-- In a concrete category, `v = u ≫ a` is surjective if `u` and `a` are. -/
theorem surjective_of_fac {X Y Z : C} {u : X ⟶ Y} {a : Y ⟶ Z} {v : X ⟶ Z}
    (h : u ≫ a = v) (hu : Function.Surjective u) (ha : Function.Surjective a) :
    Function.Surjective v := fun y ↦ by
  obtain ⟨z, hz⟩ := ha y
  obtain ⟨x, hx⟩ := hu z
  exact ⟨x, by rw [← ConcreteCategory.congr_hom h x, CategoryTheory.comp_apply, hx, hz]⟩

/-- In a concrete category, `v = u ≫ a` is surjective if `u` is and `a` is an isomorphism. -/
theorem surjective_of_fac_of_isIso {X Y Z : C} {u : X ⟶ Y} {a : Y ⟶ Z} {v : X ⟶ Z} [IsIso a]
    (h : u ≫ a = v) (hu : Function.Surjective u) : Function.Surjective v :=
  surjective_of_fac h hu (ConcreteCategory.bijective_of_isIso a).2

/-- If the corestriction of `f` to some image factorization is surjective, so is the corestriction
to the chosen image. -/
theorem surjective_factorThruImage {X Y : C} {f : X ⟶ Y} [HasImage f]
    {F' : MonoFactorisation f} (hF' : IsImage F') (he : Function.Surjective F'.e) :
    Function.Surjective (factorThruImage f) :=
  have h : F'.e ≫ (IsImage.isoExt hF' (Image.isImage f)).hom = factorThruImage f :=
    IsImage.e_isoExt_hom _ _
  surjective_of_fac_of_isIso h he

end Concrete

section Sites

variable {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
  {A : Type u'} [Category.{v'} A] {FA : A → A → Type w₂} {CA : A → Type w}
  [∀ X Y, FunLike (FA X Y) (CA X) (CA Y)] [ConcreteCategory.{w} A FA]

/-- A morphism of sheaves `v = u ≫ a` is locally surjective if `u` and `a` are. -/
theorem sheaf_isLocallySurjective_of_fac {F₁ F₂ F₃ : Sheaf J A} {u : F₁ ⟶ F₂} {a : F₂ ⟶ F₃}
    {v : F₁ ⟶ F₃} (h : u ≫ a = v) (hu : Sheaf.IsLocallySurjective u)
    (ha : Sheaf.IsLocallySurjective a) : Sheaf.IsLocallySurjective v :=
  have := hu
  have := ha
  h ▸ Sheaf.isLocallySurjective_comp u a

end Sites

end DCAG.AlgebraImageSurjective
