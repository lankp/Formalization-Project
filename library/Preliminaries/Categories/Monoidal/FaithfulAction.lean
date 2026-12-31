/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Monoidal.Mod

/-!
# Actions and faithful monoidal functors

Let $F$ be a faithful monoidal functor and $M$ a monoid object. A morphism
$\gamma \colon M \otimes X \to X$ is an action of $M$ if its image is an action of $F(M)$ on $F(X)$.

## Main definitions

* `CategoryTheory.ModObj.ofFaithful`: the action with a given image.

## Main results

* `CategoryTheory.ModObj.smul_comp_map`: the image of an equivariant morphism is equivariant.
* `CategoryTheory.ModObj.isModHom_of_comp_mono`: equivariance can be checked after the composition
  with an equivariant monomorphism.

## Tags

action, monoidal functor, faithful functor
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonObj Functor

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ModObj

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] {D : Type u₂} [Category.{v₂} D]
  [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal] [F.Faithful] {M X Y : C} [MonObj M]

open scoped Obj

/-- A morphism $M \otimes X \to X$ is an action if its image under a faithful monoidal functor is
one. -/
@[implicit_reducible]
def ofFaithful [ModObj (F.obj M) (F.obj X)] (m : M ⊗ X ⟶ X)
    (h : ModObj.smul (M := F.obj M) (X := F.obj X) = LaxMonoidal.μ F M X ≫ F.map m) :
    ModObj M X where
  smul := m
  one_smul := by
    have h1 := ModObj.one_smul (M := F.obj M) (X := F.obj X)
    rw [h] at h1
    change (LaxMonoidal.ε F ≫ F.map η) ▷ F.obj X ≫ LaxMonoidal.μ F M X ≫ F.map m = (λ_ _).hom at h1
    change η ▷ X ≫ m = (λ_ X).hom
    apply F.map_injective
    rw [← cancel_epi (LaxMonoidal.μ F (𝟙_ C) X), ← cancel_epi (LaxMonoidal.ε F ▷ F.obj X)]
    simpa using h1
  mul_smul := by
    have h1 := ModObj.mul_smul (M := F.obj M) (X := F.obj X)
    rw [h] at h1
    change (LaxMonoidal.μ F M M ≫ F.map μ) ▷ F.obj X ≫ LaxMonoidal.μ F M X ≫ F.map m =
      (α_ _ _ _).hom ≫ F.obj M ◁ (LaxMonoidal.μ F M X ≫ F.map m) ≫
        LaxMonoidal.μ F M X ≫ F.map m at h1
    change μ ▷ X ≫ m = (α_ M M X).hom ≫ M ◁ m ≫ m
    apply F.map_injective
    rw [← cancel_epi (LaxMonoidal.μ F (M ⊗ M) X), ← cancel_epi (LaxMonoidal.μ F M M ▷ F.obj X)]
    simpa using h1

omit [F.Faithful] in
/-- The image of an equivariant morphism under a monoidal functor is equivariant. -/
theorem smul_comp_map [ModObj M X] [ModObj M Y] (f : X ⟶ Y) [IsModHom M f] :
    (LaxMonoidal.μ F M X ≫ F.map (ModObj.smul (M := M) (X := X))) ≫ F.map f =
      F.obj M ◁ F.map f ≫ LaxMonoidal.μ F M Y ≫ F.map (ModObj.smul (M := M) (X := Y)) := by
  have h : ModObj.smul (M := M) (X := X) ≫ f = M ◁ f ≫ ModObj.smul (M := M) (X := Y) :=
    IsModHom.smul_hom
  rw [Category.assoc, ← F.map_comp, h, F.map_comp, LaxMonoidal.μ_natural_right_assoc]

omit [F.Monoidal] [F.Faithful] in
/-- If the composition of a morphism with an equivariant monomorphism is equivariant, then so is the
morphism. -/
theorem isModHom_of_comp_mono {W : C} [ModObj M X] [ModObj M Y] [ModObj M W] (f : X ⟶ Y)
    (j : Y ⟶ W) [Mono j] [IsModHom M j] [IsModHom M (f ≫ j)] : IsModHom M f where
  smul_hom := by
    have h1 : ModObj.smul (M := M) (X := X) ≫ f ≫ j =
      M ◁ (f ≫ j) ≫ ModObj.smul (M := M) (X := W) := IsModHom.smul_hom
    have h2 : ModObj.smul (M := M) (X := Y) ≫ j = M ◁ j ≫ ModObj.smul (M := M) (X := W) :=
      IsModHom.smul_hom
    change ModObj.smul (M := M) (X := X) ≫ f = M ◁ f ≫ ModObj.smul (M := M) (X := Y)
    rw [← cancel_mono j, Category.assoc, h1, Category.assoc, h2,
      MonoidalCategory.whiskerLeft_comp_assoc]

end CategoryTheory.ModObj
