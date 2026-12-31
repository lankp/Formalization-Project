/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Topos/PushforwardEquality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# Direct images along cover-dense functors

Let `u : C ⥤ D` be a continuous functor of sites such that each object of `D` has a covering by
values of `u`.

## Main results

* `sheafPushforwardContinuous_faithful_of_isCoverDense`: the restriction of sheaves along `u` is
  faithful.
* `sheafPushforwardContinuous_reflectsEpimorphisms_of_isCoverDense`: it reflects epimorphisms.

## References

* [Stacks Project, Tag 04D9](https://stacks.math.columbia.edu/tag/04D9)
-/

@[expose] public section

open CategoryTheory Opposite

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
variable (u : C ⥤ D)
variable (J : GrothendieckTopology C) (K : GrothendieckTopology D)
variable (A : Type u₃) [Category.{v₃} A]

/-- Two morphisms of sheaves on `D` with the same restriction along `u` agree after restriction
along each morphism `u(U) ⟶ V`. -/
lemma val_app_comp_eq_on_image_arrow
    [u.IsContinuous J K] {X Y : Sheaf K A} (f g : X ⟶ Y)
    (h : (u.sheafPushforwardContinuous A J K).map f =
         (u.sheafPushforwardContinuous A J K).map g)
    {V : D} {U : C} (p : u.obj U ⟶ V) :
    f.hom.app (op V) ≫ Y.obj.map p.op = g.hom.app (op V) ≫ Y.obj.map p.op := by
  rw [← f.hom.naturality p.op, ← g.hom.naturality p.op,
      show f.hom.app (op (u.obj U)) = g.hom.app (op (u.obj U)) from
        congrArg (fun φ ↦ φ.hom.app (op U)) h]

/-- Two morphisms of sheaves on `D` with the same restriction along `u` agree on sections. -/
lemma val_app_eq_of_pushforward_eq
    [u.IsContinuous J K] [u.IsCoverDense K] {X Y : Sheaf K A} (f g : X ⟶ Y)
    (h : (u.sheafPushforwardContinuous A J K).map f =
         (u.sheafPushforwardContinuous A J K).map g) (V : Dᵒᵖ) :
    f.hom.app V = g.hom.app V := by
  refine Y.property.hom_ext
    ⟨Sieve.coverByImage u V.unop, Functor.IsCoverDense.is_cover (G := u) V.unop⟩
    (f.hom.app V) (g.hom.app V) ?_
  rintro ⟨W, φ, ⟨s⟩⟩
  dsimp only
  rw [show (φ : W ⟶ V.unop) = s.lift ≫ s.map from s.fac.symm, op_comp, Functor.map_comp,
      ← Category.assoc, ← Category.assoc, val_app_comp_eq_on_image_arrow u J K A f g h s.map]

/-- If `u` is continuous and cover-dense, then the restriction of sheaves along `u` is faithful. -/
lemma sheafPushforwardContinuous_faithful_of_isCoverDense
    [u.IsContinuous J K] [u.IsCoverDense K] :
    (u.sheafPushforwardContinuous A J K).Faithful where
  map_injective {_ _} f g h := Sheaf.hom_ext <| by
    ext V
    exact val_app_eq_of_pushforward_eq u J K A f g h V

/-- If `u` is continuous and cover-dense, then the restriction of sheaves along `u` reflects
epimorphisms. -/
@[stacks 04D9 "f_* reflects surjections"]
theorem sheafPushforwardContinuous_reflectsEpimorphisms_of_isCoverDense
    [u.IsContinuous J K] [u.IsCoverDense K] :
    (u.sheafPushforwardContinuous A J K).ReflectsEpimorphisms :=
  have := sheafPushforwardContinuous_faithful_of_isCoverDense u J K A
  Functor.reflectsEpimorphisms_of_faithful _
