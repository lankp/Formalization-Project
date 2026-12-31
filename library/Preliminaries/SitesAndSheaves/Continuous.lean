/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Continuous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Triple
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.Filtered.SpanCocones

/-!
# Continuous, cocontinuous and fully faithful functors of sites

Let `u : C ⥤ D` be a continuous, cocontinuous and fully faithful functor of sites. The restriction
`g⁻¹` of sheaves along `u` has a right adjoint `g_*` and, if left Kan extensions along `u` exist,
a left adjoint `g_!`. The canonical maps `F ⟶ g⁻¹ g_! F` and `g⁻¹ g_* F ⟶ F` are isomorphisms.

## Main results

* `CategoryTheory.Functor.isIso_sheafAdjunctionCocontinuous_counit`: `g⁻¹ g_* F ⟶ F` is an
  isomorphism.
* `CategoryTheory.Functor.isIso_unit_of_sheafPushforwardContinuous`: `F ⟶ g⁻¹ L F` is an
  isomorphism for every left adjoint `L` of `g⁻¹`.
* `CategoryTheory.Functor.isIso_sheafAdjunctionContinuous_unit`: the same for the pullback of
  sheaves.

## References

* [Stacks Project, Tag 00XT](https://stacks.math.columbia.edu/tag/00XT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ w w' u₁ u₂

/-- A natural transformation between functors to a full subcategory of `C` is an isomorphism if
and only if its components are isomorphisms in `C`. -/
private lemma isIso_iff_isIso_hom_app.{s₁, s₂, x₁, x₂} {E : Type x₁} [Category.{s₁} E]
    {C : Type x₂} [Category.{s₂} C] {P : ObjectProperty C} {F G : E ⥤ P.FullSubcategory}
    (α : F ⟶ G) :
    IsIso α ↔ ∀ X, IsIso (α.app X).hom :=
  (NatTrans.isIso_iff_isIso_app α).trans
    (forall_congr' fun _ ↦ (ObjectProperty.isIso_hom_iff _).symm)

section Categories

/-- For an equivalence `e` between `A` and `B`, the composite of `f : x ⟶ y` with the transport of
`a : e.inverse.obj y ⟶ W` is the transport of `e.inverse.map f ≫ a`. -/
private theorem comp_counitInv_app_map_assoc.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) {x y : B} (f : x ⟶ y) {W : A} (a : e.inverse.obj y ⟶ W) :
    f ≫ e.counitInv.app y ≫ e.functor.map a
      = e.counitInv.app x ≫ e.functor.map (e.inverse.map f ≫ a) := by
  simp

/-- If every span in `A` can be completed to a commutative square, then so can every span in a
category equivalent to `A`. -/
theorem hasSpanCocone_of_equivalence.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) (h : HasSpanCocone A) : HasSpanCocone B := by
  intro x y z f g
  obtain ⟨W, a, b, hab⟩ := h (e.inverse.map f) (e.inverse.map g)
  exact ⟨e.functor.obj W, e.counitInv.app y ≫ e.functor.map a,
    e.counitInv.app z ≫ e.functor.map b, by
      rw [comp_counitInv_app_map_assoc, comp_counitInv_app_map_assoc, hab]⟩

/-- If every parallel pair in `A` can be coequalized, then so can every parallel pair in a
category equivalent to `A`. -/
theorem hasCoequalizingHom_of_equivalence.{s₁, s₂, x₁, x₂}
    {A : Type x₁} [Category.{s₁} A] {B : Type x₂} [Category.{s₂} B]
    (e : A ≌ B) (h : HasCoequalizingHom A) : HasCoequalizingHom B := by
  intro x y a b
  obtain ⟨W, c, hc⟩ := h (e.inverse.map a) (e.inverse.map b)
  exact ⟨e.functor.obj W, e.counitInv.app y ≫ e.functor.map c, by
    rw [comp_counitInv_app_map_assoc, comp_counitInv_app_map_assoc, hc]⟩

end Categories

namespace CategoryTheory.Functor

/-- If `u` is continuous, cocontinuous and fully faithful, then `g⁻¹ g_* F ⟶ F` is an isomorphism
for each sheaf `F` on `C`. -/
@[stacks 00XT,
  sga "4 III 2.6" "u ff ⇒ u_* ff",
  stacks 0788 "(1)(c), (2)(c)",
  sga "4 IV 4.10.5" "more general"]
instance isIso_sheafAdjunctionCocontinuous_counit
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
    (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsCocontinuous J K] [u.IsContinuous J K] [u.Full] [u.Faithful]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F] :
    IsIso (u.sheafAdjunctionCocontinuous A J K).counit :=
  (isIso_iff_isIso_hom_app _).2 fun F ↦ by
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom]
    exact inferInstanceAs (IsIso ((u.op.ranAdjunction A).counit.app F.obj))

/-- If `u` is continuous, cocontinuous and fully faithful and `L` is left adjoint to `g⁻¹`, then `F
⟶ g⁻¹ L F` is an isomorphism for each sheaf `F` on `C`. -/
@[stacks 00XT,
  sga "4 III 2.6" "u ff ⇒ u_! ff", sga "4 I 5.6" "i⇒iii", sga "4 IV 4.10.5" "more general"]
theorem isIso_unit_of_sheafPushforwardContinuous
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
    (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsCocontinuous J K] [u.IsContinuous J K] [u.Full] [u.Faithful]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]
    {L : Sheaf J A ⥤ Sheaf K A} (adj : L ⊣ u.sheafPushforwardContinuous A J K) :
    IsIso adj.unit :=
  (Adjunction.Triple.isIso_unit_iff_isIso_counit ⟨adj, u.sheafAdjunctionCocontinuous A J K⟩).2
    (isIso_sheafAdjunctionCocontinuous_counit u A J K)

/-- If `u` is continuous, cocontinuous and fully faithful and `g⁻¹` has a left adjoint, then `F ⟶
g⁻¹ g_! F` is an isomorphism for each sheaf `F` on `C`. -/
@[stacks 00XT,
  sga "4 III 2.6" "u ff ⇒ u_! ff",
  sga "4 VII 4.1" "more general"]
instance isIso_sheafAdjunctionContinuous_unit
    {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D] (u : C ⥤ D)
    (A : Type w) [Category.{w'} A]
    (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    [u.IsCocontinuous J K] [u.IsContinuous J K] [u.Full] [u.Faithful]
    [∀ F : Cᵒᵖ ⥤ A, u.op.HasPointwiseRightKanExtension F]
    [(u.sheafPushforwardContinuous A J K).IsRightAdjoint] :
    IsIso (u.sheafAdjunctionContinuous A J K).unit :=
  isIso_unit_of_sheafPushforwardContinuous u A J K (u.sheafAdjunctionContinuous A J K)

end CategoryTheory.Functor
