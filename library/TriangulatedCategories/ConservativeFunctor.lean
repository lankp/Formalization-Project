/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Opposite.Functor
public import Mathlib.CategoryTheory.Triangulated.Opposite.Subcategory
public import Preliminaries.Tags.Attribute

/-!
# Conservative exact functors

Let `F : C ⥤ D` be an exact functor of triangulated categories which sends no nonzero object to
zero.  Then `F` reflects isomorphisms.  The objects `X` such that `F` is surjective on the morphisms
from `X` form a thick subcategory, and on the morphisms from these objects `F` is bijective.  The
same holds for the morphisms to an object.  If `F` is full, then it is faithful and its essential
image is a triangulated subcategory.

## Main definitions

* `CategoryTheory.Functor.fullFrom`: the objects `X` such that `F` is surjective on `Hom(X, Y)` for
  all `Y`.
* `CategoryTheory.Functor.fullTo`: the objects `Y` such that `F` is surjective on `Hom(X, Y)` for
  all `X`.

## Main results

* `CategoryTheory.Functor.reflectsIsomorphisms_of_kernel_le_isZero`: an exact functor with zero
  kernel reflects isomorphisms.
* `CategoryTheory.Functor.isThick_fullFrom`, `CategoryTheory.Functor.isThick_fullTo`: the two
  classes are thick subcategories, and `F` is bijective on the morphisms in question.
* `CategoryTheory.Functor.faithful_and_isTriangulated_essImage`: a full exact functor which
  reflects isomorphisms is faithful, and its essential image is triangulated.

## References

* [Lan26m] P. Lank, Lemma 2.2.

## Tags

triangulated functor, conservative functor, thick subcategory
-/

@[expose] public section

namespace CategoryTheory.Functor

open Limits Pretriangulated Opposite ZeroObject
open scoped Pretriangulated.Opposite

variable {C D : Type*} [Category* C] [Category* D]

/-- The objects `X` such that `F : Hom(X, Y) → Hom(F(X), F(Y))` is surjective for all `Y`. -/
def fullFrom (F : C ⥤ D) : ObjectProperty C :=
  fun X ↦ ∀ Y, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))

/-- The objects `Y` such that `F : Hom(X, Y) → Hom(F(X), F(Y))` is surjective for all `X`. -/
def fullTo (F : C ⥤ D) : ObjectProperty C :=
  fun Y ↦ ∀ X, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))

theorem fullFrom_iff (F : C ⥤ D) (X : C) :
    F.fullFrom X ↔ ∀ Y, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  Iff.rfl

theorem fullTo_iff (F : C ⥤ D) (Y : C) :
    F.fullTo Y ↔ ∀ X, Function.Surjective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) :=
  Iff.rfl

/-- The objects to which `F` is full are those from which the opposite functor is full. -/
theorem unop_fullFrom_op (F : C ⥤ D) : F.op.fullFrom.unop = F.fullTo := by
  ext Y
  refine ⟨fun h X f ↦ ?_, fun h X f ↦ ?_⟩
  · obtain ⟨g, hg⟩ := h (op X) f.op
    exact ⟨g.unop, Quiver.Hom.op_inj hg⟩
  · obtain ⟨g, hg⟩ := h X.unop f.unop
    exact ⟨g.op, Quiver.Hom.unop_inj hg⟩

/-- The opposite of a functor which reflects isomorphisms reflects isomorphisms. -/
instance reflectsIsomorphisms_op (F : C ⥤ D) [F.ReflectsIsomorphisms] :
    F.op.ReflectsIsomorphisms where
  reflects f _ := by
    have : IsIso (F.map f.unop) := (isIso_op_iff _).1 ‹IsIso (F.op.map f)›
    exact (isIso_unop_iff f).1 (isIso_of_reflects_iso f.unop F)

/-- A direct summand of an object from which `F` is full is again one. -/
instance isStableUnderRetracts_fullFrom (F : C ⥤ D) : F.fullFrom.IsStableUnderRetracts where
  of_retract r hY Z f := by
    obtain ⟨u, hu⟩ := hY Z (F.map r.r ≫ f)
    exact ⟨r.i ≫ u, by rw [F.map_comp, hu, ← F.map_comp_assoc, r.retract, F.map_id,
      Category.id_comp]⟩

/-- A direct summand of an object to which `F` is full is again one. -/
instance isStableUnderRetracts_fullTo (F : C ⥤ D) : F.fullTo.IsStableUnderRetracts where
  of_retract r hY Z f := by
    obtain ⟨u, hu⟩ := hY Z (f ≫ F.map r.i)
    exact ⟨u ≫ r.r, by rw [F.map_comp, hu, Category.assoc, ← F.map_comp, r.retract, F.map_id,
      Category.comp_id]⟩

/-- The objects from which a functor that commutes with the shifts is full are stable under
the shifts. -/
instance isStableUnderShift_fullFrom [HasShift C ℤ] [HasShift D ℤ] (F : C ⥤ D)
    [F.CommShift ℤ] : F.fullFrom.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun X hX Y f ↦ by
    let e : Y⟦-n⟧⟦n⟧ ≅ Y := (shiftEquiv C n).counitIso.app Y
    obtain ⟨k, hk⟩ := (shiftFunctor D n).map_surjective ((F.commShiftIso n).inv.app X ≫ f ≫
      F.map e.inv ≫ (F.commShiftIso n).hom.app (Y⟦-n⟧))
    obtain ⟨u, rfl⟩ := hX _ k
    refine ⟨u⟦n⟧' ≫ e.hom, ?_⟩
    rw [F.map_comp, ← cancel_mono (F.map e.inv), Category.assoc, ← F.map_comp e.hom,
      e.hom_inv_id, F.map_id, Category.comp_id, ← cancel_mono ((F.commShiftIso n).hom.app _),
      F.commShiftIso_hom_naturality, hk, Iso.hom_inv_id_app_assoc, Category.assoc]⟩

variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma 2.2** (`lem:thick`), (1): an exact functor which sends no nonzero object to zero
reflects isomorphisms.

Source statement: "Let $\Psi\colon \mathcal{A} \to \mathcal{S}$ be an exact functor of triangulated
categories. Suppose that $\Psi$ is conservative, i.e. $\Psi(A) \cong 0$ implies $A \cong 0$. Then
[...] The functor $\Psi$ reflects isomorphisms." -/
@[paper Lan26m "lem:thick-conservative"]
theorem reflectsIsomorphisms_of_kernel_le_isZero (hF : F.kernel ≤ IsZero) :
    F.ReflectsIsomorphisms where
  reflects f _ := by
    obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle f
    have hZ : IsZero (F.obj Z) := (Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).2 ‹_›
    exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 (hF Z hZ)

variable [F.ReflectsIsomorphisms]

variable {F} in
/-- An exact functor which reflects isomorphisms is bijective on the morphisms from an object if it
is surjective on them. -/
theorem map_bijective_of_fullFrom {X : C} (hX : F.fullFrom X) (Y : C) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  refine ⟨(injective_iff_map_eq_zero F.mapAddHom).2 fun v (hv : F.map v = 0) ↦ ?_, hX Y⟩
  obtain ⟨V, g, h, hT⟩ := distinguished_cocone_triangle₁ v
  obtain ⟨σ, hσ⟩ := Triangle.coyoneda_exact₂ _ (F.map_distinguished _ hT) (𝟙 (F.obj X))
    ((Category.id_comp _).trans hv)
  obtain ⟨s, rfl⟩ := hX V σ
  have hs : F.map (s ≫ g) = 𝟙 _ := (F.map_comp s g).trans hσ.symm
  have : IsIso (F.map (s ≫ g)) := hs ▸ inferInstance
  have := isIso_of_reflects_iso (s ≫ g) F
  rw [← cancel_epi (s ≫ g), Category.assoc, comp_zero]
  exact (congrArg (s ≫ ·) (comp_distTriang_mor_zero₁₂ _ hT)).trans comp_zero

/-- The objects from which an exact functor that reflects isomorphisms is full form a triangulated
subcategory. -/
instance isTriangulated_fullFrom : F.fullFrom.IsTriangulated := by
  have : F.fullFrom.IsTriangulatedClosed₃ := .mk' fun T hT h₁ h₂ Y f ↦ by
    have hT' := F.map_distinguished T hT
    obtain ⟨u, hu⟩ := h₂ Y (F.map T.mor₂ ≫ f)
    have hu₀ : T.mor₁ ≫ u = 0 := (map_bijective_of_fullFrom h₁ Y).1 (by
      rw [F.map_comp, hu, ← F.map_comp_assoc, comp_distTriang_mor_zero₁₂ _ hT, F.map_zero,
        zero_comp, F.map_zero])
    obtain ⟨v, rfl⟩ := Triangle.yoneda_exact₂ T hT u hu₀
    obtain ⟨w, hw⟩ := Triangle.yoneda_exact₃ _ hT' (f - F.map v) (by
      change F.map T.mor₂ ≫ (f - F.map v) = 0
      rw [Preadditive.comp_sub, ← hu, F.map_comp, sub_self])
    obtain ⟨t, ht⟩ := F.fullFrom.le_shift (1 : ℤ) _ h₁ Y ((F.commShiftIso (1 : ℤ)).hom.app _ ≫ w)
    refine ⟨v + T.mor₃ ≫ t, ?_⟩
    rw [F.map_add, F.map_comp, ht, ← Category.assoc]
    exact (sub_eq_iff_eq_add'.1 hw).symm
  have : F.fullFrom.IsTriangulatedClosed₂ := .of_isTriangulatedClosed₃
  exact { exists_zero := ⟨0, isZero_zero C, fun Y f ↦
    ⟨0, (F.map_isZero (isZero_zero C)).eq_of_src _ _⟩⟩ }

variable {F} in
/-- An exact functor which reflects isomorphisms is bijective on the morphisms to an object if it is
surjective on them. -/
theorem map_bijective_of_fullTo {Y : C} (hY : F.fullTo Y) (X : C) :
    Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y)) := by
  have hY' : F.op.fullFrom (op Y) := F.unop_fullFrom_op.symm.le Y hY
  exact ⟨fun _ _ h ↦ Quiver.Hom.op_inj
    ((map_bijective_of_fullFrom hY' (op X)).1 (congrArg Quiver.Hom.op h)), hY X⟩

/-- The objects to which an exact functor that reflects isomorphisms is full form a triangulated
subcategory. -/
instance isTriangulated_fullTo : F.fullTo.IsTriangulated :=
  F.unop_fullFrom_op ▸ inferInstance

/-- **Lemma 2.2** (`lem:thick`), (2): for an exact functor that reflects isomorphisms, the objects
`X` such that `F` is surjective on the morphisms from `X` form a thick subcategory, and on these
morphisms `F` is bijective.

Source statement: "Let $\Psi\colon \mathcal{A} \to \mathcal{S}$ be an exact functor of triangulated
categories. Suppose that $\Psi$ is conservative [...]. Define $\mathcal{A}_{\textrm{good}}$ to be
the class of objects $B$ of $\mathcal{A}$ such that the map [$\operatorname{Hom}_{\mathcal{A}}(B, D)
\to \operatorname{Hom}_{\mathcal{S}}(\Psi B, \Psi D)$] is surjective for every object $D$ of
$\mathcal{A}$. Then these maps are bijective for $B \in \mathcal{A}_{\textrm{good}}$. Moreover,
$\mathcal{A}_{\textrm{good}}$ is a thick subcategory." By part (1), the hypothesis here follows from
the printed one. -/
@[paper Lan26m "lem:thick-good" "(good objects)"]
theorem isThick_fullFrom :
    (∀ X, F.fullFrom X → ∀ Y, Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) ∧
      F.fullFrom.IsTriangulated ∧ F.fullFrom.IsStableUnderRetracts :=
  ⟨fun _ hX ↦ map_bijective_of_fullFrom hX, inferInstance, inferInstance⟩

/-- **Lemma 2.2** (`lem:thick`), the dual claim of (2): for an exact functor that reflects
isomorphisms, the objects `Y` such that `F` is surjective on the morphisms to `Y` form a thick
subcategory, and on these morphisms `F` is bijective.

Source statement: "Dually, the objects $D$ such that this map is surjective for every $B$ form a
thick subcategory. For such $D$, these maps are bijective." -/
@[paper Lan26m "lem:thick-good" "(dual)"]
theorem isThick_fullTo :
    (∀ Y, F.fullTo Y → ∀ X, Function.Bijective (F.map : (X ⟶ Y) → (F.obj X ⟶ F.obj Y))) ∧
      F.fullTo.IsTriangulated ∧ F.fullTo.IsStableUnderRetracts :=
  ⟨fun _ hY ↦ map_bijective_of_fullTo hY, inferInstance, inferInstance⟩

/-- A full exact functor which reflects isomorphisms is faithful. -/
theorem faithful_of_full_of_reflectsIsomorphisms [F.Full] : F.Faithful where
  map_injective {X Y} := (map_bijective_of_fullFrom (X := X) (fun _ ↦ F.map_surjective) Y).1

/-- **Lemma 2.2** (`lem:thick`), (3): a full exact functor which reflects isomorphisms is faithful,
and its essential image is a triangulated subcategory.

Source statement: "Let $\Psi\colon \mathcal{A} \to \mathcal{S}$ be an exact functor of triangulated
categories. Suppose that $\Psi$ is conservative [...]. If $\Psi$ is full, then it is faithful and
its essential image is a triangulated subcategory of $\mathcal{S}$." By part (1), the hypothesis
here follows from the printed one.  The claim on the essential image is an instance of Mathlib for
every full exact functor. -/
@[paper Lan26m "lem:thick-full"]
theorem faithful_and_isTriangulated_essImage [F.Full] :
    F.Faithful ∧ F.essImage.IsTriangulated :=
  ⟨F.faithful_of_full_of_reflectsIsomorphisms, inferInstance⟩

end CategoryTheory.Functor
