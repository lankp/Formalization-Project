/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.Cartesian.RestrictAction
public import Preliminaries.Tags.Attribute
public import SchemeTheory.GroupoidSchemes.ActionOfPoints
public import SchemeTheory.GroupoidSchemes.ProductOfPoints
public import SchemeTheory.ToricSchemes.Points
public import SchemeTheory.ToricSchemes.StableOpen.Basic
public import SchemeTheory.ToricSchemes.StableOpen.Defs
public import SchemeTheory.ToricSchemes.StableOpen.ModObj.Defs
public import SchemeTheory.ToricSchemes.StableOpen.Smul
public import SchemeTheory.ToricSchemes.StableOpen.Smul.Defs
import Preliminaries.Categories.Monoidal.ActionGroupoid

/-!
# Stable open subschemes and equivariant morphisms

The action of a group scheme restricts to its stable open subschemes, and over an algebraically
closed field equivariance can be tested on the translations by the rational points.

## Main results

* `DCAG.Toric.isStable_iff_le`: an open subscheme is stable as soon as the action maps
  `T × W` into `W`.
* `DCAG.Toric.isStable_of_forall_imagePoint_mem`,
  `DCAG.Toric.isStable_of_forall_translate_preimage`: stability can be checked on the
  rational points.
* `DCAG.Toric.isModHom_of_forall_translate_comp`: a morphism that commutes with the
  translations by the rational points is equivariant.

## Tags

group scheme, action, equivariant morphism
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj

universe u

namespace DCAG.Toric

variable {k : Type u} [Field k] {T Z : Over (Spec (.of k))} [GrpObj T] [ModObj T Z]

/-- **Definition 5.11 (stable)**.

Source statement: "An open subscheme $U$ of $Z_1$ is stable under $G$ if $\mu_1$ maps $G \times_k U$
into $U$."

An open subscheme is stable if and only if the action maps `T × W` into `W`. -/
@[paper Lan26n "5.11" "(stable)"]
theorem isStable_iff_le {W : Z.left.Opens} :
    IsStable T W ↔ (snd T Z).left ⁻¹ᵁ W ≤ (ModObj.smul (M := T) (X := Z)).left ⁻¹ᵁ W := by
  refine ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (fun x hx ↦ ?_) h⟩
  have h1 : (snd T Z).left ((DCAG.Groupoids.ActionGroupoid.inverse T Z).left x) =
      (ModObj.smul (M := T) (X := Z)).left x :=
    congr($(congrArg (fun f : T ⊗ Z ⟶ Z ↦ f.left)
      (DCAG.Groupoids.ActionGroupoid.inverse_source T Z)) x)
  have h2 : (ModObj.smul (M := T) (X := Z)).left
    ((DCAG.Groupoids.ActionGroupoid.inverse T Z).left x) =
      (snd T Z).left x :=
    congr($(congrArg (fun f : T ⊗ Z ⟶ Z ↦ f.left)
      (DCAG.Groupoids.ActionGroupoid.inverse_target T Z)) x)
  have h3 : (DCAG.Groupoids.ActionGroupoid.inverse T Z).left x ∈ (snd T Z).left ⁻¹ᵁ W :=
    (congrArg (· ∈ W) h1).mpr hx
  exact (congrArg (· ∈ W) h2).mp (h h3)

/-- The inclusion of a stable open subscheme is equivariant. -/
theorem IsStable.isModHom_overOpenι {W : Z.left.Opens} (h : IsStable T W) :
    letI := h.modObj
    IsModHom T (overOpenι W) :=
  ModObj.isModHom_restrict _ _ _

/-- **Definition 5.11 (equivariant)**.

Source statement: "A morphism $g\colon U \to Z_2$ over $k$ from such an open subscheme is
equivariant if $g \circ \mu_1|_{G \times_k U} = \mu_2 \circ (\operatorname{pr}_1, g \circ
\operatorname{pr}_2)$ as morphisms from $G \times_k U$ to $Z_2$."

A morphism from a stable open subscheme is equivariant for the restricted action if and only if it
commutes with the actions. -/
@[paper Lan26n "5.11" "(equivariant)"]
theorem IsStable.isModHom_iff {Y : Over (Spec (.of k))} [ModObj T Y] {W : Z.left.Opens}
    (h : IsStable T W) (g : overOpen W ⟶ Y) :
    (letI := h.modObj; IsModHom T g) ↔ h.smul ≫ g = T ◁ g ≫ ModObj.smul (M := T) (X := Y) :=
  letI := h.modObj
  ⟨fun hg ↦ hg.smul_hom, fun hg ↦ ⟨hg⟩⟩

/-- Over an algebraically closed field, an open subscheme is stable as soon as the translations by
the rational points map its rational points into it. -/
theorem isStable_of_forall_imagePoint_mem [IsAlgClosed k] [LocallyOfFiniteType T.hom]
    [LocallyOfFiniteType Z.hom] {W : Z.left.Opens}
    (h : ∀ (t : 𝟙_ (Over (Spec (.of k))) ⟶ T) (z : 𝟙_ (Over (Spec (.of k))) ⟶ Z),
      Over.imagePoint z ∈ W → Over.imagePoint (z ≫ ModObj.translate Z t) ∈ W) :
    IsStable T W := by
  have : LocallyOfFiniteType (T ⊗ Z).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst T.hom Z.hom ≫ T.hom))
  have : JacobsonSpace (T ⊗ Z).left := LocallyOfFiniteType.jacobsonSpace (T ⊗ Z).hom
  refine isStable_iff_le.2 fun x hx ↦ by_contra fun hx' ↦ ?_
  obtain ⟨y, hy, hyc⟩ := nonempty_inter_closedPoints
    (Z := ((snd T Z).left ⁻¹ᵁ W : Set (T ⊗ Z).left) \
      ((ModObj.smul (M := T) (X := Z)).left ⁻¹ᵁ W : (T ⊗ Z).left.Opens)) ⟨x, hx, hx'⟩
    (((snd T Z).left ⁻¹ᵁ W).isOpen.isLocallyClosed.inter
      ((ModObj.smul (M := T) (X := Z)).left ⁻¹ᵁ W).isOpen.isClosed_compl.isLocallyClosed)
  obtain ⟨q, rfl⟩ := Over.exists_imagePoint_eq hyc
  refine hy.2 ?_
  have h1 := h (q ≫ fst T Z) (q ≫ snd T Z) hy.1
  rwa [ModObj.comp_translate, toUnit_unit, Category.id_comp, Hom.smul_def, ← comp_lift,
    lift_fst_snd, Category.comp_id] at h1

/-- Over an algebraically closed field, an open subscheme is stable as soon as it is its own inverse
image under the translations by the rational points. -/
theorem isStable_of_forall_translate_preimage [IsAlgClosed k] [LocallyOfFiniteType T.hom]
    [LocallyOfFiniteType Z.hom] {W : Z.left.Opens}
    (h : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ T, (ModObj.translate Z t).left ⁻¹ᵁ W = W) :
    IsStable T W :=
  isStable_of_forall_imagePoint_mem fun t _ hz ↦ (h t).ge hz

/-- Over an algebraically closed field, a morphism from a reduced scheme to a separated one that
commutes with the translations by the rational points of a reduced group scheme is equivariant. -/
theorem isModHom_of_forall_translate_comp [IsAlgClosed k] {Y : Over (Spec (.of k))} [ModObj T Y]
    [LocallyOfFiniteType T.hom] [IsReduced T.left] [LocallyOfFiniteType Z.hom] [IsReduced Z.left]
    [LocallyOfFiniteType Y.hom] [IsSeparated Y.hom] (g : Z ⟶ Y)
    (h : ∀ t : 𝟙_ (Over (Spec (.of k))) ⟶ T,
      ModObj.translate Z t ≫ g = g ≫ ModObj.translate Y t) : IsModHom T g := by
  have : IsReduced (T ⊗ Z).left := Over.isReduced_tensorObj_left
  have : LocallyOfFiniteType (T ⊗ Z).hom :=
    inferInstanceAs (LocallyOfFiniteType (Limits.pullback.fst T.hom Z.hom ≫ T.hom))
  refine ⟨Over.hom_ext_of_points fun (x : _ ⟶ T ⊗ Z) ↦ ?_⟩
  have h1 : x ≫ ModObj.smul (M := T) (X := Z) =
      (x ≫ snd T Z) ≫ ModObj.translate Z (x ≫ fst T Z) := by
    rw [ModObj.comp_translate, toUnit_unit, Category.id_comp, Hom.smul_def, ← comp_lift,
      lift_fst_snd, Category.comp_id]
  have h2 : x ≫ T ◁ g ≫ ModObj.smul (M := T) (X := Y) =
      (x ≫ snd T Z ≫ g) ≫ ModObj.translate Y (x ≫ fst T Z) := by
    rw [ModObj.comp_translate, toUnit_unit, Category.id_comp, Hom.smul_def, ← Category.assoc]
    congr 1
    ext1 <;> simp
  refine Eq.trans ?_ h2.symm
  rw [reassoc_of% h1, h, Category.assoc, Category.assoc]

end DCAG.Toric
