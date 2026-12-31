/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import TriangulatedCategories.Basic
public import TriangulatedCategories.EquivalenceOn

/-!
# Comparison of two parts of a triangulated category

Let a triangulated category have two semiorthogonal decompositions
$\langle D_1, V_1\rangle = \langle D_2, V_2\rangle$ which come from a hypersurface of bidegree
$(1,1)$ in a product of two $\mathbf{P}^1$-bundles over one base. The projection of $D_2$ to $D_1$
along $V_1$ is an equivalence. This is the "chess game" on a board with one row and one column.

## Main results

* `CategoryTheory.ObjectProperty.isEquivalenceOn_of_semiorthogonal`: a functor that kills
  $V_1$ and is an equivalence on $D_1$ is an equivalence on $D_2$.

## References

* [JLX17] Q. Jiang, N. C. Leung, Y. Xie, *Categorical Plücker formula and homological projective
  duality*, Theorem 3.12
-/

@[expose] public section

universe v v' u u'

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated DCAG.CategoricalPreliminaries DCAG.Equivalence

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Composition with the second morphism of a distinguished triangle is bijective on the morphisms
from an object that has no nonzero morphism to the first object and to its shift. -/
theorem bijective_comp_mor₂_of_rightOrthogonal {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
    {T : Triangle C} (hT : T ∈ distTriang C) (h : P.rightOrthogonal T.obj₁) {A : C} (hA : P A) :
    Function.Bijective fun f : A ⟶ T.obj₂ ↦ f ≫ T.mor₂ := by
  refine ⟨(injective_iff_map_eq_zero (Preadditive.rightComp A T.mor₂)).2 fun f hf ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := Triangle.coyoneda_exact₂ T hT f hf
    rw [h g hA, zero_comp]
  · obtain ⟨f, rfl⟩ := Triangle.coyoneda_exact₃ T hT g (P.rightOrthogonal.le_shift 1 _ h _ hA)
    exact ⟨f, rfl⟩

/-- Composition with the second morphism of a distinguished triangle is bijective on the morphisms
to an object that receives no nonzero morphism from the first object and its shift. -/
theorem bijective_mor₂_comp_of_leftOrthogonal {P : ObjectProperty C} [P.IsStableUnderShift ℤ]
    {T : Triangle C} (hT : T ∈ distTriang C) (h : P.leftOrthogonal T.obj₁) {B : C} (hB : P B) :
    Function.Bijective fun f : T.obj₃ ⟶ B ↦ T.mor₂ ≫ f := by
  refine ⟨(injective_iff_map_eq_zero (Preadditive.leftComp B T.mor₂)).2 fun f hf ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨g, rfl⟩ := Triangle.yoneda_exact₃ T hT f hf
    rw [P.leftOrthogonal.le_shift 1 _ h g hB, comp_zero]
  · obtain ⟨f, rfl⟩ := Triangle.yoneda_exact₂ T hT g (h _ hB)
    exact ⟨f, rfl⟩

variable {D : Type u'} [Category.{v'} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

/-- An exact functor that vanishes on the first object of a distinguished triangle sends the second
morphism to an isomorphism. -/
private theorem isIso_map_mor₂ (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated] {T : Triangle C}
    (hT : T ∈ distTriang C) (h : IsZero (L.obj T.obj₁)) : IsIso (L.map T.mor₂) :=
  (Triangle.isZero₁_iff_isIso₂ _ (L.map_distinguished T hT)).1 h

/-- For semiorthogonal decompositions as in `isEquivalenceOn_of_semiorthogonal`, every object `K` of
$D_1$ is the projection to $D_1$ of an object `P` of $D_2$. -/
private theorem exists_distTriang_iso_of_semiorthogonal [IsTriangulated C]
    {D₁ D₂ V₁ U₁ U₂ : ObjectProperty C} [D₁.IsTriangulated] [U₂.IsTriangulated]
    [D₁.IsClosedUnderIsomorphisms] [U₂.IsClosedUnderIsomorphisms]
    (h₁ : D₁ ≤ V₁.rightOrthogonal) (h₁' : D₂ ≤ V₁.extensionProduct D₁)
    (hU₁ : U₁ ≤ D₁.rightOrthogonal) (h₂ : D₁ ≤ D₂.extensionProduct U₂)
    (hV : ∀ T ∈ distTriang C, V₁ T.obj₁ → D₂ T.obj₂ → D₁ T.obj₃ → U₂ T.obj₁)
    (hU : D₁ ⊓ U₂ ≤ U₁) {K : C} (hK : D₁ K) :
    ∃ (P V Q : C) (f : V ⟶ P) (g : P ⟶ Q) (h : Q ⟶ V⟦(1 : ℤ)⟧), D₂ P ∧ V₁ V ∧
      Triangle.mk f g h ∈ distTriang C ∧ Nonempty (Q ≅ K) := by
  obtain ⟨P, U, m, n, h, hT, hP, hU'⟩ := h₂ K hK
  obtain ⟨V, Q, f, g, h', hT', hv, hQ⟩ := h₁' P hP
  obtain ⟨k, hk⟩ := (bijective_mor₂_comp_of_leftOrthogonal hT' (fun _ k hk ↦ h₁ _ hk k hv) hK).2 m
  obtain ⟨Z, a, b, hZ⟩ := distinguished_cocone_triangle k
  have o := Triangulated.someOctahedron hk (rot_of_distTriang _ hT') hZ hT
  have hZ₂ : U₂ Z := U₂.ext_of_isTriangulatedClosed₃ _ o.mem
    (U₂.le_shift 1 _ (hV _ hT' hv hP hQ)) hU'
  have hZ₁ : D₁ Z := D₁.ext_of_isTriangulatedClosed₃ _ hZ hQ hK
  have hZ₀ : IsZero Z := (IsZero.iff_id_eq_zero _).2 (hU₁ _ (hU _ ⟨hZ₁, hZ₂⟩) _ hZ₁)
  have : IsIso k := (Triangle.isZero₃_iff_isIso₁ _ hZ).1 hZ₀
  exact ⟨P, V, Q, f, g, h', hP, hv, hT', ⟨asIso k⟩⟩

/-- **The chess game with one row and one column** ([JLX17, Theorem 3.12]). Let
$\langle D_1, V_1\rangle$ and $\langle U_2, D_2\rangle$ be semiorthogonal decompositions, and let
$U_1$ be right orthogonal to $D_1$. Suppose that the projection to $V_1$ of an object of $D_2$ lies
in $U_2$, and that $D_1 \cap U_2$ is contained in $U_1$. Then an exact functor which vanishes on
$V_1$ and is an equivalence on $D_1$ is an equivalence on $D_2$. -/
theorem isEquivalenceOn_of_semiorthogonal [IsTriangulated C]
    {D₁ D₂ V₁ U₁ U₂ : ObjectProperty C} {E : ObjectProperty D} [E.IsClosedUnderIsomorphisms]
    [D₁.IsTriangulated] [D₂.IsTriangulated] [U₂.IsTriangulated] [D₁.IsClosedUnderIsomorphisms]
    [U₂.IsClosedUnderIsomorphisms]
    (h₁ : D₁ ≤ V₁.rightOrthogonal)
    (h₁' : D₂ ≤ V₁.extensionProduct D₁)
    (hU₁ : U₁ ≤ D₁.rightOrthogonal) (hU₂ : U₂ ≤ D₂.rightOrthogonal)
    (h₂ : D₁ ≤ D₂.extensionProduct U₂)
    (hV : ∀ T ∈ distTriang C, V₁ T.obj₁ → D₂ T.obj₂ → D₁ T.obj₃ → U₂ T.obj₁)
    (hU : D₁ ⊓ U₂ ≤ U₁) (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated]
    (hL : ∀ K, V₁ K → IsZero (L.obj K)) (hL₁ : IsEquivalenceOn D₁ E L) :
    IsEquivalenceOn D₂ E L := by
  have hproj {V A Q B : C} {f : V ⟶ A} {g : A ⟶ Q} {h : Q ⟶ V⟦(1 : ℤ)⟧} (hv : V₁ V)
      (hT : Triangle.mk f g h ∈ distTriang C) (hB : D₁ B) :
      Function.Bijective fun k : Q ⟶ B ↦ g ≫ k :=
    bijective_mor₂_comp_of_leftOrthogonal hT (fun _ k hk ↦ h₁ _ hk k hv) hB
  refine isEquivalenceOn_of_fullyFaithfulOn (fullyFaithfulOn_of_bijective (fun A hA ↦ ?_)
    fun A B hA hB ↦ ?_) fun Y hY ↦ ?_
  · obtain ⟨V, Q, f, g, h, hT, hv, hQ⟩ := h₁' A hA
    have : IsIso (L.map g) := isIso_map_mor₂ L hT (hL _ hv)
    exact E.prop_of_iso (asIso (L.map g)).symm (hL₁.prop_obj _ hQ)
  · obtain ⟨V, Q, f, g, h, hT, hv, hQ⟩ := h₁' A hA
    obtain ⟨V', Q', f', g', h', hT', hv', hQ'⟩ := h₁' B hB
    have : IsIso (L.map g) := isIso_map_mor₂ L hT (hL _ hv)
    have : IsIso (L.map g') := isIso_map_mor₂ L hT' (hL _ hv')
    have b := bijective_comp_mor₂_of_rightOrthogonal hT' (hU₂ _ (hV _ hT' hv' hB hQ')) hA
    let e := (Equiv.ofBijective _ b).trans (Equiv.ofBijective _ (hproj hv hT hQ')).symm
    have he (k : A ⟶ B) : g ≫ e k = k ≫ g' :=
      (Equiv.ofBijective _ (hproj hv hT hQ')).apply_symm_apply _
    have hk : (L.map : (A ⟶ B) → _) =
        (fun k ↦ L.map g ≫ k ≫ inv (L.map g')) ∘ L.map ∘ e := by
      ext k
      simp [← L.map_comp_assoc, he]
    rw [hk]
    exact ((asIso (L.map g)).homCongr (asIso (L.map g'))).symm.bijective.comp
      ((hL₁.fullyFaithfulOn.map_bijective hQ hQ').comp e.bijective)
  · obtain ⟨K, hK, ⟨y⟩⟩ := hL₁.exists_iso hY
    obtain ⟨P, V, Q, f, g, h, hP, hv, hT, ⟨k⟩⟩ :=
      exists_distTriang_iso_of_semiorthogonal h₁ h₁' hU₁ h₂ hV hU hK
    have : IsIso (L.map g) := isIso_map_mor₂ L hT (hL _ hv)
    exact ⟨P, hP, ⟨y ≪≫ (L.mapIso k).symm ≪≫ (asIso (L.map g)).symm⟩⟩

end CategoryTheory.ObjectProperty
