/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/AdmissibleSubcategories.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Orthogonal
public import Preliminaries.DerivedCategories.Quotient

/-!
# Admissible subcategories of a triangulated category

Let `C` be a pretriangulated category and `A` a full subcategory, given by a property of objects.
The right orthogonal `Aᗮ` consists of the objects `Y` such that every morphism from an object of `A`
to `Y` is zero, and the left orthogonal `ᗮA` is defined in the dual way. For `P` and `Q`, the
extension product `P ⋆ Q` consists of the objects `X` with a distinguished triangle
`A ⟶ X ⟶ B ⟶ A⟦1⟧` with `A` in `P` and `B` in `Q`.

## Main definitions

* `CategoryTheory.ObjectProperty.IsRightAdmissible`,
  `CategoryTheory.ObjectProperty.IsLeftAdmissible`: strictly full triangulated subcategories whose
  inclusion has a right, respectively left, adjoint.

## Main results

* `isStableUnderRetracts_rightOrthogonal_and_leftOrthogonal`: the orthogonals are stable under
  retracts.
* `isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated`: the inclusion of
  `A` has a right adjoint if and only if `A ⋆ Aᗮ` is `C`. Then `A` is saturated and equal to
  `ᗮ(Aᗮ)`, up to isomorphism.
* `isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated`: the inclusion
  of `B` has a left adjoint if and only if `ᗮB ⋆ B` is `C`. Then `B` is saturated and equal to
  `(ᗮB)ᗮ`, up to isomorphism.
* `tfae_isRightAdmissible_isLeftAdmissible_extensionProduct_and_isEquivalence_ι_comp`: three
  descriptions of a semiorthogonal decomposition, where each part is the quotient of `C` by the
  other.
* `DCAG.Triangulated.RightOrthogonal.inRightOrthogonal_iff_postcomp_bijective`: the third object of
  a distinguished triangle lies in `Aᗮ` if and only if the first morphism is bijective on morphisms
  from the objects of `A`.

The first four are in the namespace `CategoryTheory.ObjectProperty`.

## Implementation notes

The two criteria for adjoints only need that the subcategory is stable under shifts.

## References

* [Stacks Project, Tag 0CQQ](https://stacks.math.columbia.edu/tag/0CQQ)
* [Stacks Project, Tag 0CQR](https://stacks.math.columbia.edu/tag/0CQR)
* [Stacks Project, Tag 0CQS](https://stacks.math.columbia.edu/tag/0CQS)
* [Stacks Project, Tag 0CQT](https://stacks.math.columbia.edu/tag/0CQT)
* [Stacks Project, Tag 0FXB](https://stacks.math.columbia.edu/tag/0FXB)
* [Stacks Project, Tag 0FXC](https://stacks.math.columbia.edu/tag/0FXC)
* [Stacks Project, Tag 0FXD](https://stacks.math.columbia.edu/tag/0FXD)
* [Stacks Project, Tag 0H0M](https://stacks.math.columbia.edu/tag/0H0M)
* [Stacks Project, Tag 0H0N](https://stacks.math.columbia.edu/tag/0H0N)
* [Stacks Project, Tag 0H0P](https://stacks.math.columbia.edu/tag/0H0P)
-/

@[expose] public section

universe w' w v v' u u'

namespace CategoryTheory.ObjectProperty

open Limits Pretriangulated

/-! ### The orthogonals of a property of objects -/

section Orthogonal

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- If `X ⟶ Y` is a monomorphism and `Y` lies in `Pᗮ`, then so does `X`. -/
private lemma rightOrthogonal_of_mono (P : ObjectProperty C) {X Y : C} (g : X ⟶ Y) [Mono g]
    (hY : P.rightOrthogonal Y) : P.rightOrthogonal X :=
  fun _ f hA ↦ zero_of_comp_mono g (hY (f ≫ g) hA)

/-- If `Y ⟶ X` is an epimorphism and `Y` lies in `ᗮP`, then so does `X`. -/
private lemma leftOrthogonal_of_epi (P : ObjectProperty C) {X Y : C} (g : Y ⟶ X) [Epi g]
    (hY : P.leftOrthogonal Y) : P.leftOrthogonal X :=
  fun _ f hB ↦ zero_of_epi_comp g (hY (g ≫ f) hB)

/-- The right and the left orthogonal of a property of objects are stable under retracts. This is a
part of [Stacks, Tag 0FXC]. -/
theorem isStableUnderRetracts_rightOrthogonal_and_leftOrthogonal (P : ObjectProperty C) :
    P.rightOrthogonal.IsStableUnderRetracts ∧ P.leftOrthogonal.IsStableUnderRetracts :=
  ⟨⟨fun h hY ↦ rightOrthogonal_of_mono P h.i hY⟩, ⟨fun h hY ↦ leftOrthogonal_of_epi P h.r hY⟩⟩

/-- If `A` lies in `ᗮB`, then `B` lies in `Aᗮ`. -/
private lemma le_rightOrthogonal_of_le_leftOrthogonal {A B : ObjectProperty C}
    (hAB : A ≤ B.leftOrthogonal) : B ≤ A.rightOrthogonal :=
  fun _ hY _ f hX ↦ hAB _ hX f hY

end Orthogonal

/-! ### The universal arrow criteria -/

section UniversalArrow

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

/-- Let `F` be a functor such that for every `X` there is a morphism `F(G X) ⟶ X` through which
every morphism `F(S) ⟶ X` factors uniquely. Then `F` has a right adjoint. -/
private lemma isLeftAdjoint_of_bijective_postcomp (F : D ⥤ C) (G : C → D)
    (u : ∀ X : C, F.obj (G X) ⟶ X)
    (hu : ∀ (X : C) (S : D), Function.Bijective fun k : S ⟶ G X ↦ F.map k ≫ u X) :
    F.IsLeftAdjoint := by
  let e : ∀ (S : D) (X : C), (F.obj S ⟶ X) ≃ (S ⟶ G X) := fun S X ↦
    (Equiv.ofBijective _ (hu X S)).symm
  have hkey : ∀ (S : D) (X : C) (k : F.obj S ⟶ X), F.map (e S X k) ≫ u X = k := fun S X k ↦
    (Equiv.ofBijective _ (hu X S)).apply_symm_apply k
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight e (fun S' S X φ k ↦ (hu X S').injective ?_)⟩⟩
  rw [hkey, F.map_comp, Category.assoc, hkey]

/-- Let `G` be a functor such that for every `X` there is a morphism `X ⟶ G(F X)` through which
every morphism `X ⟶ G(S)` factors uniquely. Then `G` has a left adjoint. -/
private lemma isRightAdjoint_of_bijective_precomp (G : D ⥤ C) (F : C → D)
    (u : ∀ X : C, X ⟶ G.obj (F X))
    (hu : ∀ (X : C) (S : D), Function.Bijective fun k : F X ⟶ S ↦ u X ≫ G.map k) :
    G.IsRightAdjoint :=
  ⟨_, ⟨Adjunction.adjunctionOfEquivLeft (fun X S ↦ Equiv.ofBijective _ (hu X S))
    (fun X Y Y' g h ↦ by simp [Equiv.ofBijective])⟩⟩

/-- Let `L` be left adjoint to a fully faithful functor `R`. The composition with the unit is a
bijection `Hom(R L X, R S) ≅ Hom(X, R S)`. -/
private lemma bijective_precomp_unit {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R)
    (hR : R.FullyFaithful) (X : C) (S : D) :
    Function.Bijective fun g : R.obj (L.obj X) ⟶ R.obj S ↦ adj.unit.app X ≫ g := by
  have h : (fun g : R.obj (L.obj X) ⟶ R.obj S ↦ adj.unit.app X ≫ g) =
      adj.homEquiv X S ∘ hR.homEquiv.symm := by
    funext g
    simp [Adjunction.homEquiv_unit]
  rw [h]
  exact (adj.homEquiv X S).bijective.comp hR.homEquiv.symm.bijective

/-- The restriction of `L` to a full subcategory is an equivalence if `L` is bijective on the
morphisms between its objects and the restriction is essentially surjective. -/
private lemma isEquivalence_ι_comp_of_map_bijective {P : ObjectProperty C} (L : C ⥤ D)
    (hL : ∀ X Y : P.FullSubcategory, Function.Bijective (L.map : (X.obj ⟶ Y.obj) → _))
    (hs : (P.ι ⋙ L).EssSurj) : (P.ι ⋙ L).IsEquivalence := by
  refine ⟨⟨fun {X Y} f g hfg ↦ ObjectProperty.hom_ext _ ((hL X Y).1 hfg)⟩, ⟨fun {X Y} f ↦ ?_⟩, hs⟩
  obtain ⟨a, ha⟩ := (hL X Y).2 f
  exact ⟨⟨a⟩, ha⟩

end UniversalArrow

section Transport

variable {C : Type u} [Category.{v} C]

/-- If the composition with `f` is bijective, then so is the composition with `f'`, provided that
the two correspond to each other under bijections of the sets of morphisms. -/
private lemma bijective_postcomp_of_bijective {D : Type u'} [Category.{v'} D]
    {P X Y : C} {P' X' Y' : D} {f : X ⟶ Y} {f' : X' ⟶ Y'}
    (a : (P ⟶ X) ≃ (P' ⟶ X')) (b : (P ⟶ Y) ≃ (P' ⟶ Y'))
    (hab : ∀ g : P ⟶ X, a g ≫ f' = b (g ≫ f))
    (h : Function.Bijective fun g : P ⟶ X ↦ g ≫ f) :
    Function.Bijective fun g : P' ⟶ X' ↦ g ≫ f' := by
  have heq : (fun g : P' ⟶ X' ↦ g ≫ f') = b ∘ (fun g : P ⟶ X ↦ g ≫ f) ∘ a.symm := by
    funext g
    simpa using hab (a.symm g)
  rw [heq]
  exact b.bijective.comp (h.comp a.symm.bijective)

/-- If the composition with `f` is bijective on morphisms from `A'` and `A ≅ A'`, then it is
bijective on morphisms from `A`. -/
private lemma bijective_postcomp_of_iso {A A' X Y : C} (f : X ⟶ Y) (e : A ≅ A')
    (h : Function.Bijective (fun g : A' ⟶ X ↦ g ≫ f)) :
    Function.Bijective (fun g : A ⟶ X ↦ g ≫ f) :=
  bijective_postcomp_of_bijective (e.symm.homCongr (Iso.refl X))
    (e.symm.homCongr (Iso.refl Y)) (fun g ↦ by simp [Iso.homCongr]) h

variable [HasShift C ℤ]

/-- If the composition with `f` is bijective on morphisms from `P⟦-n⟧`, then the composition with
`f⟦n⟧` is bijective on morphisms from `P`. -/
private lemma bijective_postcomp_shift {P X Y : C} (f : X ⟶ Y) (n : ℤ)
    (h : Function.Bijective fun g : P⟦-n⟧ ⟶ X ↦ g ≫ f) :
    Function.Bijective fun g : P ⟶ X⟦n⟧ ↦ g ≫ f⟦n⟧' :=
  bijective_postcomp_of_bijective
    ((shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction.homEquiv P X)
    ((shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction.homEquiv P Y)
    (fun g ↦ ((shiftEquiv' C (-n) n (neg_add_cancel n)).toAdjunction.homEquiv_naturality_right
      g f).symm) h

end Transport

/-! ### Right and left admissible subcategories -/

section Admissible

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A full subcategory `A` of a pretriangulated category `C` is right admissible if it is strictly
full and triangulated and the inclusion of `A` into `C` has a right adjoint. -/
@[stacks 0FXD]
class IsRightAdmissible (A : ObjectProperty C) : Prop extends
  A.IsClosedUnderIsomorphisms, A.IsTriangulated, A.ι.IsLeftAdjoint

/-- A full subcategory `A` of a pretriangulated category `C` is left admissible if it is strictly
full and triangulated and the inclusion of `A` into `C` has a left adjoint. -/
@[stacks 0FXD]
class IsLeftAdmissible (A : ObjectProperty C) : Prop extends
  A.IsClosedUnderIsomorphisms, A.IsTriangulated, A.ι.IsRightAdjoint

section RightOrthogonal

variable (A : ObjectProperty C) [A.IsStableUnderShift ℤ] {T : Triangle C}

/-- If the third object of a distinguished triangle lies in `Aᗮ`, then the composition with the
first morphism is bijective on morphisms from the objects of `A`. This is one direction of [Stacks,
Tag 0CQQ]. -/
private lemma bijective_postcomp_mor₁_of_rightOrthogonal (hT : T ∈ distTriang C)
    (hT₃ : A.rightOrthogonal T.obj₃) {W : C} (hW : A W) :
    Function.Bijective fun g : W ⟶ T.obj₁ ↦ g ≫ T.mor₁ := by
  have hker : ∀ g : W ⟶ T.obj₁, g ≫ T.mor₁ = 0 → g = 0 := by
    intro g hg
    obtain ⟨g', hg'⟩ := Triangle.coyoneda_exact₂ T.invRotate (inv_rot_of_distTriang T hT) g hg
    have h₃ : A.rightOrthogonal (T.obj₃⟦(-1 : ℤ)⟧) := A.rightOrthogonal.le_shift (-1) _ hT₃
    have hg'' : g' = 0 := h₃ g' hW
    rw [hg', hg'']
    exact zero_comp
  refine ⟨fun g₁ g₂ hg ↦ ?_, fun k ↦ ?_⟩
  · have hg' : g₁ ≫ T.mor₁ = g₂ ≫ T.mor₁ := hg
    rw [← sub_eq_zero]
    exact hker _ (by rw [Preadditive.sub_comp, hg', sub_self])
  · obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₂ T hT k (hT₃ (k ≫ T.mor₂) hW)
    exact ⟨g, hg.symm⟩

/-- If the composition with the first morphism of a distinguished triangle is bijective on morphisms
from the objects of `A`, then the third object lies in `Aᗮ`. This is the other direction of [Stacks,
Tag 0CQQ]. -/
private lemma rightOrthogonal_obj₃_of_bijective (hT : T ∈ distTriang C)
    (h : ∀ ⦃W : C⦄, A W → Function.Bijective fun g : W ⟶ T.obj₁ ↦ g ≫ T.mor₁) :
    A.rightOrthogonal T.obj₃ := by
  intro W k hW
  have hW' : A (W⟦(-1 : ℤ)⟧) := A.le_shift (-1) W hW
  have h₁ : k ≫ T.mor₃ = 0 := by
    refine (bijective_postcomp_shift T.mor₁ 1 (h hW')).1 ?_
    dsimp only
    rw [zero_comp, Category.assoc, comp_distTriang_mor_zero₃₁ T hT, comp_zero]
  obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ T hT k h₁
  obtain ⟨g', hg'⟩ := (h hW).2 g
  dsimp only at hg'
  rw [hg, ← hg', Category.assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero]

/-- Let `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` be a distinguished triangle with `X₁` in `A`, `X₂` in `ᗮ(Aᗮ)` and
`X₃` in `Aᗮ`. Then `X₃` is zero. -/
private lemma isZero_obj₃_of_leftOrthogonal_obj₂ (hT : T ∈ distTriang C) (hT₁ : A T.obj₁)
    (hT₂ : A.rightOrthogonal.leftOrthogonal T.obj₂) (hT₃ : A.rightOrthogonal T.obj₃) :
    IsZero T.obj₃ := by
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ T hT (𝟙 _)
    (by rw [hT₂ T.mor₂ hT₃, zero_comp])
  rw [IsZero.iff_id_eq_zero, hg, hT₃ g (A.le_shift 1 _ hT₁), comp_zero]

end RightOrthogonal

/-- Let `C` be a pretriangulated category and `A` a full subcategory that is stable under shifts.
The inclusion of `A` has a right adjoint if and only if every object `X` of `C` has a distinguished
triangle `A' ⟶ X ⟶ B ⟶ A'⟦1⟧` with `A'` in `A` and `B` in `Aᗮ`. In this case `A` is saturated, and
the objects isomorphic to one of `A` are those of `ᗮ(Aᗮ)`. -/
@[stacks 0CQS]
theorem isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated
    (A : ObjectProperty C) [A.IsStableUnderShift ℤ] :
    (A.ι.IsLeftAdjoint ↔ A.extensionProduct A.rightOrthogonal = ⊤) ∧
      (A.extensionProduct A.rightOrthogonal = ⊤ →
        A.IsSaturated ∧ A.isoClosure = A.rightOrthogonal.leftOrthogonal) := by
  refine ⟨⟨fun _ ↦ ?_, fun htop ↦ ?_⟩, fun htop ↦ ?_⟩
  · have adj := Adjunction.ofIsLeftAdjoint A.ι
    rw [eq_top_iff]
    intro X _
    obtain ⟨B, g, h, hT⟩ := distinguished_cocone_triangle (adj.counit.app X)
    refine ⟨_, B, adj.counit.app X, g, h, hT, (A.ι.rightAdjoint.obj X).property,
      rightOrthogonal_obj₃_of_bijective A hT (fun W hW ↦ ?_)⟩
    exact ((A.fullyFaithfulι.homEquiv (X := (⟨W, hW⟩ : A.FullSubcategory))
      (Y := A.ι.rightAdjoint.obj X)).symm.trans (adj.homEquiv _ X).symm).bijective
  · choose Y Z a b c hT hY hZ using fun X ↦ le_of_eq htop.symm X trivial
    refine isLeftAdjoint_of_bijective_postcomp A.ι (fun X ↦ ⟨Y X, hY X⟩) a (fun X S ↦ ?_)
    exact (bijective_postcomp_mor₁_of_rightOrthogonal A (hT X) (hZ X) S.property).comp
      A.fullyFaithfulι.homEquiv.bijective
  · have hiso : A.isoClosure = A.rightOrthogonal.leftOrthogonal := by
      refine le_antisymm ((isoClosure_le_iff _ _).2 (le_leftOrthogonal_rightOrthogonal A))
        (fun X hX ↦ ?_)
      obtain ⟨Y, Z, u, v, w, hT, hY, hZ⟩ := le_of_eq htop.symm X trivial
      have : IsIso (Triangle.mk u v w).mor₁ := (Triangle.isZero₃_iff_isIso₁ _ hT).1
        (isZero_obj₃_of_leftOrthogonal_obj₂ A hT hY hX hZ)
      exact ⟨Y, hY, ⟨(asIso (Triangle.mk u v w).mor₁).symm⟩⟩
    have : A.isoClosure.IsStableUnderRetracts :=
      hiso ▸ (isStableUnderRetracts_rightOrthogonal_and_leftOrthogonal A.rightOrthogonal).2
    exact ⟨isSaturated_of_isStableUnderRetracts_isoClosure A, hiso⟩

section LeftOrthogonal

variable (B : ObjectProperty C)

/-- If `ᗮB ⋆ B` is `C`, then every object `X` has a distinguished triangle `A ⟶ X ⟶ Z ⟶ A⟦1⟧` with
`A` in `ᗮB` and `Z` in `B`. -/
private lemma exists_distTriang_of_extensionProduct_eq_top
    (htop : B.leftOrthogonal.extensionProduct B = ⊤) (X : C) :
    ∃ (A Z : C) (u : A ⟶ X) (v : X ⟶ Z) (w : Z ⟶ A⟦(1 : ℤ)⟧),
      Triangle.mk u v w ∈ distTriang C ∧ B.leftOrthogonal A ∧ B Z :=
  (B.leftOrthogonal.extensionProduct_iff B X).1 (htop.ge X trivial)

variable [B.IsStableUnderShift ℤ] {T : Triangle C}

/-- If the first object of a distinguished triangle lies in `ᗮB`, then the composition with the
second morphism is bijective on morphisms to the objects of `B`. This is one direction of [Stacks,
Tag 0H0M]. -/
private lemma bijective_precomp_mor₂_of_leftOrthogonal (hT : T ∈ distTriang C)
    (hT₁ : B.leftOrthogonal T.obj₁) {W : C} (hW : B W) :
    Function.Bijective fun g : T.obj₃ ⟶ W ↦ T.mor₂ ≫ g := by
  have hW' : B.leftOrthogonal.trW.isLocal W := by
    rw [isLocal_trW]
    exact le_rightOrthogonal_leftOrthogonal B W hW
  exact hW' T.mor₂ (trW.mk' _ hT hT₁)

/-- If the composition with the second morphism of a distinguished triangle is bijective on
morphisms to the objects of `B`, then the first object lies in `ᗮB`. This is the other direction of
[Stacks, Tag 0H0M]. -/
private lemma leftOrthogonal_obj₁_of_bijective (hT : T ∈ distTriang C)
    (h : ∀ ⦃W : C⦄, B W → Function.Bijective fun g : T.obj₃ ⟶ W ↦ T.mor₂ ≫ g) :
    B.leftOrthogonal T.obj₁ := by
  intro W k hW
  have h₁ : T.mor₃ ≫ k⟦(1 : ℤ)⟧' = 0 := (h (B.le_shift 1 W hW)).1 (by
    dsimp only
    rw [comp_zero, ← Category.assoc, comp_distTriang_mor_zero₂₃ T hT, zero_comp])
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ T.rotate.rotate
    (rot_of_distTriang _ (rot_of_distTriang _ hT)) (k⟦(1 : ℤ)⟧') h₁
  have hbij : Function.Bijective fun g : T.obj₃⟦(1 : ℤ)⟧ ⟶ W⟦(1 : ℤ)⟧ ↦ T.mor₂⟦(1 : ℤ)⟧' ≫ g :=
    (Adjunction.map_comp_bijective_iff (shiftEquiv C (1 : ℤ)).toAdjunction T.mor₂ _).2
      (h (B.le_shift (-1) _ (B.le_shift 1 W hW)))
  obtain ⟨g', hg'⟩ := hbij.2 g
  refine (shiftFunctor C (1 : ℤ)).map_injective ?_
  rw [Functor.map_zero, hg, ← hg']
  change (-(T.mor₁⟦(1 : ℤ)⟧')) ≫ T.mor₂⟦(1 : ℤ)⟧' ≫ g' = 0
  rw [Preadditive.neg_comp, ← Functor.map_comp_assoc, comp_distTriang_mor_zero₁₂ T hT,
    Functor.map_zero, zero_comp, neg_zero]

/-- Let `X₁ ⟶ X₂ ⟶ X₃ ⟶ X₁⟦1⟧` be a distinguished triangle with `X₁` in `ᗮB`, `X₂` in `(ᗮB)ᗮ` and
`X₃` in `B`. Then `X₁` is zero. -/
private lemma isZero_obj₁_of_rightOrthogonal_obj₂ (hT : T ∈ distTriang C)
    (hT₁ : B.leftOrthogonal T.obj₁) (hT₂ : B.leftOrthogonal.rightOrthogonal T.obj₂)
    (hT₃ : B T.obj₃) : IsZero T.obj₁ := by
  have hmor₁ : T.mor₁ = 0 := hT₂ T.mor₁ hT₁
  have : Epi T.mor₃ := T.rotate.epi₂ (rot_of_distTriang _ hT) (by
    change -(T.mor₁⟦(1 : ℤ)⟧') = 0
    rw [hmor₁, Functor.map_zero, neg_zero])
  have := isSplitEpi_of_epi T.mor₃
  have hsec : section_ T.mor₃ = 0 := B.leftOrthogonal.le_shift 1 _ hT₁ _ hT₃
  have hzero : IsZero (T.obj₁⟦(1 : ℤ)⟧) := (IsZero.iff_id_eq_zero _).2 (by
    rw [← IsSplitEpi.id T.mor₃, hsec, zero_comp])
  exact (T.isZero₁_iff hT).2 ⟨hmor₁, hzero.eq_zero_of_tgt _⟩

end LeftOrthogonal

/-- Let `C` be a pretriangulated category and `B` a full subcategory that is stable under shifts.
The inclusion of `B` has a left adjoint if and only if every object `X` of `C` has a distinguished
triangle `A ⟶ X ⟶ B' ⟶ A⟦1⟧` with `A` in `ᗮB` and `B'` in `B`. In this case `B` is saturated, and
the objects isomorphic to one of `B` are those of `(ᗮB)ᗮ`. -/
@[stacks 0CQT]
theorem isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated
    (B : ObjectProperty C) [B.IsStableUnderShift ℤ] :
    (B.ι.IsRightAdjoint ↔ B.leftOrthogonal.extensionProduct B = ⊤) ∧
      (B.leftOrthogonal.extensionProduct B = ⊤ →
        B.IsSaturated ∧ B.isoClosure = B.leftOrthogonal.rightOrthogonal) := by
  refine ⟨⟨fun _ ↦ ?_, fun htop ↦ ?_⟩, fun htop ↦ ?_⟩
  · have adj := Adjunction.ofIsRightAdjoint B.ι
    rw [eq_top_iff]
    intro X _
    obtain ⟨A, f, w, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app X)
    exact ⟨A, _, f, adj.unit.app X, w, hT, leftOrthogonal_obj₁_of_bijective B hT
      (fun W hW ↦ bijective_precomp_unit adj B.fullyFaithfulι X ⟨W, hW⟩),
      (B.ι.leftAdjoint.obj X).property⟩
  · choose A Z u v w hT hA hZ using exists_distTriang_of_extensionProduct_eq_top B htop
    refine isRightAdjoint_of_bijective_precomp B.ι (fun X ↦ ⟨Z X, hZ X⟩) v (fun X S ↦ ?_)
    exact (bijective_precomp_mor₂_of_leftOrthogonal B (hT X) (hA X) S.property).comp
      B.fullyFaithfulι.homEquiv.bijective
  · have hiso : B.isoClosure = B.leftOrthogonal.rightOrthogonal := by
      refine le_antisymm ((isoClosure_le_iff _ _).2 (le_rightOrthogonal_leftOrthogonal B))
        (fun X hX ↦ ?_)
      obtain ⟨A, B', u, v, w, hT, hA, hB'⟩ := exists_distTriang_of_extensionProduct_eq_top B htop X
      set T : Triangle C := Triangle.mk u v w
      have : IsIso T.mor₂ := (T.isZero₁_iff_isIso₂ hT).1
        (isZero_obj₁_of_rightOrthogonal_obj₂ B hT hA hX hB')
      exact ⟨B', hB', ⟨asIso T.mor₂⟩⟩
    have : B.isoClosure.IsStableUnderRetracts :=
      hiso ▸ (isStableUnderRetracts_rightOrthogonal_and_leftOrthogonal B.leftOrthogonal).1
    exact ⟨isSaturated_of_isStableUnderRetracts_isoClosure B, hiso⟩

/-! ### Semiorthogonal decompositions and Verdier quotients -/

/-- If `A` lies in `ᗮB` and `A ⋆ B` is `C`, then `ᗮB` lies in `A`. -/
private lemma leftOrthogonal_le_of_extensionProduct (A B : ObjectProperty C)
    [A.IsClosedUnderIsomorphisms] [A.IsStableUnderShift ℤ] (hAB : A ≤ B.leftOrthogonal)
    (hext : A.extensionProduct B = ⊤) :
    B.leftOrthogonal ≤ A := by
  intro X hX
  obtain ⟨A', B', f, g, h, hT, hA', hB'⟩ : A.extensionProduct B X := by rw [hext]; trivial
  obtain ⟨φ, hφ⟩ := Triangle.yoneda_exact₃ _ hT (𝟙 B') (by simpa using hX g hB')
  have hφ0 : φ = 0 := hAB _ (A.le_shift (1 : ℤ) _ hA') φ hB'
  have hz : IsZero B' := by
    rw [IsZero.iff_id_eq_zero, hφ, hφ0, comp_zero]
  have : IsIso f := (Triangle.isZero₃_iff_isIso₁ _ hT).1 hz
  exact A.prop_of_iso (asIso f) hA'

/-- If `A` lies in `ᗮB` and `A ⋆ B` is `C`, then `A = ᗮB` and `B = Aᗮ`. -/
private lemma eq_of_extensionProduct (A B : ObjectProperty C) [A.IsClosedUnderIsomorphisms]
    [B.IsClosedUnderIsomorphisms] [A.IsStableUnderShift ℤ] [B.IsStableUnderShift ℤ]
    (hAB : A ≤ B.leftOrthogonal) (hext : A.extensionProduct B = ⊤) :
    A = B.leftOrthogonal ∧ B = A.rightOrthogonal := by
  have hA : A = B.leftOrthogonal :=
    le_antisymm hAB (leftOrthogonal_le_of_extensionProduct A B hAB hext)
  refine ⟨hA, ?_⟩
  have hext' : B.leftOrthogonal.extensionProduct B = ⊤ := by rw [← hA]; exact hext
  have hiso :=
    ((isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated B).2
      hext').2
  rw [B.isoClosure_eq_self] at hiso
  rw [hA]
  exact hiso

/-- For full subcategories `A` and `B` closed under isomorphisms and shifts these are equivalent:
`A` is right admissible and `B = A^⊥`; `B` is left admissible and `A = ^⊥B`; there are no nonzero
morphisms from `A` to `B`, and every object is an extension of one of `B` by one of `A` ([Stacks,
Tag 0H0P]). -/
private lemma tfae_admissible_aux (A B : ObjectProperty C) [A.IsClosedUnderIsomorphisms]
    [B.IsClosedUnderIsomorphisms] [A.IsStableUnderShift ℤ] [B.IsStableUnderShift ℤ] :
    [A.IsRightAdmissible ∧ B = A.rightOrthogonal,
      B.IsLeftAdmissible ∧ A = B.leftOrthogonal,
      A ≤ B.leftOrthogonal ∧ A.extensionProduct B = ⊤].TFAE := by
  tfae_have 1 → 3 := by
    rintro ⟨_, hB⟩
    rw [hB]
    exact ⟨le_leftOrthogonal_rightOrthogonal A,
      (isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated A).1.1
        inferInstance⟩
  tfae_have 2 → 3 := by
    rintro ⟨_, hA⟩
    refine ⟨hA.le, ?_⟩
    rw [hA]
    exact (isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated B).1.1
      inferInstance
  tfae_have 3 → 1 := by
    rintro ⟨hAB, hext⟩
    obtain ⟨hA, hB⟩ := eq_of_extensionProduct A B hAB hext
    have : A.IsTriangulated := by rw [hA]; infer_instance
    have : A.ι.IsLeftAdjoint :=
      (isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated A).1.2
        (by rw [← hB]; exact hext)
    exact ⟨⟨⟩, hB⟩
  tfae_have 3 → 2 := by
    rintro ⟨hAB, hext⟩
    obtain ⟨hA, hB⟩ := eq_of_extensionProduct A B hAB hext
    have : B.IsTriangulated := by rw [hB]; infer_instance
    have : B.ι.IsRightAdjoint :=
      (isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated B).1.2
        (by rw [← hA]; exact hext)
    exact ⟨⟨⟩, hA⟩
  tfae_finish

/-- If `A ⋆ B` is `C`, then the functor from `A` to the quotient `C/B` is essentially surjective. -/
private lemma essSurj_ι_comp (A B : ObjectProperty C) (hext : A.extensionProduct B = ⊤)
    {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization B.trW] :
    (A.ι ⋙ L).EssSurj where
  mem_essImage Z := by
    have := Localization.essSurj L B.trW
    obtain ⟨A', B', f, g, h, hT, hA', hB'⟩ :
        A.extensionProduct B (L.objPreimage Z) := by rw [hext]; trivial
    have : IsIso (L.map f) := Localization.inverts L B.trW f ⟨B', g, h, hT, hB'⟩
    exact ⟨⟨A', hA'⟩, ⟨asIso (L.map f) ≪≫ L.objObjPreimageIso Z⟩⟩

/-- If `A` lies in `ᗮB`, then the quotient functor `C ⥤ C/B` is bijective on morphisms from the
objects of `A`. -/
private lemma map_bijective_of_le [IsTriangulated C] (A B : ObjectProperty C)
    [B.IsTriangulated]
    (hAB : A ≤ B.leftOrthogonal)
    {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization B.trW]
    (X : A.FullSubcategory) (Y : C) :
    Function.Bijective (L.map : (X.obj ⟶ Y) → _) :=
  leftOrthogonal.map_bijective_of_isTriangulated (hAB _ X.property) L Y

/-- If `A` lies in `ᗮB` and `A ⋆ B` is `C`, then `A` is equivalent to `C/B`. -/
@[sga "4½ Etat_0 4.2.3" "(b), special case"]
private lemma isEquivalence_ι_comp [IsTriangulated C] (A B : ObjectProperty C)
    [B.IsTriangulated]
    (hAB : A ≤ B.leftOrthogonal) (hext : A.extensionProduct B = ⊤)
    {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization B.trW] :
    (A.ι ⋙ L).IsEquivalence :=
  isEquivalence_ι_comp_of_map_bijective L
    (fun X Y ↦ map_bijective_of_le A B hAB L X Y.obj) (essSurj_ι_comp A B hext L)

/-- If `A` lies in `ᗮB`, then a right adjoint of the inclusion of `A` inverts the morphisms whose
cone lies in `B`. -/
private lemma isInvertedBy_of_adjunction (A B : ObjectProperty C) [B.IsTriangulated]
    (hAB : A ≤ B.leftOrthogonal) {R : C ⥤ A.FullSubcategory} (adj : A.ι ⊣ R) :
    B.trW.IsInvertedBy R := by
  intro X Y f hf
  rw [isIso_iff_yoneda_map_bijective]
  intro T
  have hT : B.trW.isColocal T.obj := by
    rw [isColocal_trW]
    exact hAB _ T.property
  exact bijective_postcomp_of_bijective (adj.homEquiv T X) (adj.homEquiv T Y)
    (fun g ↦ (adj.homEquiv_naturality_right g f).symm) (hT f hf)

/-- If `A` lies in `ᗮB`, then a right adjoint of the inclusion of `A` factors through `C/B`. -/
private lemma exists_adjunction_ι (A B : ObjectProperty C) [B.IsTriangulated]
    (hAB : A ≤ B.leftOrthogonal) [A.ι.IsLeftAdjoint]
    {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization B.trW] :
    ∃ G : Q ⥤ A.FullSubcategory, Nonempty (A.ι ⊣ L ⋙ G) := by
  have adj := Adjunction.ofIsLeftAdjoint A.ι
  have hR := isInvertedBy_of_adjunction A B hAB adj
  exact ⟨Localization.lift _ hR L,
    ⟨Adjunction.ofNatIsoRight adj (Localization.fac _ hR L).symm⟩⟩

/-- If `A ⋆ B` is `C`, then the functor from `B` to the quotient `C/A` is essentially surjective. -/
private lemma essSurj_ι_comp' (A B : ObjectProperty C) [A.IsStableUnderShift ℤ]
    (hext : A.extensionProduct B = ⊤)
    {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization A.trW] :
    (B.ι ⋙ L).EssSurj where
  mem_essImage Z := by
    have := Localization.essSurj L A.trW
    obtain ⟨A', B', f, g, h, hT, hA', hB'⟩ :
        A.extensionProduct B (L.objPreimage Z) := by rw [hext]; trivial
    have : IsIso (L.map g) := Localization.inverts L A.trW g
      ⟨A'⟦(1 : ℤ)⟧, h, -(f⟦(1 : ℤ)⟧'), rot_of_distTriang _ hT, A.le_shift (1 : ℤ) _ hA'⟩
    exact ⟨⟨B', hB'⟩, ⟨(asIso (L.map g)).symm ≪≫ L.objObjPreimageIso Z⟩⟩

/-- If `B` lies in `Aᗮ`, then the quotient functor `C ⥤ C/A` is bijective on morphisms to the
objects of `B`. -/
private lemma map_bijective_of_le' [IsTriangulated C] (A B : ObjectProperty C)
    [A.IsTriangulated]
    (hBA : B ≤ A.rightOrthogonal)
    {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization A.trW]
    (X : C) (Y : B.FullSubcategory) :
    Function.Bijective (L.map : (X ⟶ Y.obj) → _) :=
  rightOrthogonal.map_bijective_of_isTriangulated (hBA _ Y.property) L X

/-- If `B` lies in `Aᗮ` and `A ⋆ B` is `C`, then `B` is equivalent to `C/A`. -/
@[sga "4½ Etat_0 4.2.3" "(b), special case"]
private lemma isEquivalence_ι_comp' [IsTriangulated C] (A B : ObjectProperty C)
    [A.IsTriangulated]
    (hBA : B ≤ A.rightOrthogonal) (hext : A.extensionProduct B = ⊤)
    {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization A.trW] :
    (B.ι ⋙ L).IsEquivalence :=
  isEquivalence_ι_comp_of_map_bijective L
    (fun X Y ↦ map_bijective_of_le' A B hBA L X.obj Y) (essSurj_ι_comp' A B hext L)

/-- If `B` lies in `Aᗮ`, then a left adjoint of the inclusion of `B` inverts the morphisms whose
cone lies in `A`. -/
private lemma isInvertedBy_of_adjunction' (A B : ObjectProperty C) [A.IsTriangulated]
    (hBA : B ≤ A.rightOrthogonal) {F : C ⥤ B.FullSubcategory} (adj : F ⊣ B.ι) :
    A.trW.IsInvertedBy F := by
  intro X Y f hf
  rw [isIso_iff_coyoneda_map_bijective]
  intro T
  have hT : A.trW.isLocal T.obj := by
    rw [isLocal_trW]
    exact hBA _ T.property
  have key : (fun (x : F.obj Y ⟶ T) ↦ F.map f ≫ x) =
      (adj.homEquiv X T).symm ∘ (fun (y : Y ⟶ B.ι.obj T) ↦ f ≫ y) ∘ (adj.homEquiv Y T) := by
    funext x
    simp only [Function.comp_apply, ← Adjunction.homEquiv_naturality_left,
      Equiv.symm_apply_apply]
  rw [key]
  exact (adj.homEquiv X T).symm.bijective.comp ((hT f hf).comp (adj.homEquiv Y T).bijective)

/-- If `B` lies in `Aᗮ`, then a left adjoint of the inclusion of `B` factors through `C/A`. -/
private lemma exists_adjunction_ι' (A B : ObjectProperty C) [A.IsTriangulated]
    (hBA : B ≤ A.rightOrthogonal) [B.ι.IsRightAdjoint]
    {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization A.trW] :
    ∃ G : Q ⥤ B.FullSubcategory, Nonempty (L ⋙ G ⊣ B.ι) := by
  have adj := Adjunction.ofIsRightAdjoint B.ι
  have hF := isInvertedBy_of_adjunction' A B hBA adj
  exact ⟨Localization.lift _ hF L,
    ⟨Adjunction.ofNatIsoLeft adj (Localization.fac _ hF L).symm⟩⟩

/-- Let `C` be a triangulated category, and let `A` and `B` be strictly full subcategories that are
stable under shifts. The following are equivalent: (1) `A` is right admissible and `B = Aᗮ`; (2) `B`
is left admissible and `A = ᗮB`; (3) every morphism from an object of `A` to one of `B` is zero, and
every object `X` has a distinguished triangle `A' ⟶ X ⟶ B' ⟶ A'⟦1⟧` with `A'` in `A` and `B'` in
`B`. In this case, `A` is equivalent to `C/B` and a right adjoint of the inclusion of `A` factors
through `C/B`; and `B` is equivalent to `C/A` and a left adjoint of the inclusion of `B` factors
through `C/A`. -/
@[stacks 0H0P, sga "4½ Etat_0 2.6.6"]
theorem tfae_isRightAdmissible_isLeftAdmissible_extensionProduct_and_isEquivalence_ι_comp
    [IsTriangulated C] (A B : ObjectProperty C) [A.IsClosedUnderIsomorphisms]
    [B.IsClosedUnderIsomorphisms] [A.IsStableUnderShift ℤ] [B.IsStableUnderShift ℤ] :
    [A.IsRightAdmissible ∧ B = A.rightOrthogonal,
      B.IsLeftAdmissible ∧ A = B.leftOrthogonal,
      A ≤ B.leftOrthogonal ∧ A.extensionProduct B = ⊤].TFAE ∧
    (A ≤ B.leftOrthogonal → A.extensionProduct B = ⊤ →
      (∀ {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization B.trW],
          (A.ι ⋙ L).IsEquivalence ∧
            ∃ G : Q ⥤ A.FullSubcategory, Nonempty (A.ι ⊣ L ⋙ G)) ∧
      (∀ {Q : Type w} [Category.{w'} Q] (L : C ⥤ Q) [L.IsLocalization A.trW],
          (B.ι ⋙ L).IsEquivalence ∧
            ∃ G : Q ⥤ B.FullSubcategory, Nonempty (L ⋙ G ⊣ B.ι))) := by
  refine ⟨tfae_admissible_aux A B, fun hAB hext ↦ ?_⟩
  obtain ⟨hA, hB⟩ := eq_of_extensionProduct A B hAB hext
  have : A.IsTriangulated := by rw [hA]; infer_instance
  have : B.IsTriangulated := by rw [hB]; infer_instance
  have : A.ι.IsLeftAdjoint :=
    (isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated A).1.2
      (by rw [← hB]; exact hext)
  have : B.ι.IsRightAdjoint :=
    (isRightAdjoint_ι_iff_extensionProduct_leftOrthogonal_self_eq_top_and_isSaturated B).1.2
      (by rw [← hA]; exact hext)
  have hBA := le_rightOrthogonal_of_le_leftOrthogonal hAB
  constructor
  · intro Q _ L _
    exact ⟨isEquivalence_ι_comp A B hAB hext L, exists_adjunction_ι A B hAB L⟩
  · intro Q _ L _
    exact ⟨isEquivalence_ι_comp' A B hBA hext L, exists_adjunction_ι' A B hBA L⟩

end Admissible

end CategoryTheory.ObjectProperty

open CategoryTheory CategoryTheory.Pretriangulated CategoryTheory.Limits

namespace DCAG.Triangulated.RightOrthogonal

variable {C : Type*} [Category C] [HasShift C ℤ] [Preadditive C] [HasZeroObject C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A full subcategory, given by a property `P` of objects, is invariant under all shifts if `A⟦n⟧`
is isomorphic to an object of the subcategory for every `n` and every object `A` of the
subcategory. -/
def InvariantUnderAllShifts (P : C → Prop) : Prop :=
  ∀ (n : ℤ) (A : C), P A →
    ∃ B : C, P B ∧ Nonempty (((shiftFunctor C n).obj A) ≅ B)

/-- The object `Z` lies in the right orthogonal of the full subcategory given by `P` if every
morphism from an object of the subcategory to `Z` is zero. -/
@[sga "4½ Etat_0 2.6.2"]
def InRightOrthogonal (P : C → Prop) (Z : C) : Prop :=
  ∀ (A : C), P A → ∀ (g : A ⟶ Z), g = 0

/-- Let `A` be a full subcategory of a pretriangulated category that is invariant under all shifts,
and let `X ⟶ Y ⟶ Z ⟶ X⟦1⟧` be a distinguished triangle. Then `Z` lies in `Aᗮ` if and only if
`Hom(A', X) ⟶ Hom(A', Y)` is bijective for every object `A'` of `A`. -/
@[stacks 0CQQ]
theorem inRightOrthogonal_iff_postcomp_bijective
    (P : C → Prop) (hP : InvariantUnderAllShifts P)
    (T : Triangle C) (hT : T ∈ distinguishedTriangles) :
    InRightOrthogonal P T.obj₃ ↔
      ∀ (A : C), P A → Function.Bijective (fun g : A ⟶ T.obj₁ ↦ g ≫ T.mor₁) := by
  let A : ObjectProperty C := P
  have : A.isoClosure.IsStableUnderShift ℤ := ⟨fun n ↦ ⟨fun X ⟨Y, hY, ⟨e⟩⟩ ↦
    have ⟨Z, hZ, ⟨e'⟩⟩ := hP n Y hY
    ⟨Z, hZ, ⟨(shiftFunctor C n).mapIso e ≪≫ e'⟩⟩⟩⟩
  have hiff : A.isoClosure.rightOrthogonal T.obj₃ ↔ InRightOrthogonal P T.obj₃ := by
    refine ⟨fun h X hX g ↦ h g (A.le_isoClosure X hX), fun h X g ⟨Y, hY, ⟨e⟩⟩ ↦ ?_⟩
    rw [← cancel_epi e.inv, h Y hY (e.inv ≫ g), comp_zero]
  refine ⟨fun h X hX ↦ ObjectProperty.bijective_postcomp_mor₁_of_rightOrthogonal A.isoClosure hT
    (hiff.2 h) (A.le_isoClosure X hX), fun h ↦ hiff.1 ?_⟩
  exact ObjectProperty.rightOrthogonal_obj₃_of_bijective A.isoClosure hT fun X ⟨Y, hY, ⟨e⟩⟩ ↦
    ObjectProperty.bijective_postcomp_of_iso T.mor₁ e (h Y hY)

end DCAG.Triangulated.RightOrthogonal

end
