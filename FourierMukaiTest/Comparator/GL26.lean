/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Coproduct
import FourierMukai.CategoricalPreliminaries.EssentiallyDense
import FourierMukai.CategoricalPreliminaries.Mates.AdjointEquivalenceBicategory
import FourierMukai.CategoricalPreliminaries.Mates.AdjointTripleExtension
import FourierMukai.CategoricalPreliminaries.Mates.AdjunctionUnits
import FourierMukai.CategoricalPreliminaries.Mates.AdjunctionUnitsBicategory
import FourierMukai.CategoricalPreliminaries.Mates.Bicategory
import FourierMukai.CategoricalPreliminaries.Mates.Calculus
import FourierMukai.CategoricalPreliminaries.Mates.Double
import FourierMukai.CategoricalPreliminaries.Mates.NonInvertibleMate
import FourierMukai.CategoricalPreliminaries.Thickness
import FourierMukai.CategoricalPreliminaries.Triangulated
import FourierMukai.CategoricalPreliminaries.TwoCategory.Translation
import FourierMukai.CategoricalPreliminaries.TwoCategory.Transadjunction
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.FullyFaithful
import FourierMukai.Mates.BetaPasting
import FourierMukai.Mates.ThetaPasting

/-!
# The solution of the comparator for [GL26]

The statements of `Preprints/GL26.lean`, with the same names, each proved by one application of
the library's tagged theorem.  Lake's comparator (`comparator/GL26.json`) checks that the two
agree and that the proofs use the three standard axioms only.
-/

namespace GL26

section

open RelativeFM
open CategoryTheory CategoryTheory.Limits
universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]

/-- **Lemma 2.3(1)**, strict fullness, by `RelativeFM.NatTrans.isClosedUnderIsomorphisms_isIso_app`. -/
theorem lem_subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts_strictly_full
    {F G : C ⥤ D} (η : F ⟶ G) :
    ObjectProperty.IsClosedUnderIsomorphisms (fun X : C ↦ IsIso (η.app X)) :=
  RelativeFM.NatTrans.isClosedUnderIsomorphisms_isIso_app η

/-- **Lemma 2.3(1)**, coproducts, by `RelativeFM.isIso_app_coproduct`. -/
theorem lem_subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts_coproducts
    {F G : C ⥤ D} (η : F ⟶ G) {I : Type w} (A : I → C) [HasCoproduct A]
    [PreservesColimit (Discrete.functor A) F] [PreservesColimit (Discrete.functor A) G]
    [∀ i, IsIso (η.app (A i))] : IsIso (η.app (∐ A)) :=
  RelativeFM.isIso_app_coproduct η A

/-- **Lemma 2.3(1)**, cofactors, by `RelativeFM.NatTrans.isIso_app_of_isIso_coproduct`. -/
theorem lem_subcat_wher_nat_is_iso_is_closed_under_coprod_and_cofacts_cofactors
    [HasZeroMorphisms D] {F G : C ⥤ D} (η : F ⟶ G) {I : Type w} (A : I → C) [HasCoproduct A]
    [PreservesColimit (Discrete.functor A) F] [PreservesColimit (Discrete.functor A) G]
    [IsIso (η.app (∐ A))] (i : I) : IsIso (η.app (A i)) :=
  RelativeFM.NatTrans.isIso_app_of_isIso_coproduct η A i

end

section

open RelativeFM RelativeFM.Trinatural
open CategoryTheory CategoryTheory.Limits
universe w v₁ v₂ u₁ u₂
variable {C : Type u₁} [Category.{v₁} C]
  {D : Type u₂} [Category.{v₂} D]
variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] [G.IsTriangulated] in
/-- **Lemma 2.3(2)**, by `RelativeFM.Trinatural.isIso_app_coprod`. -/
theorem lem_subcat_where_trinat_is_iso_is_localizing_coproducts
    (η : Trinatural F G) {I : Type w} (A : I → C)
    [HasCoproduct A]
    [PreservesColimit (Discrete.functor A) F]
    [PreservesColimit (Discrete.functor A) G]
    (h : ∀ i, IsIso (η.toNatTrans.app (A i))) :
    IsIso (η.toNatTrans.app (∐ A)) :=
  RelativeFM.Trinatural.isIso_app_coprod
    (C := C) (D := D) (F := F) (G := G) (η := η) (I := I) (A := A) (h := h)

end

section

open RelativeFM RelativeFM.Trinatural
open CategoryTheory Limits Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
variable [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

omit [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] [F.IsTriangulated] [G.IsTriangulated] in
/-- **Lemma 2.3(2)**, by `RelativeFM.Trinatural.isIso_app_of_isIso_app_biprod_left`. -/
theorem lem_subcat_where_trinat_is_iso_is_localizing_direct_summands (η : Trinatural F G) (X Y : C)
    [HasBinaryBiproduct X Y] (h : IsIso (η.toNatTrans.app (X ⊞ Y))) :
    IsIso (η.toNatTrans.app X) :=
  RelativeFM.Trinatural.isIso_app_of_isIso_app_biprod_left
    (C := C) (D := D) (F := F) (G := G) (η := η) (X := X) (Y := Y) (h := h)

end

section

open RelativeFM RelativeFM.Trinatural
open CategoryTheory Limits Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
  [Preadditive C] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]
variable (η : Trinatural F G)

/-- **Lemma 2.3(2)**, by `RelativeFM.Trinatural.isoLocus_isTriangulated`. -/
theorem lem_subcat_where_trinat_is_iso_is_localizing_triangulated : η.isoLocus.IsTriangulated :=
  RelativeFM.Trinatural.isoLocus_isTriangulated
    (C := C) (D := D) (F := F) (G := G) (η := η)

end

section

open RelativeFM RelativeFM.Trinatural
open CategoryTheory Limits Pretriangulated
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {D : Type u₂} {E : Type u₃}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E]
  [HasZeroObject D] [HasZeroObject E] [HasShift D ℤ] [HasShift E ℤ]
  [Preadditive D] [Preadditive E]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor E n).Additive]
  [Pretriangulated D] [Pretriangulated E]
variable {F G : D ⥤ E} [F.CommShift ℤ] [G.CommShift ℤ]
  [F.IsTriangulated] [G.IsTriangulated]

/-- **Lemma 2.3(3)**, by `RelativeFM.Trinatural.isIso_iff_of_precomp_isEssentiallyDense`. -/
theorem lem_prewhiskering_by_ess_dense_reflects_isos [HasZeroObject C] [HasShift C ℤ]
    [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    (L : C ⥤ D) [L.CommShift ℤ] [L.IsTriangulated] (hL : IsEssentiallyDense L)
    (η : Trinatural F G) :
    IsIso (show F ⟶ G from η.toNatTrans) ↔ ∀ X : C, IsIso (η.toNatTrans.app (L.obj X)) :=
  RelativeFM.Trinatural.isIso_iff_of_precomp_isEssentiallyDense
    (C := C) (D := D) (E := E) (F := F) (G := G) (L := L) (hL := hL) (η := η)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.2(1)**, by `RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂`. -/
theorem lem_mates_bijection1 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    adj₂.homEquiv₂ ((α_ r₁ g l₂).hom ≫ adj₁.homEquiv₁ α) =
      adj₁.homEquiv₁ (adj₂.homEquiv₂ α ≫ (α_ l₁ h r₂).hom) :=
  RelativeFM.Bicategorical.homEquiv₂_homEquiv₁_eq_homEquiv₁_homEquiv₂
    (B := B) (c := c) (d := d) (e := e) (f := f) (g := g) (h := h) (l₁ := l₁) (r₁ := r₁) (l₂ :=
    l₂) (r₂ := r₂) (adj₁ := adj₁) (adj₂ := adj₂) (α := α)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.2(2)**, by `RelativeFM.Bicategorical.mateEquiv_eq_homEquiv₁_homEquiv₂`. -/
theorem lem_mates_bijection2 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) :
    mateEquiv adj₁ adj₂ α = adj₁.homEquiv₁ (adj₂.homEquiv₂ α ≫ (α_ l₁ h r₂).hom) :=
  RelativeFM.Bicategorical.mateEquiv_eq_homEquiv₁_homEquiv₂
    (B := B) (c := c) (d := d) (e := e) (f := f) (g := g) (h := h) (l₁ := l₁) (r₁ := r₁) (l₂ :=
    l₂) (r₂ := r₂) (adj₁ := adj₁) (adj₂ := adj₂) (α := α)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.4**, by `RelativeFM.Bicategorical.mateEquiv_eq_tfae`. -/
theorem lem_morph_adj_1_3 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : r₁ ≫ g ⟶ h ≫ r₂) :
    List.TFAE [mateEquiv adj₁ adj₂ α = β, CounitSquare adj₁ adj₂ α β,
      UnitSquare adj₁ adj₂ α β] :=
  RelativeFM.Bicategorical.mateEquiv_eq_tfae
    (B := B) (c := c) (d := d) (e := e) (f := f) (g := g) (h := h) (l₁ := l₁) (r₁ := r₁) (l₂ :=
    l₂) (r₂ := r₂) (adj₁ := adj₁) (adj₂ := adj₂) (α := α) (β := β)

end

section

open RelativeFM
open CategoryTheory CategoryTheory.Functor
universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄
variable {C : Type u₁} {D : Type u₂} {E : Type u₃} {B : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} E] [Category.{v₄} B]
  {F : C ⥤ D} {G : D ⥤ C} {F' : E ⥤ B} {G' : B ⥤ E}
  {H : C ⥤ E} {K : D ⥤ B}

/-- **Lemma 7.4**, by `RelativeFM.mate_eq_tfae`. -/
theorem lem_morph_adj4 (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) (β : G ⋙ H ⟶ K ⋙ G') :
    List.TFAE [mate adj adj' α = β, CounitSquare adj adj' α β,
      UnitSquare adj adj' α β, HomLadder adj adj' α β] :=
  RelativeFM.mate_eq_tfae
    (C := C) (D := D) (E := E) (B := B) (F := F) (G := G) (F' := F') (G' := G') (H := H) (K :=
    K) (adj := adj) (adj' := adj') (α := α) (β := β)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d : B} {l : c ⟶ d} {r : d ⟶ c}

/-- **Remark 7.5(1)**, by `RelativeFM.Bicategorical.mateEquiv_id_eq_unit`. -/
theorem rem_unit_counit_is_mate_unit (adj : l ⊣ r) :
    mateEquiv (Bicategory.Adjunction.id c) adj (𝟙 (𝟙 c ≫ l)) = (λ_ (𝟙 c)).hom ≫ adj.unit :=
  RelativeFM.Bicategorical.mateEquiv_id_eq_unit
    (B := B) (c := c) (d := d) (l := l) (r := r) (adj := adj)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d : B} {l : c ⟶ d} {r : d ⟶ c}

/-- **Remark 7.5(1)**, by `RelativeFM.Bicategorical.mateEquiv_counit_eq_id`. -/
theorem rem_unit_counit_is_mate_counit (adj : l ⊣ r) :
    mateEquiv (Bicategory.Adjunction.id d) adj (adj.counit ≫ (λ_ (𝟙 d)).inv) = 𝟙 (𝟙 d ≫ r) :=
  RelativeFM.Bicategorical.mateEquiv_counit_eq_id
    (B := B) (c := c) (d := d) (l := l) (r := r) (adj := adj)

end

section

open RelativeFM
open CategoryTheory CategoryTheory.Functor
universe u

theorem rem_mate_of_iso_needs_not_be_iso :
    ∃ (C D : Type (u + 1)) (_ : Category.{u} C) (_ : Category.{u} D) (F : C ⥤ D) (G : D ⥤ C)
      (adj : F ⊣ G) (α : 𝟭 C ⋙ F ⟶ 𝟭 C ⋙ F),
      IsIso α ∧ ¬ IsIso (mate Adjunction.id adj α) :=
  RelativeFM.exists_isIso_not_isIso_mate

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {a b c d : B} {f₁ : a ⟶ c} {u₁ : c ⟶ a} {f₂ : b ⟶ d} {u₂ : d ⟶ b}
  {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c}

/-- **Lemma 7.6**, by `RelativeFM.Bicategorical.mateEquiv_trans_mateEquiv`. -/
theorem lem_taking_conjugates_is_taking_mates_twice
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : f₁ ⊣ u₁)
    (adj₄ : f₂ ⊣ u₂) :
    (mateEquiv adj₁ adj₂).trans (mateEquiv adj₄ adj₃) =
      conjugateEquiv (adj₁.comp adj₄) (adj₃.comp adj₂) :=
  RelativeFM.Bicategorical.mateEquiv_trans_mateEquiv
    (B := B) (a := a) (b := b) (c := c) (d := d) (f₁ := f₁) (u₁ := u₁) (f₂ := f₂) (u₂ := u₂) (l₁
    := l₁) (r₁ := r₁) (l₂ := l₂) (r₂ := r₂) (adj₁ := adj₁) (adj₂ := adj₂) (adj₃ := adj₃) (adj₄
    := adj₄)

end

section

open RelativeFM
open CategoryTheory CategoryTheory.Bicategory
universe w₁ w₂ w₃ v₁ v₂ v₃ v₄ v₅ v₆ u₁ u₂ u₃ w v u
variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
variable (B)

omit [Bicategory.Strict B] in
/-- **Lemma 7.8**, by `RelativeFM.mateEquiv_id_square`. -/
theorem lem_mates_double_cat_iso_identity_squares_of_horizontal_morphisms {a b : B} (f : a ⟶ b) :
    mateEquiv (Adjunction.id a) (Adjunction.id b) ((ρ_ f).hom ≫ (λ_ f).inv) =
      (λ_ f).hom ≫ (ρ_ f).inv :=
  RelativeFM.mateEquiv_id_square
    (B := B) (a := a) (b := b) (f := f)

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]

/-- **Lemma 7.8**, the identity squares of vertical morphisms (adjunctions): the right mate of the horizontal identity square of an adjunction is the horizontal identity square (Mathlib's `Bicategory, by `CategoryTheory.Bicategory.mateEquiv_leftUnitor_hom_rightUnitor_inv`. -/
theorem lem_mates_double_cat_iso_identity_squares_of_vertical_morphisms {a b : B} {l : a ⟶ b}
    {r : b ⟶ a} (adj : l ⊣ r) :
    mateEquiv adj adj ((λ_ _).hom ≫ (ρ_ _).inv) = (ρ_ _).hom ≫ (λ_ _).inv :=
  CategoryTheory.Bicategory.mateEquiv_leftUnitor_hom_rightUnitor_inv adj

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {a b c d e f : B} {g₁ : a ⟶ c} {g₂ : c ⟶ e} {h₁ : b ⟶ d} {h₂ : d ⟶ f}
variable {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : c ⟶ d} {r₂ : d ⟶ c} {l₃ : e ⟶ f} {r₃ : f ⟶ e}
variable (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃)

/-- **Lemma 7.8**, horizontal composition: the right mate of a horizontal pasting of squares is the pasting of the right mates (Mathlib's `Bicategory, by `CategoryTheory.Bicategory.mateEquiv_vcomp`. -/
theorem lem_mates_double_cat_iso_horizontal_composition (α : g₁ ≫ l₂ ⟶ l₁ ≫ h₁)
    (β : g₂ ≫ l₃ ⟶ l₂ ≫ h₂) :
    mateEquiv adj₁ adj₃ (leftAdjointSquare.vcomp α β) =
      rightAdjointSquare.vcomp (mateEquiv adj₁ adj₂ α) (mateEquiv adj₂ adj₃ β) :=
  CategoryTheory.Bicategory.mateEquiv_vcomp adj₁ adj₂ adj₃ α β

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {a : B} {b : B} {c : B} {d : B} {e : B} {f : B}
variable {g : a ⟶ d} {h : b ⟶ e} {k : c ⟶ f}
variable {l₁ : a ⟶ b} {r₁ : b ⟶ a} {l₂ : d ⟶ e} {r₂ : e ⟶ d}
variable {l₃ : b ⟶ c} {r₃ : c ⟶ b} {l₄ : e ⟶ f} {r₄ : f ⟶ e}
variable (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (adj₃ : l₃ ⊣ r₃) (adj₄ : l₄ ⊣ r₄)

/-- **Lemma 7.8**, vertical composition: the right mate, with respect to the composite adjunctions, of a vertical pasting of squares is the pasting of the right mates (Mathlib's `Bicategory, by `CategoryTheory.Bicategory.mateEquiv_hcomp`. -/
theorem lem_mates_double_cat_iso_vertical_composition (α : g ≫ l₂ ⟶ l₁ ≫ h)
    (β : h ≫ l₄ ⟶ l₃ ≫ k) :
    (mateEquiv (adj₁.comp adj₃) (adj₂.comp adj₄)) (leftAdjointSquare.hcomp α β) =
      rightAdjointSquare.hcomp (mateEquiv adj₁ adj₂ α) (mateEquiv adj₃ adj₄ β) :=
  CategoryTheory.Bicategory.mateEquiv_hcomp adj₁ adj₂ adj₃ adj₄ α β

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B]
variable {c d : B} {l l' l'' : c ⟶ d} {r r' r'' : d ⟶ c}

/-- **Lemma 7.9**, by `RelativeFM.Bicategorical.conjugateEquiv_comp_of_eq`. -/
theorem lem_conjugates_are_functorial_composition (adj : l ⊣ r) (adj' : l' ⊣ r') (adj'' : l'' ⊣ r'')
    {α : l' ⟶ l} {β : r ⟶ r'} {α' : l'' ⟶ l'} {β' : r' ⟶ r''}
    (hα : conjugateEquiv adj adj' α = β) (hα' : conjugateEquiv adj' adj'' α' = β') :
    conjugateEquiv adj adj'' (α' ≫ α) = β ≫ β' :=
  RelativeFM.Bicategorical.conjugateEquiv_comp_of_eq
    (B := B) (c := c) (d := d) (l := l) (l' := l') (l'' := l'') (r := r) (r' := r') (r'' := r'')
    (adj := adj) (adj' := adj') (adj'' := adj'') (α := α) (β := β) (α' := α') (β' := β') (hα :=
    hα) (hα' := hα')

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [Bicategory.{w, v} B] {c d : B} {l₁ : c ⟶ d} {r₁ : d ⟶ c}

/-- **Lemma 7.9**, first formula, by `CategoryTheory.Bicategory.conjugateEquiv_id`. -/
theorem lem_conjugates_are_functorial_identity (adj₁ : l₁ ⊣ r₁) :
    conjugateEquiv adj₁ adj₁ (𝟙 _) = 𝟙 _ :=
  CategoryTheory.Bicategory.conjugateEquiv_id adj₁

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}

/-- **Lemma-Definition 7.10**, by `RelativeFM.Bicategorical.adjunction_isEquivalence_tfae`. -/
theorem def_adj_equiv (adj : CategoryTheory.Bicategory.Adjunction f g) :
    List.TFAE [IsEquivalence f, IsEquivalence g,
      RepresentablyFullyFaithful f ∧ RepresentablyFullyFaithful g,
      IsIso adj.unit ∧ IsIso adj.counit] :=
  RelativeFM.Bicategorical.adjunction_isEquivalence_tfae
    (B := B) (a := a) (b := b) (f := f) (g := g) (adj := adj)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}
variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}

/-- **Lemma 7.11(1)**, by `RelativeFM.Bicategorical.isIso_conjugateEquiv_iff`. -/
theorem lem_when_mate_correspondence_preserves_isos1
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) :
    IsIso (conjugateEquiv adj₁ adj₂ α) ↔ IsIso α :=
  RelativeFM.Bicategorical.isIso_conjugateEquiv_iff
    (B := B) (c := c) (d := d) (l₁ := l₁) (l₂ := l₂) (r₁ := r₁) (r₂ := r₂) (adj₁ := adj₁) (adj₂
    := adj₂) (α := α)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}
variable {c d : B} {l₁ l₂ : c ⟶ d} {r₁ r₂ : d ⟶ c}

/-- **Lemma 7.11(1)**, by `RelativeFM.Bicategorical.conjugateEquiv_inv_eq_inv`. -/
theorem lem_when_mate_correspondence_preserves_isos1_inverse
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : l₂ ⟶ l₁) [IsIso α] :
    conjugateEquiv adj₂ adj₁ (inv α) = inv (conjugateEquiv adj₁ adj₂ α) :=
  RelativeFM.Bicategorical.conjugateEquiv_inv_eq_inv
    (B := B) (c := c) (d := d) (l₁ := l₁) (l₂ := l₂) (r₁ := r₁) (r₂ := r₂) (adj₁ := adj₁) (adj₂
    := adj₂) (α := α)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.11(2)**, by `RelativeFM.Bicategorical.isIso_mateEquiv_iff`. -/
theorem lem_when_mate_correspondence_preserves_isos2
    (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂) (α : g ≫ l₂ ⟶ l₁ ≫ h)
    [IsIso adj₁.unit] [IsIso adj₁.counit] [IsIso adj₂.unit] [IsIso adj₂.counit] :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso α :=
  RelativeFM.Bicategorical.isIso_mateEquiv_iff
    (B := B) (c := c) (d := d) (e := e) (f := f) (g := g) (h := h) (l₁ := l₁) (r₁ := r₁) (l₂ :=
    l₂) (r₂ := r₂) (adj₁ := adj₁) (adj₂ := adj₂) (α := α)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B}
variable {f : a ⟶ b} {g : b ⟶ a}
variable {c d e f : B} {g : c ⟶ e} {h : d ⟶ f} {l₁ : c ⟶ d} {r₁ : d ⟶ c} {l₂ : e ⟶ f}
  {r₂ : f ⟶ e}

/-- **Lemma 7.11(3)**, by `RelativeFM.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence`. -/
theorem lem_when_mate_correspondence_preserves_isos3 (adj₁ : l₁ ⊣ r₁) (adj₂ : l₂ ⊣ r₂)
    (α : g ≫ l₂ ⟶ l₁ ≫ h) (hg : IsEquivalence g) (hh : IsEquivalence h) :
    IsIso (mateEquiv adj₁ adj₂ α) ↔ IsIso α :=
  RelativeFM.Bicategorical.isIso_mateEquiv_iff_of_isEquivalence
    (B := B) (c := c) (d := d) (e := e) (f := f) (g := g) (h := h) (l₁ := l₁) (r₁ := r₁) (l₂ :=
    l₂) (r₂ := r₂) (adj₁ := adj₁) (adj₂ := adj₂) (α := α) (hg := hg) (hh := hh)

end

section

open RelativeFM
open CategoryTheory CategoryTheory.Functor
universe u

theorem remark_10_6_mate_need_not_preserve_isos :
    ∃ (C D : Type (u + 1)) (_ : Category.{u} C) (_ : Category.{u} D) (F : C ⥤ D) (G : D ⥤ C)
      (adj : F ⊣ G) (α : 𝟭 C ⋙ F ⟶ 𝟭 C ⋙ F),
      IsIso α ∧ ¬ IsIso (mate Adjunction.id adj α) :=
  RelativeFM.exists_isIso_not_isIso_mate

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T')

/-- **Lemma B.5(1)**, by `RelativeFM.Trans.isLeftAdjoint_iff_exists_isTransAdjunction`. -/
theorem lem_adj_in_trans [T.IsEquivalence] [T'.IsEquivalence] :
    F.IsLeftAdjoint ↔
      ∃ (G : C' ⥤ C) (ζ : T' ⋙ G ≅ G ⋙ T) (adj : F ⊣ G), IsTransAdjunction adj ξ ζ :=
  RelativeFM.Trans.isLeftAdjoint_iff_exists_isTransAdjunction
    (C := C) (C' := C') (T := T) (T' := T') (F := F) (ξ := ξ)

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T')

/-- **Lemma B.5(1)**, by `RelativeFM.Trans.existsUnique_isTransAdjunction`. -/
theorem lem_adj_in_trans_uniqueness [T.IsEquivalence] [T'.IsEquivalence] :
    ∃! ζ : T' ⋙ G ≅ G ⋙ T, IsTransAdjunction adj ξ ζ :=
  RelativeFM.Trans.existsUnique_isTransAdjunction
    (C := C) (C' := C') (T := T) (T' := T') (F := F) (G := G) (adj := adj) (ξ := ξ)

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.5(1)**, by `RelativeFM.Trans.isRightAdjoint_iff_exists_isTransAdjunction`. -/
theorem lem_adj_in_trans_left_adjoints [T.IsEquivalence] [T'.IsEquivalence] :
    G.IsRightAdjoint ↔
      ∃ (F : C ⥤ C') (ξ : T ⋙ F ≅ F ⋙ T') (adj : F ⊣ G), IsTransAdjunction adj ξ ζ :=
  RelativeFM.Trans.isRightAdjoint_iff_exists_isTransAdjunction
    (C := C) (C' := C') (T := T) (T' := T') (G := G) (ζ := ζ)

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ζ : T' ⋙ G ≅ G ⋙ T)

/-- **Lemma B.5(1)**, by `RelativeFM.Trans.existsUnique_isTransAdjunction_left`. -/
theorem lem_adj_in_trans_left_adjoints_uniqueness [T.IsEquivalence] [T'.IsEquivalence] :
    ∃! ξ : T ⋙ F ≅ F ⋙ T', IsTransAdjunction adj ξ ζ :=
  RelativeFM.Trans.existsUnique_isTransAdjunction_left
    (C := C) (C' := C') (T := T) (T' := T') (F := F) (G := G) (adj := adj) (ζ := ζ)

end

section

open RelativeFM RelativeFM.Trans
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} {C'' : Type u₃}
  [Category.{v₁} C] [Category.{v₂} C'] [Category.{v₃} C'']
variable {T : C ⥤ C} {T' : C' ⥤ C'} {F : C ⥤ C'} {G : C' ⥤ C} (adj : F ⊣ G)
  (ξ : T ⋙ F ≅ F ⋙ T')

/-- **Lemma B.5(2)**, by `RelativeFM.Trans.isEquivalence_iff_exists_isTransnatural`. -/
theorem lem_equiv_in_trans :
    F.IsEquivalence ↔
      ∃ (G : C' ⥤ C) (ζ : T' ⋙ G ≅ G ⋙ T) (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 C'),
        IsTransnatural (idIso T) (compIso ξ ζ) u.hom ∧
          IsTransnatural (compIso ζ ξ) (idIso T') v.hom :=
  RelativeFM.Trans.isEquivalence_iff_exists_isTransnatural
    (C := C) (C' := C') (T := T) (T' := T') (F := F) (ξ := ξ)

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable {F G : C ⥤ D} [F.CommShift ℤ] [G.CommShift ℤ]

/-- **Lemma B.7**, by `RelativeFM.isTrinaturalTriangulated_iff`. -/
theorem lem_transnat_is_trinat [Preadditive D] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    [F.IsTriangulated] [G.IsTriangulated] (η : ∀ A : C, F.obj A ⟶ G.obj A) :
    IsTrinaturalTriangulated F G η ↔
      (∀ ⦃A B : C⦄ (f : A ⟶ B), F.map f ≫ η B = η A ≫ G.map f) ∧
        ∀ A : C, η (A⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app A =
          (F.commShiftIso (1 : ℤ)).hom.app A ≫ (η A)⟦(1 : ℤ)⟧' :=
  RelativeFM.isTrinaturalTriangulated_iff
    (C := C) (D := D) (F := F) (G := G) (η := η)

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma B.10(1)**, by `RelativeFM.isTriangulated_rightAdjoint_and_isTrinatural`. -/
theorem lem_triadjoint_iff_adjoint_existence :
    letI := adj.rightAdjointCommShift ℤ
    G.IsTriangulated ∧ adj.IsTriangulated ∧
      IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app :=
  RelativeFM.isTriangulated_rightAdjoint_and_isTrinatural
    (C := C) (D := D) (F := F) (G := G) (adj := adj)

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [F.IsTriangulated] in
/-- **Lemma B.10(1)**, by `RelativeFM.existsUnique_unitTransnatural`. -/
theorem lem_triadjoint_iff_adjoint_uniqueness :
    ∃! ζ : shiftFunctor D (1 : ℤ) ⋙ G ≅ G ⋙ shiftFunctor C (1 : ℤ),
      Trans.UnitTransnatural adj (F.commShiftIso (1 : ℤ)) ζ :=
  RelativeFM.existsUnique_unitTransnatural
    (C := C) (D := D) (F := F) (G := G) (adj := adj)

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma B.10(1)**, by `RelativeFM.unitTransnatural_rightAdjointCommShift`. -/
theorem lem_triadjoint_iff_adjoint_translation_isomorphism :
    letI := adj.rightAdjointCommShift ℤ
    Trans.UnitTransnatural adj (F.commShiftIso (1 : ℤ)) (G.commShiftIso (1 : ℤ)) :=
  RelativeFM.unitTransnatural_rightAdjointCommShift
    (C := C) (D := D) (F := F) (G := G) (adj := adj)

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ] [G.IsTriangulated]

/-- **Lemma B.10(1)**, by `RelativeFM.isTriangulated_leftAdjoint_and_isTrinatural`. -/
theorem lem_triadjoint_iff_adjoint_left_adjoints_existence :
    letI := adj.leftAdjointCommShift ℤ
    F.IsTriangulated ∧ adj.IsTriangulated ∧
      IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app :=
  RelativeFM.isTriangulated_leftAdjoint_and_isTrinatural
    (C := C) (D := D) (F := F) (G := G) (adj := adj)

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ] [G.IsTriangulated]

  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D] [G.IsTriangulated] in
/-- **Lemma B.10(1)**, by `RelativeFM.existsUnique_counitTransnatural`. -/
theorem lem_triadjoint_iff_adjoint_left_adjoints_uniqueness :
    ∃! ξ : shiftFunctor C (1 : ℤ) ⋙ F ≅ F ⋙ shiftFunctor D (1 : ℤ),
      Trans.CounitTransnatural adj ξ (G.commShiftIso (1 : ℤ)) :=
  RelativeFM.existsUnique_counitTransnatural
    (C := C) (D := D) (F := F) (G := G) (adj := adj)

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.CommShift ℤ] [G.IsTriangulated]

/-- **Lemma B.10(1)**, by `RelativeFM.counitTransnatural_leftAdjointCommShift`. -/
theorem lem_triadjoint_iff_adjoint_left_adjoints_translation_isomorphism :
    letI := adj.leftAdjointCommShift ℤ
    Trans.CounitTransnatural adj (F.commShiftIso (1 : ℤ)) (G.commShiftIso (1 : ℤ)) :=
  RelativeFM.counitTransnatural_leftAdjointCommShift
    (C := C) (D := D) (F := F) (G := G) (adj := adj)

/-- **Lemma B.10(1)**, by `RelativeFM.isRightAdjoint_iff_exists_isTrinatural`. -/
theorem lem_triadjoint_iff_adjoint_functors_left_adjoints :
    G.IsRightAdjoint ↔
      ∃ (F : C ⥤ D) (_ : F.CommShift ℤ) (adj : F ⊣ G), F.IsTriangulated ∧
        IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app :=
  RelativeFM.isRightAdjoint_iff_exists_isTrinatural
    (C := C) (D := D) (G := G)

end

section

open RelativeFM
open CategoryTheory Category Functor
universe v₁ v₂ v₃ u₁ u₂ u₃
open Limits Pretriangulated
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [HasZeroObject C] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable [HasZeroObject D] [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D]
variable {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [F.CommShift ℤ] [F.IsTriangulated]

/-- **Lemma B.10(1)**, by `RelativeFM.isLeftAdjoint_iff_exists_isTrinatural`. -/
theorem lem_triadjoint_iff_adjoint_functors :
    F.IsLeftAdjoint ↔
      ∃ (G : D ⥤ C) (_ : G.CommShift ℤ) (adj : F ⊣ G), G.IsTriangulated ∧
        IsTrinatural (𝟭 C) (F ⋙ G) adj.unit.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) adj.counit.app :=
  RelativeFM.isLeftAdjoint_iff_exists_isTrinatural
    (C := C) (D := D) (F := F)

/-- **Lemma B.10(2)**, by `RelativeFM.isEquivalence_iff_exists_isTrinatural`. -/
theorem lem_triequiv_iff_equiv :
    F.IsEquivalence ↔
      ∃ (G : D ⥤ C) (_ : G.CommShift ℤ), G.IsTriangulated ∧
        ∃ (u : 𝟭 C ≅ F ⋙ G) (v : G ⋙ F ≅ 𝟭 D),
          IsTrinatural (𝟭 C) (F ⋙ G) u.hom.app ∧ IsTrinatural (G ⋙ F) (𝟭 D) v.hom.app :=
  RelativeFM.isEquivalence_iff_exists_isTrinatural
    (C := C) (D := D) (F := F)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Functor
universe w w' v₁ v₂ v₃ u₁ u₂ u₃
variable {C : Type u₁} {C' : Type u₂} [Category.{v₁} C] [Category.{v₂} C']
open CategoryTheory.Bicategory
variable {B : Type u₁} [CategoryTheory.Bicategory.{w, v₁} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

/-- **Lemma C.1 (1)**, by `RelativeFM.Bicategorical.exists_adjunction_unit_eq_and_counit_eq`. -/
theorem cmp_lem_units1 (adj : CategoryTheory.Bicategory.Adjunction f g)
    (β : g ≅ g) :
    ∃ adj' : CategoryTheory.Bicategory.Adjunction f g,
      adj'.unit = adj.unit ≫ f ◁ β.hom ∧ adj'.counit = β.inv ▷ f ≫ adj.counit :=
  RelativeFM.Bicategorical.exists_adjunction_unit_eq_and_counit_eq
    (B := B) (a := a) (b := b) (f := f) (g := g) (adj := adj) (β := β)

end

section

open RelativeFM RelativeFM.Bicategorical
open CategoryTheory CategoryTheory.Functor
universe w v u
open CategoryTheory.Bicategory
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g g' : b ⟶ a}

/-- **Lemma C.1**, by `RelativeFM.Bicategorical.exists_iso_hom_eq_unitsComparison`. -/
theorem cmp_lem_units2 (adj adj' : CategoryTheory.Bicategory.Adjunction f g) :
    (∃ β : g ≅ g, β.hom = unitsComparison adj adj' ∧
      adj'.unit = adj.unit ≫ f ◁ β.hom ∧ adj'.counit = β.inv ▷ f ≫ adj.counit) ∧
    ∀ γ : g ≅ g,
      (adj'.unit = adj.unit ≫ f ◁ γ.hom ↔ γ.hom = unitsComparison adj adj') ∧
      (adj'.counit = γ.inv ▷ f ≫ adj.counit ↔ γ.hom = unitsComparison adj adj') :=
  RelativeFM.Bicategorical.exists_iso_hom_eq_unitsComparison
    (B := B) (a := a) (b := b) (f := f) (g := g) (adj := adj) (adj' := adj')

end

section

open RelativeFM.Trans
universe v u

/-- **Lemma B.2**, by `RelativeFM.Trans.CatWithTranslation.existsUnique_twoCellData`. -/
theorem lem_trans_is_2_cat :
    ∃! D : TwoCellData CatWithTranslation.toTransCat.{v, u}, D.IsBicategory ∧ D.IsOverCat :=
  CatWithTranslation.existsUnique_twoCellData

end

section

open CategoryTheory CategoryTheory.Bicategory
universe w v u
variable {B : Type u} [CategoryTheory.Bicategory.{w, v} B] {a b : B} {f : a ⟶ b} {g : b ⟶ a}

theorem remark_C_2_torsor_aut_right_adjoint :
    ∃ _ : MulAction (Aut g) (CategoryTheory.Bicategory.Adjunction f g),
      (∀ (β : Aut g) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (β • adj).unit = adj.unit ≫ f ◁ β.asIso.hom ∧
          (β • adj).counit = β.asIso.inv ▷ f ≫ adj.counit) ∧
      ∀ adj adj' : CategoryTheory.Bicategory.Adjunction f g, ∃! β : Aut g, β • adj = adj' :=
  RelativeFM.Bicategorical.exists_mulAction_aut_existsUnique_smul_eq

theorem remark_C_2_torsor_aut_left_adjoint :
    ∃ _ : MulAction (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g),
      (∀ (α : (Aut f)ᵐᵒᵖ) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (α • adj).unit = adj.unit ≫ α.unop.asIso.inv ▷ g ∧
          (α • adj).counit = g ◁ α.unop.asIso.hom ≫ adj.counit) ∧
      ∀ adj adj' : CategoryTheory.Bicategory.Adjunction f g,
        ∃! α : (Aut f)ᵐᵒᵖ, α • adj = adj' :=
  RelativeFM.Bicategorical.exists_mulAction_autOp_existsUnique_smul_eq

theorem remark_C_2_actions_commute :
    ∃ (_ : MulAction (Aut g) (CategoryTheory.Bicategory.Adjunction f g))
      (_ : MulAction (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g)),
      (∀ (β : Aut g) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (β • adj).unit = adj.unit ≫ f ◁ β.asIso.hom ∧
          (β • adj).counit = β.asIso.inv ▷ f ≫ adj.counit) ∧
      (∀ (α : (Aut f)ᵐᵒᵖ) (adj : CategoryTheory.Bicategory.Adjunction f g),
        (α • adj).unit = adj.unit ≫ α.unop.asIso.inv ▷ g ∧
          (α • adj).counit = g ◁ α.unop.asIso.hom ≫ adj.counit) ∧
      SMulCommClass (Aut g) (Aut f)ᵐᵒᵖ (CategoryTheory.Bicategory.Adjunction f g) :=
  RelativeFM.Bicategorical.exists_mulAction_aut_autOp_smulCommClass

theorem remark_C_2_conjugates (adj : CategoryTheory.Bicategory.Adjunction f g) :
    ∃ e : Aut f ≃* (Aut g)ᵐᵒᵖ, ∀ α : Aut f,
      (e α).unop.asIso.hom = Bicategory.conjugateEquiv adj adj α.asIso.hom :=
  RelativeFM.Bicategorical.exists_mulEquiv_aut_conjugateEquiv adj

end

section

open RelativeFM.Trans
open CategoryTheory
universe v u
variable {C C' : Type u} [Category.{v} C] [Category.{v} C'] {T : C ⥤ C} {T' : C' ⥤ C'}
  [T.IsEquivalence] [T'.IsEquivalence] {F : C ⥤ C'} {G : C' ⥤ C}

/-- **Lemma B.4**, by `RelativeFM.Trans.CatWithTranslation.areMates_tfae`. -/
theorem lem_equiv_transadj (adj : F ⊣ G) (ξ : T ⋙ F ≅ F ⋙ T') (ζ : T' ⋙ G ≅ G ⋙ T) :
    List.TFAE [AreMates adj ξ ζ, CounitTransnatural adj ξ ζ, UnitTransnatural adj ξ ζ,
      HomSquare adj ξ ζ,
      CatWithTranslation.IsAdjunctionInTrans (CatWithTranslation.homOf F ξ)
        (CatWithTranslation.homOf G ζ) adj] :=
  CatWithTranslation.areMates_tfae adj ξ ζ

end

section

open CategoryTheory CategoryTheory.Pretriangulated
universe v₁ v₂ u₁ u₂
variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D] {F : C ⥤ D} {G : D ⥤ C}
  [Limits.HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  [Limits.HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]

theorem cmp_rem_enhanced_cones (adj adj' : F ⊣ G) :
    (∀ (X : C) (Z Z' : C) (v : G.obj (F.obj X) ⟶ Z) (w : Z ⟶ X⟦(1 : ℤ)⟧)
      (v' : G.obj (F.obj X) ⟶ Z') (w' : Z' ⟶ X⟦(1 : ℤ)⟧),
      Triangle.mk (adj.unit.app X) v w ∈ distTriang C →
      Triangle.mk (adj'.unit.app X) v' w' ∈ distTriang C →
      Nonempty (Triangle.mk (adj.unit.app X) v w ≅ Triangle.mk (adj'.unit.app X) v' w')) ∧
    ∀ (Y : D) (Z Z' : D) (v : Y ⟶ Z) (w : Z ⟶ (F.obj (G.obj Y))⟦(1 : ℤ)⟧)
      (v' : Y ⟶ Z') (w' : Z' ⟶ (F.obj (G.obj Y))⟦(1 : ℤ)⟧),
      Triangle.mk (adj.counit.app Y) v w ∈ distTriang D →
      Triangle.mk (adj'.counit.app Y) v' w' ∈ distTriang D →
      Nonempty (Triangle.mk (adj.counit.app Y) v w ≅ Triangle.mk (adj'.counit.app Y) v' w') :=
  RelativeFM.Adjunction.nonempty_iso_triangle_unit_and_counit adj adj'

end

section

open CategoryTheory
variable {C D : Type*} [Category C] [Category D] {L : C ⥤ D} {R : D ⥤ C}

theorem cmp_rem_enhanced_criteria_independent_unit (h h' : L ⊣ R) :
    IsIso h.unit ↔ IsIso h'.unit :=
  Adjunction.isIso_unit_iff_of_adjunction h h'

theorem cmp_rem_enhanced_criteria_independent_counit (h h' : L ⊣ R) :
    IsIso h.counit ↔ IsIso h'.counit :=
  Adjunction.isIso_counit_iff_of_adjunction h h'

end

section

open RelativeFM RelativeFM.BaseChangeMates
open CategoryTheory CategoryTheory.Functor
universe v u v₁ u₁
variable {S : Type u} [Category.{v} S] (P : PullPushData.{v, u, v₁, u₁} S)

theorem rem_abstract_nonsense_for_base_change1_conjugacy {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z)
    (α : P.pull (f ≫ g) ≅ P.pull g ⋙ P.pull f) (β : P.push (f ≫ g) ≅ P.push f ⋙ P.push g) :
    List.TFAE [conjugateEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g)) α.hom = β.inv,
      RelativeFM.UnitSquare ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
        ((leftUnitor _).hom ≫ α.hom ≫ (rightUnitor _).inv)
        ((rightUnitor _).hom ≫ β.inv ≫ (leftUnitor _).inv),
      RelativeFM.CounitSquare ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))
        ((leftUnitor _).hom ≫ α.hom ≫ (rightUnitor _).inv)
        ((rightUnitor _).hom ≫ β.inv ≫ (leftUnitor _).inv)] :=
  P.tfae_conj f g α β

theorem lem_pseudofunctoriality_isos_are_conjugate_abstract {X' X Z' Z : S} {p : X ⟶ Z}
    {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X} (sq : CommSq p' q' q p) :
    conjugateEquiv ((P.adj p).comp (P.adj q')) ((P.adj q).comp (P.adj p')) (P.lam sq).hom =
      (P.rho sq).hom :=
  P.conjugateEquiv_lam sq

variable {X'' X' X Y'' Y' Y : S} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'} {h : Y' ⟶ Y}
  {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

theorem lem_upper_star_lower_star_pastes_horizontally_abstract (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    P.theta (sl.vert_comp sr) =
      whiskerLeft (P.push f) (P.pullComp h' h).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.theta sr) (P.pull h') ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.pull g) (P.theta sl) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pullComp g' g).inv (P.push f'') :=
  P.theta_vert_comp sl sr

theorem lem_lower_star_upper_cross_pastes_horizontally_abstract (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) {Cf : P.obj Y ⥤ P.obj X} {Cf' : P.obj Y' ⥤ P.obj X'}
    {Cf'' : P.obj Y'' ⥤ P.obj X''} (cf : P.push f ⊣ Cf) (cf' : P.push f' ⊣ Cf')
    (cf'' : P.push f'' ⊣ Cf'') :
    P.xi (sl.vert_comp sr) cf cf'' =
      whiskerLeft Cf'' (P.pushComp g' g).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (P.xi sl cf' cf'') (P.push g) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (P.push h') (P.xi sr cf cf') ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (P.pushComp h' h).inv Cf :=
  P.xi_vert_comp sl sr cf cf' cf''

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : S} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁} {q₁ : Z₁' ⟶ Z₁}
  {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

theorem rem_hor_pasting_bc2_abstract (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂) :
    P.theta (s.horiz_comp t) =
      whiskerRight (P.pushComp p₁ p₂).hom (P.pull q₂) ≫ (TwoSquare.hComp (P.theta s) (P.theta t)) ≫
        whiskerLeft (P.pull q'₁) (P.pushComp p'₁ p'₂).inv :=
  P.theta_horiz_comp s t

theorem rem_hor_pasting_beta2_abstract (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    {Cp₁ : P.obj Z₁ ⥤ P.obj X₁} {Cp₂ : P.obj Z₂ ⥤ P.obj Z₁}
    {Cp'₁ : P.obj Z₁' ⥤ P.obj X₁'} {Cp'₂ : P.obj Z₂' ⥤ P.obj Z₁'}
    {Cpp : P.obj Z₂ ⥤ P.obj X₁} {Cpp' : P.obj Z₂' ⥤ P.obj X₁'}
    (cp₁ : P.push p₁ ⊣ Cp₁) (cp₂ : P.push p₂ ⊣ Cp₂) (cp'₁ : P.push p'₁ ⊣ Cp'₁)
    (cp'₂ : P.push p'₂ ⊣ Cp'₂) (cpp : P.push (p₁ ≫ p₂) ⊣ Cpp)
    (cpp' : P.push (p'₁ ≫ p'₂) ⊣ Cpp')
    [IsIso (P.theta s)] [IsIso (P.theta t)] [IsIso (P.theta (s.horiz_comp t))] :
    P.beta (s.horiz_comp t) cpp cpp' =
      whiskerRight (conjugateIsoEquiv (cp₁.comp cp₂) cpp (P.pushComp p₁ p₂)).inv (P.pull q'₁) ≫
        TwoSquare.hComp (P.beta t cp₂ cp'₂) (P.beta s cp₁ cp'₁) ≫
          whiskerLeft (P.pull q₂)
            (conjugateIsoEquiv (cp'₁.comp cp'₂) cpp' (P.pushComp p'₁ p'₂)).hom :=
  P.beta_horiz_comp s t cp₁ cp₂ cp'₁ cp'₂ cpp cpp'

end

section

open RelativeFM.BaseChangeMates
open CategoryTheory CategoryTheory.Functor
universe v u v₁ u₁
variable {S : Type u} [Category.{v} S]

set_option linter.checkUnivs false in
theorem rem_abstract_nonsense_for_base_change3_from_pull
    (P : PullPseudofunctor.{v, u, v₁, u₁} S)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → P.obj Y ⥤ P.obj X)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), P.push f ⊣ cross f) :
    ∃! d : (∀ X : S, P.push (𝟙 X) ≅ 𝟭 (P.obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P.push (f ≫ g) ≅ P.push f ⋙ P.push g) ×
        (∀ X : S, cross (𝟙 X) ≅ 𝟭 (P.obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f),
      IsAdjointTriple P.obj P.pull P.push cross P.adj adjCross P.pullId P.pullComp d.1 d.2.1
        d.2.2.1 d.2.2.2 :=
  AdjointTriple.existsUnique_isAdjointTriple_of_pull P cross adjCross

set_option linter.checkUnivs false in
theorem rem_abstract_nonsense_for_base_change3_from_push (obj : S → Type u₁)
    [∀ X, Category.{v₁} (obj X)]
    (pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X) (push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X)
    (adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), push f ⊣ cross f)
    (pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X))
    (pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g)
    (push_assoc : ∀ {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
      (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
          (Functor.associator (push a) (push b) (push c)).hom =
        eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
          whiskerLeft (push a) (pushComp b c).hom)
    (push_id_comp : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
        eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv)
    (push_comp_id : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
        eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv) :
    ∃! d : (∀ X : S, pull (𝟙 X) ≅ 𝟭 (obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f) ×
        (∀ X : S, cross (𝟙 X) ≅ 𝟭 (obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f),
      IsAdjointTriple obj pull push cross adj adjCross d.1 d.2.1 pushId pushComp d.2.2.1
        d.2.2.2 :=
  AdjointTriple.existsUnique_isAdjointTriple_of_push obj pull push cross adj adjCross pushId
    pushComp push_assoc push_id_comp push_comp_id

end

end GL26
