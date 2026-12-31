/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.CochainComplexPlus
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.DerivedCategories.HomotopyCategory.Minus

import Mathlib.Algebra.Homology.DerivedCategory.Fractions
import Preliminaries.DerivedCategories.DerivedCategory.Basic
import Preliminaries.DerivedCategories.DerivedCategory.RightResolvingSubcategoryPlus
import Preliminaries.DerivedCategories.HomotopyCategory.Triangulated

/-!
# The bounded derived category of a union of exact subcategories

Let `J i : B i ⥤ A` be a directed family of fully faithful exact functors between abelian
categories, such that every object of `A` is in the essential image of some `J i`.  Then every
morphism of $D^b(A)$ comes from $D^b(B_i)$ for some `i`, and a morphism of $D^b(B_i)$ which becomes
zero in $D(A)$ becomes zero in $D(B_j)$ for some `j ≥ i`.

## Main results

* `DerivedCategory.exists_quasiIso_homotopy_zero`: a morphism of bounded complexes which is zero in
  the derived category is null-homotopic after composition with a quasi-isomorphism from a bounded
  complex.
* `CategoryTheory.Functor.exists_arrow_iso_mapDerivedCategory_map`: morphisms of $D^b(A)$.
* `CategoryTheory.Functor.exists_mapDerivedCategory_map_eq_zero`: vanishing.

## References

* [Stacks Project, Tag 05RW](https://stacks.math.columbia.edu/tag/05RW)

## Tags

derived category, bounded complex, exact functor, filtered union
-/

public section

open CategoryTheory CategoryTheory.Limits DerivedCategory

namespace DerivedCategory

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]

/-- A morphism of complexes which is zero in the derived category is zero there as the image of its
homotopy class. -/
private theorem map_quotient_map_eq_zero {K L : CochainComplex A ℤ} (g : K ⟶ L) (hg : Q.map g = 0) :
    Qh.map ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).map g) = 0 :=
  (cancel_mono ((quotientCompQhIso A).hom.app L)).1
    (((quotientCompQhIso A).hom.naturality g).trans (by rw [hg, comp_zero, zero_comp]))

/-- A morphism `g : K ⟶ L` of bounded complexes which is zero in the derived category becomes
null-homotopic after composition with a quasi-isomorphism `K' ⟶ K` from a bounded complex: the
bounded derived category is the localization of the homotopy category of bounded complexes at the
quasi-isomorphisms (AxiomMath's [Stacks, Tag 05RW]). -/
theorem exists_quasiIso_homotopy_zero {K L : CochainComplex A ℤ}
    (hK : (CochainComplex.plus A ⊓ CochainComplex.minus A) K)
    (hL : (CochainComplex.plus A ⊓ CochainComplex.minus A) L) (g : K ⟶ L) (hg : Q.map g = 0) :
    ∃ (K' : CochainComplex A ℤ) (t : K' ⟶ K),
      (CochainComplex.plus A ⊓ CochainComplex.minus A) K' ∧ QuasiIso t ∧
        Nonempty (Homotopy (t ≫ g) 0) := by
  let P := (CochainComplex.plus A ⊓ CochainComplex.minus A).strictMap
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
  have : P.IsTriangulated := (HomotopyCategory.isTriangulated_minus_bounded A).2
  obtain ⟨h₁, -, -, F, ⟨e⟩, _⟩ :=
    HomotopyCategory.isSaturated_subcategoryAcyclic_inverseImage_and_quasiIso_and_isLocalization
      (A := A) (D := DerivedCategory.Bounded A)
  let W := (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)).inverseImage P.ι
  have := (h₁ P F).1.2.1
  have hW : ((HomotopyCategory.subcategoryAcyclic A).inverseImage P.ι).trW = W := (h₁ P F).2.1.2.2
  have : W.HasRightCalculusOfFractions := hW ▸ inferInstance
  let q (M : CochainComplex A ℤ) (hM : (CochainComplex.plus A ⊓ CochainComplex.minus A) M) :
      P.FullSubcategory :=
    ⟨(HomotopyCategory.quotient A _).obj M, ObjectProperty.strictMap_obj _ _ hM⟩
  let g' : q K hK ⟶ q L hL := ObjectProperty.homMk ((HomotopyCategory.quotient A _).map g)
  have h₀ : F.map g' = F.map 0 := by
    apply Bounded.ι.map_injective
    have h₃ (k : q K hK ⟶ q L hL) (hk : Qh.map k.hom = 0) : Bounded.ι.map (F.map k) = 0 :=
      (cancel_mono (e.hom.app (q L hL))).1
        ((e.hom.naturality k).trans ((congrArg _ hk).trans (by rw [comp_zero, zero_comp])))
    exact (h₃ g' (map_quotient_map_eq_zero g hg)).trans (h₃ 0 (Functor.map_zero _ _ _)).symm
  obtain ⟨⟨X, hX⟩, s, hs, h⟩ := (MorphismProperty.map_eq_iff_precomp F W _ _).1 h₀
  obtain ⟨K', hK', rfl⟩ := (ObjectProperty.strictMap_iff _ _ _).1 hX
  obtain ⟨t, ht⟩ := (HomotopyCategory.quotient A _).map_surjective s.hom
  refine ⟨K', t, hK', ?_, ⟨HomotopyCategory.homotopyOfEq _ _ ?_⟩⟩
  · rw [← HomologicalComplex.mem_quasiIso_iff, ← HomotopyCategory.quotient_map_mem_quasiIso_iff, ht]
    exact hs
  · rw [Functor.map_comp, ht, Functor.map_zero]
    exact (congrArg (fun k ↦ k.hom) h).trans comp_zero

/-- A morphism of the bounded derived category is a fraction of two morphisms of bounded
complexes. -/
private theorem exists_eq_inv_comp {X Y : DerivedCategory A} (hX : TStructure.t.bounded X)
    (hY : TStructure.t.bounded Y) (φ : X ⟶ Y) :
    ∃ (K K' L : CochainComplex A ℤ) (s : K' ⟶ K) (g : K' ⟶ L) (_ : IsIso (Q.map s))
      (e : X ≅ Q.obj K) (e' : Y ≅ Q.obj L),
      (CochainComplex.plus A ⊓ CochainComplex.minus A) K ∧
      (CochainComplex.plus A ⊓ CochainComplex.minus A) K' ∧
      (CochainComplex.plus A ⊓ CochainComplex.minus A) L ∧
        φ = e.hom ≫ (inv (Q.map s) ≫ Q.map g) ≫ e'.inv := by
  obtain ⟨⟨a₁, _⟩, b₁, _⟩ := hX
  obtain ⟨⟨a₂, _⟩, b₂, _⟩ := hY
  let a := min a₁ a₂
  let b := max b₁ b₂
  have : X.IsGE a := TStructure.t.isGE_of_ge X a a₁ (min_le_left _ _)
  have : Y.IsGE a := TStructure.t.isGE_of_ge Y a a₂ (min_le_right _ _)
  have : X.IsLE b := TStructure.t.isLE_of_le X b₁ b (le_max_left _ _)
  have : Y.IsLE b := TStructure.t.isLE_of_le Y b₂ b (le_max_right _ _)
  obtain ⟨K, _, _, ⟨e⟩⟩ := X.exists_iso_Q_obj_of_isGE_of_isLE a b
  obtain ⟨L, _, _, ⟨e'⟩⟩ := Y.exists_iso_Q_obj_of_isGE_of_isLE a b
  obtain ⟨K', _, _, s, _, g, h⟩ :=
    right_fac_of_isStrictlyLE_of_isStrictlyGE a b (e.inv ≫ φ ≫ e'.hom)
  exact ⟨K, K', L, s, g, inferInstance, e, e', ⟨⟨a, inferInstance⟩, b, inferInstance⟩,
    ⟨⟨a, inferInstance⟩, b, inferInstance⟩, ⟨⟨a, inferInstance⟩, b, inferInstance⟩,
    by simp [← h]⟩

/-- The image of a bounded complex in the derived category is bounded. -/
private theorem bounded_Q_obj {K : CochainComplex A ℤ}
    (hK : (CochainComplex.plus A ⊓ CochainComplex.minus A) K) :
    TStructure.t.bounded (Q.obj K) := by
  obtain ⟨⟨a, _⟩, b, _⟩ := hK
  exact ⟨⟨a, inferInstanceAs ((Q.obj K).IsGE a)⟩, b, inferInstanceAs ((Q.obj K).IsLE b)⟩

end DerivedCategory

namespace CategoryTheory.Functor

section

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D) [F.Additive]
  [F.Full] [F.Faithful]

/-- A bounded complex with terms in the essential image of a fully faithful additive functor is the
image of a bounded complex. -/
private theorem exists_iso_mapHomologicalComplex {K : CochainComplex D ℤ}
    (hK : (CochainComplex.plus D ⊓ CochainComplex.minus D) K) (h : ∀ n, F.essImage (K.X n)) :
    ∃ L : CochainComplex C ℤ, (CochainComplex.plus C ⊓ CochainComplex.minus C) L ∧
      Nonempty ((F.mapHomologicalComplex (.up ℤ)).obj L ≅ K) := by
  obtain ⟨L, ⟨e⟩⟩ := CochainComplex.exists_iso_mapHomologicalComplex_of_forall_essImage F K h
  obtain ⟨⟨a, _⟩, b, _⟩ := hK
  have hz (n : ℤ) (hn : IsZero (K.X n)) : IsZero (L.X n) :=
    IsZero.of_full_of_faithful_of_isZero F _ (hn.of_iso ((HomologicalComplex.eval _ _ n).mapIso e))
  exact ⟨L, ⟨⟨a, (L.isStrictlyGE_iff a).2 fun j hj ↦ hz j (K.isZero_of_isStrictlyGE a j hj)⟩,
    b, (L.isStrictlyLE_iff b).2 fun j hj ↦ hz j (K.isZero_of_isStrictlyLE b j hj)⟩, ⟨e⟩⟩

variable [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F]

omit [F.Full] [F.Faithful] in
/-- An exact functor maps the fraction `Q(g) ∘ Q(s)⁻¹` to a morphism isomorphic to the fraction of
the images. -/
private theorem nonempty_arrow_iso_map_inv_comp {K K' L : CochainComplex C ℤ} (s : K' ⟶ K)
    [IsIso (Q.map s)] [IsIso (Q.map ((F.mapHomologicalComplex (.up ℤ)).map s))] (g : K' ⟶ L) :
    Nonempty (Arrow.mk (F.mapDerivedCategory.map (CategoryTheory.inv (Q.map s) ≫ Q.map g)) ≅
      Arrow.mk (CategoryTheory.inv (Q.map ((F.mapHomologicalComplex (.up ℤ)).map s)) ≫
        Q.map ((F.mapHomologicalComplex (.up ℤ)).map g))) := by
  refine ⟨Arrow.isoMk (F.mapDerivedCategoryFactors.app K) (F.mapDerivedCategoryFactors.app L) ?_⟩
  have hs := F.mapDerivedCategoryFactors_hom_naturality s
  have hg := F.mapDerivedCategoryFactors_hom_naturality g
  dsimp
  rw [Functor.map_comp, Functor.map_inv, Category.assoc, hg, ← Category.assoc, ← Category.assoc]
  congr 1
  rw [IsIso.comp_inv_eq, Category.assoc, ← hs, IsIso.inv_hom_id_assoc]

omit [F.Full] [F.Faithful] in
/-- An exact functor kills the fraction `Q(g) ∘ Q(s)⁻¹` if and only if it kills `Q(g)`. -/
private theorem map_fraction_eq_zero_iff {K K' L : CochainComplex C ℤ} (s : K' ⟶ K) (g : K' ⟶ L)
    [IsIso (Q.map s)] {X Y : DerivedCategory C} (e : X ≅ Q.obj K) (e' : Y ≅ Q.obj L) :
    F.mapDerivedCategory.map (e.hom ≫ (CategoryTheory.inv (Q.map s) ≫ Q.map g) ≫ e'.inv) = 0 ↔
      F.mapDerivedCategory.map (Q.map g) = 0 := by
  simp only [Functor.map_comp, Category.assoc, Preadditive.IsIso.comp_left_eq_zero,
    Preadditive.IsIso.comp_right_eq_zero]

omit [F.Full] [F.Faithful] in
private theorem Q_map_mapHomologicalComplex_eq_zero {K L : CochainComplex C ℤ} {g : K ⟶ L}
    (hg : F.mapDerivedCategory.map (Q.map g) = 0) :
    Q.map ((F.mapHomologicalComplex (.up ℤ)).map g) = 0 :=
  (cancel_epi (F.mapDerivedCategoryFactors.hom.app K)).1
    ((F.mapDerivedCategoryFactors_hom_naturality g).symm.trans (by rw [hg, comp_zero, zero_comp]))

omit [F.Full] [F.Faithful] [HasDerivedCategory C] [HasDerivedCategory D] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
private theorem bounded_mapHomologicalComplex {K : CochainComplex C ℤ}
    (hK : (CochainComplex.plus C ⊓ CochainComplex.minus C) K) :
    (CochainComplex.plus D ⊓ CochainComplex.minus D)
      ((F.mapHomologicalComplex (.up ℤ)).obj K) := by
  obtain ⟨⟨a, _⟩, b, _⟩ := hK
  exact ⟨⟨a, inferInstance⟩, b, inferInstance⟩

end

variable {I : Type*} [SemilatticeSup I] {A : Type*} [Category* A] [Abelian A]
  {B : I → Type*} [∀ i, Category* (B i)] [∀ i, Abelian (B i)] {J : ∀ i, B i ⥤ A}

/-- The terms of a bounded complex lie in the essential image of one functor of the family. -/
private theorem exists_forall_essImage (hJ : ∀ i j, i ≤ j → (J i).essImage ≤ (J j).essImage)
    (h : ∀ M, ∃ i, (J i).essImage M) [∀ i, (J i).Additive] {K : CochainComplex A ℤ}
    (hK : (CochainComplex.plus A ⊓ CochainComplex.minus A) K) (i₀ : I) :
    ∃ i, i₀ ≤ i ∧ ∀ j, i ≤ j → ∀ n, (J j).essImage (K.X n) := by
  obtain ⟨⟨a, _⟩, b, _⟩ := hK
  classical
  choose i hi using h
  refine ⟨(insert i₀ ((Finset.Icc a b).image fun n ↦ i (K.X n))).sup' (by simp) id,
    Finset.le_sup' id (by simp), fun j hj n ↦ ?_⟩
  by_cases hn : n ∈ Finset.Icc a b
  · exact hJ _ _ ((Finset.le_sup' id (Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem (fun n ↦ i (K.X n)) hn))).trans hj) _ (hi _)
  · have h₀ : IsZero (K.X n) := by
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
      exact hn.elim (fun hn ↦ K.isZero_of_isStrictlyGE a n) fun hn ↦ K.isZero_of_isStrictlyLE b n
    exact ⟨_, ⟨((J j).map_isZero (isZero_zero (B j))).iso h₀⟩⟩

variable [HasDerivedCategory A] [∀ i, HasDerivedCategory (B i)] [∀ i, (J i).Additive]
  [∀ i, (J i).Full] [∀ i, (J i).Faithful] [∀ i, PreservesFiniteLimits (J i)]
  [∀ i, PreservesFiniteColimits (J i)]

omit [Abelian A] [HasDerivedCategory A] in
/-- The inverse of the image under `H` of a morphism that is `s` up to isomorphisms. -/
private theorem inv_map_of_eq {D : Type*} [Category* D] (H : A ⥤ D) {X Y X' Y' : A} (k : X ≅ Y)
    (k' : X' ≅ Y') {s : Y' ⟶ Y} {s' : X' ⟶ X} (hs : s' = k'.hom ≫ s ≫ k.inv) [IsIso (H.map s)]
    [IsIso (H.map s')] :
    CategoryTheory.inv (H.map s') = H.map k.hom ≫ CategoryTheory.inv (H.map s) ≫ H.map k'.inv := by
  apply IsIso.inv_eq_of_hom_inv_id
  rw [hs, H.map_comp, H.map_comp, Category.assoc, Category.assoc, ← H.map_comp_assoc k.inv,
    k.inv_hom_id, H.map_id, Category.id_comp, IsIso.hom_inv_id_assoc, ← H.map_comp,
    k'.hom_inv_id, H.map_id]

/-- Let `J i : B i ⥤ A` be a directed family of fully faithful exact functors of abelian categories
such that every object of `A` lies in the essential image of some `J i`.  Every morphism of `Dᵇ(A)`
is isomorphic to the image of a morphism of `Dᵇ(B i)` for some `i`. -/
theorem exists_arrow_iso_mapDerivedCategory_map
    (hJ : ∀ i j, i ≤ j → (J i).essImage ≤ (J j).essImage) (h : ∀ M, ∃ i, (J i).essImage M)
    {X Y : DerivedCategory A} (hX : TStructure.t.bounded X) (hY : TStructure.t.bounded Y)
    (φ : X ⟶ Y) :
    ∃ (i : I) (X' Y' : DerivedCategory (B i)) (φ' : X' ⟶ Y'), TStructure.t.bounded X' ∧
      TStructure.t.bounded Y' ∧
        Nonempty (Arrow.mk ((J i).mapDerivedCategory.map φ') ≅ Arrow.mk φ) := by
  obtain ⟨K, K', L, s, g, _, e, e', hK, hK', hL, rfl⟩ := exists_eq_inv_comp hX hY φ
  obtain ⟨i₀, -⟩ := h (K.X 0)
  obtain ⟨i₁, -, h₁⟩ := exists_forall_essImage hJ h hK i₀
  obtain ⟨i₂, h₁₂, h₂⟩ := exists_forall_essImage hJ h hK' i₁
  obtain ⟨i, h₂₃, h₃⟩ := exists_forall_essImage hJ h hL i₂
  obtain ⟨K₀, hK₀, ⟨k⟩⟩ := (J i).exists_iso_mapHomologicalComplex hK (h₁ i (h₁₂.trans h₂₃))
  obtain ⟨K₁, hK₁, ⟨k'⟩⟩ := (J i).exists_iso_mapHomologicalComplex hK' (h₂ i h₂₃)
  obtain ⟨L₀, hL₀, ⟨l⟩⟩ := (J i).exists_iso_mapHomologicalComplex hL (h₃ i le_rfl)
  let G := (J i).mapHomologicalComplex (.up ℤ)
  let s₀ : K₁ ⟶ K₀ := G.preimage (k'.hom ≫ s ≫ k.inv)
  let g₀ : K₁ ⟶ L₀ := G.preimage (k'.hom ≫ g ≫ l.inv)
  have hs : G.map s₀ = k'.hom ≫ s ≫ k.inv := G.map_preimage _
  have hg : G.map g₀ = k'.hom ≫ g ≫ l.inv := G.map_preimage _
  have hs' : IsIso (Q.map (G.map s₀)) := by
    rw [hs, Q.map_comp, Q.map_comp]
    infer_instance
  have hs₀ : IsIso (Q.map s₀) := by
    rw [isIso_Q_map_iff_quasiIso] at hs' ⊢
    exact (HomologicalComplex.quasiIso_map_iff_of_preservesHomology s₀ (J i)).1 hs'
  obtain ⟨ε⟩ := (J i).nonempty_arrow_iso_map_inv_comp s₀ g₀
  refine ⟨i, Q.obj K₀, Q.obj L₀, CategoryTheory.inv (Q.map s₀) ≫ Q.map g₀, bounded_Q_obj hK₀,
    bounded_Q_obj hL₀, ⟨ε ≪≫ Arrow.isoMk (Q.mapIso k ≪≫ e.symm) (Q.mapIso l ≪≫ e'.symm) ?_⟩⟩
  have h₄ : CategoryTheory.inv (Q.map (G.map s₀)) =
      Q.map k.hom ≫ CategoryTheory.inv (Q.map s) ≫ Q.map k'.inv := inv_map_of_eq Q k k' hs
  change (Q.map k.hom ≫ e.inv) ≫ e.hom ≫ (CategoryTheory.inv (Q.map s) ≫ Q.map g) ≫ e'.inv =
    (CategoryTheory.inv (Q.map (G.map s₀)) ≫ Q.map (G.map g₀)) ≫ Q.map l.hom ≫ e'.inv
  have h₅ : Q.map k'.inv ≫ Q.map (G.map g₀) ≫ Q.map l.hom = Q.map g := by
    simp [hg, ← Functor.map_comp]
  rw [h₄, ← h₅]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]

/-- Let `J i : B i ⥤ A` be a directed family of fully faithful exact functors of abelian categories
such that every object of `A` lies in the essential image of some `J i`.  A morphism of `Dᵇ(B i)`
which becomes zero in `D(A)` becomes zero in `D(B j)` for some `j ≥ i`, under every exact functor
`T : B i ⥤ B j` compatible with the functors to `A`. -/
theorem exists_mapDerivedCategory_map_eq_zero
    (hJ : ∀ i j, i ≤ j → (J i).essImage ≤ (J j).essImage) (h : ∀ M, ∃ i, (J i).essImage M) (i : I)
    {X Y : DerivedCategory (B i)} (hX : TStructure.t.bounded X) (hY : TStructure.t.bounded Y)
    (φ : X ⟶ Y) (hφ : (J i).mapDerivedCategory.map φ = 0) :
    ∃ j, i ≤ j ∧ ∀ (T : B i ⥤ B j) [T.Additive] [PreservesFiniteLimits T]
      [PreservesFiniteColimits T], Nonempty (T ⋙ J j ≅ J i) →
        T.mapDerivedCategory.map φ = 0 := by
  obtain ⟨K, K', L, s, g, _, e, e', hK, hK', hL, rfl⟩ := exists_eq_inv_comp hX hY φ
  let G := (J i).mapHomologicalComplex (.up ℤ)
  obtain ⟨C, t, hC, _, ⟨H⟩⟩ := exists_quasiIso_homotopy_zero
    ((J i).bounded_mapHomologicalComplex hK')
    ((J i).bounded_mapHomologicalComplex hL) (G.map g)
    ((J i).Q_map_mapHomologicalComplex_eq_zero ((map_fraction_eq_zero_iff _ s g e e').1 hφ))
  obtain ⟨j, hij, hj⟩ := exists_forall_essImage hJ h hC i
  refine ⟨j, hij, fun T _ _ _ ⟨τ⟩ ↦ (map_fraction_eq_zero_iff _ s g e e').2 ?_⟩
  obtain ⟨C₀, -, ⟨c⟩⟩ := (J j).exists_iso_mapHomologicalComplex hC (hj j le_rfl)
  let Gj := (J j).mapHomologicalComplex (.up ℤ)
  let GT := T.mapHomologicalComplex (.up ℤ)
  let σ : GT ⋙ Gj ≅ G := mapHomologicalComplexCompIso τ _
  let t₀ : C₀ ⟶ GT.obj K' := Gj.preimage (c.hom ≫ t ≫ σ.inv.app K')
  have ht : Gj.map t₀ = c.hom ≫ t ≫ σ.inv.app K' := Gj.map_preimage _
  have ht₀ : IsIso (Q.map t₀) := by
    rw [isIso_Q_map_iff_quasiIso,
      ← HomologicalComplex.quasiIso_map_iff_of_preservesHomology t₀ (J j)]
    exact ht ▸ inferInstance
  have h₁ : Homotopy (Gj.map (t₀ ≫ GT.map g)) (Gj.map 0) :=
    (Homotopy.ofEq (by
      rw [Gj.map_comp, ht, Category.assoc, Category.assoc, Category.assoc]
      exact congrArg (c.hom ≫ t ≫ ·) (σ.inv.naturality g).symm)).trans <|
    ((H.compRight (σ.inv.app L)).compLeft c.hom).trans (Homotopy.ofEq (by simp))
  have h₂ := Q_map_eq_of_homotopy _ ((J j).preimageHomotopy h₁)
  rw [Q.map_comp, Q.map_zero, Preadditive.IsIso.comp_left_eq_zero] at h₂
  exact (cancel_mono (T.mapDerivedCategoryFactors.hom.app L)).1
    ((T.mapDerivedCategoryFactors_hom_naturality g).trans (by rw [h₂, comp_zero, zero_comp]))

end CategoryTheory.Functor
