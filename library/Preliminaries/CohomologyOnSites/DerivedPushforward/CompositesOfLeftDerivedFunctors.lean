/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPushforward/
BaseChangeCompositionOnRingedTopoi.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import Mathlib.Algebra.Homology.HomotopyCategory
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

/-!
# Comparisons between composites of left derived functors

A left derived functor is determined by its comparison with the underived functor. Hence an
identity between transformations of composites of left derived functors follows from the identity
of the underived ones. This file states it for the associativity of composition isomorphisms and
for their naturality in each factor. It also gives these identities on the homotopy categories for
additive functors that satisfy them.

## Main results

* `leftDerived_comparison_assoc`: associativity of the comparisons of composites.
* `leftDerived_comparison_whiskerLeft`, `leftDerived_comparison_whiskerRight`: their naturality in
  the second and in the first functor.
* `mapHomotopyCategoryCompIso_assoc`, `whiskerLeft_mapHomotopyCategory_comp`,
  `whiskerRight_mapHomotopyCategory_comp`: the corresponding identities on homotopy categories.

## References

* [Stacks Project, Tag 0D6D](https://stacks.math.columbia.edu/tag/0D6D)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.Cohomology.DerivedBaseChangeComposition

/-! ### Homotopy categories -/

/-- Two composites of morphisms of complexes have equal images in the homotopy category if they
agree in each degree. -/
private theorem quotient_map_comp_eq_comp {A : Type*} [Category* A] [Preadditive A] {ι : Type*}
    {c : ComplexShape ι} {K L L' M : HomologicalComplex A c} {a : K ⟶ L} {b : L ⟶ M} {a' : K ⟶ L'}
    {b' : L' ⟶ M} (h : ∀ i, a.f i ≫ b.f i = a'.f i ≫ b'.f i) :
    (HomotopyCategory.quotient A c).map a ≫ (HomotopyCategory.quotient A c).map b =
      (HomotopyCategory.quotient A c).map a' ≫ (HomotopyCategory.quotient A c).map b' := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg _ (HomologicalComplex.hom_ext _ _ h)

/-- Composition isomorphisms of additive functors that satisfy the associativity identity induce
composition isomorphisms on the homotopy categories that satisfy it. -/
theorem mapHomotopyCategoryCompIso_assoc {C₀ C₁ C₂ C₃ : Type*}
    [Category* C₀] [Category* C₁] [Category* C₂] [Category* C₃]
    [Preadditive C₀] [Preadditive C₁] [Preadditive C₂] [Preadditive C₃]
    {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃}
    {F₀₂ : C₀ ⥤ C₂} {F₁₃ : C₁ ⥤ C₃} {F₀₃ : C₀ ⥤ C₃}
    [F₀₁.Additive] [F₁₂.Additive] [F₂₃.Additive]
    [F₀₂.Additive] [F₁₃.Additive] [F₀₃.Additive]
    (e₀₁₂ : F₀₁ ⋙ F₁₂ ≅ F₀₂) (e₁₂₃ : F₁₂ ⋙ F₂₃ ≅ F₁₃)
    (e₀₁₃ : F₀₁ ⋙ F₁₃ ≅ F₀₃) (e₀₂₃ : F₀₂ ⋙ F₂₃ ≅ F₀₃)
    (h : Functor.whiskerLeft F₀₁ e₁₂₃.hom ≫ e₀₁₃.hom =
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight e₀₁₂.hom F₂₃ ≫ e₀₂₃.hom)
    {ι : Type*} (c : ComplexShape ι) :
    Functor.whiskerLeft (F₀₁.mapHomotopyCategory c)
          (Functor.mapHomotopyCategoryCompIso e₁₂₃ c).hom ≫
        (Functor.mapHomotopyCategoryCompIso e₀₁₃ c).hom =
      (Functor.associator _ _ _).inv ≫
        Functor.whiskerRight (Functor.mapHomotopyCategoryCompIso e₀₁₂ c).hom
          (F₂₃.mapHomotopyCategory c) ≫
        (Functor.mapHomotopyCategoryCompIso e₀₂₃ c).hom := by
  ext ⟨K⟩
  exact (quotient_map_comp_eq_comp fun i ↦ by simpa using NatTrans.congr_app h (K.X i)).trans
    (Category.id_comp _).symm

section Whisker

variable {A₀ A₁ A₂ : Type*} [Category* A₀] [Category* A₁] [Category* A₂]
  [Preadditive A₀] [Preadditive A₁] [Preadditive A₂] {ι : Type*} (c : ComplexShape ι)

/-- If composition isomorphisms of additive functors are compatible with transformations of the
second factor and of the composite, then so are those on the homotopy categories. -/
theorem whiskerLeft_mapHomotopyCategory_comp {F₀₁ : A₀ ⥤ A₁} {F₁₂ F₁₂' : A₁ ⥤ A₂}
    {F₀₂ F₀₂' : A₀ ⥤ A₂} [F₀₁.Additive] [F₁₂.Additive] [F₁₂'.Additive] [F₀₂.Additive]
    [F₀₂'.Additive] (e : F₀₁ ⋙ F₁₂ ≅ F₀₂) (e' : F₀₁ ⋙ F₁₂' ≅ F₀₂') (κ : F₁₂ ⟶ F₁₂')
    (κ' : F₀₂ ⟶ F₀₂') (h : Functor.whiskerLeft F₀₁ κ ≫ e'.hom = e.hom ≫ κ') :
    Functor.whiskerLeft (F₀₁.mapHomotopyCategory c) (NatTrans.mapHomotopyCategory κ c) ≫
        (Functor.mapHomotopyCategoryCompIso e' c).hom =
      (Functor.mapHomotopyCategoryCompIso e c).hom ≫ NatTrans.mapHomotopyCategory κ' c := by
  ext ⟨K⟩
  exact quotient_map_comp_eq_comp fun i ↦ by simpa using NatTrans.congr_app h (K.X i)

/-- If composition isomorphisms of additive functors are compatible with transformations of the
first factor and of the composite, then so are those on the homotopy categories. -/
theorem whiskerRight_mapHomotopyCategory_comp {F₀₁ F₀₁' : A₀ ⥤ A₁} {F₁₂ : A₁ ⥤ A₂}
    {F₀₂ F₀₂' : A₀ ⥤ A₂} [F₀₁.Additive] [F₀₁'.Additive] [F₁₂.Additive] [F₀₂.Additive]
    [F₀₂'.Additive] (e : F₀₁ ⋙ F₁₂ ≅ F₀₂) (e' : F₀₁' ⋙ F₁₂ ≅ F₀₂') (κ : F₀₁ ⟶ F₀₁')
    (κ' : F₀₂ ⟶ F₀₂') (h : Functor.whiskerRight κ F₁₂ ≫ e'.hom = e.hom ≫ κ') :
    Functor.whiskerRight (NatTrans.mapHomotopyCategory κ c) (F₁₂.mapHomotopyCategory c) ≫
        (Functor.mapHomotopyCategoryCompIso e' c).hom =
      (Functor.mapHomotopyCategoryCompIso e c).hom ≫ NatTrans.mapHomotopyCategory κ' c := by
  ext ⟨K⟩
  exact quotient_map_comp_eq_comp fun i ↦ by simpa using NatTrans.congr_app h (K.X i)

end Whisker

/-! ### Left derived functors -/

/-- If the comparisons of four composites of left derived functors correspond to transformations
of the underived functors that satisfy the associativity identity, then they satisfy it. -/
theorem leftDerived_comparison_assoc
    {C₀ C₁ C₂ C₃ D₀ D₁ D₂ D₃ : Type*}
    [Category* C₀] [Category* C₁] [Category* C₂] [Category* C₃]
    [Category* D₀] [Category* D₁] [Category* D₂] [Category* D₃]
    {Q₀ : C₀ ⥤ D₀} {Q₁ : C₁ ⥤ D₁} {Q₂ : C₂ ⥤ D₂} {Q₃ : C₃ ⥤ D₃}
    {F₀₁ : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂} {F₂₃ : C₂ ⥤ C₃}
    {F₀₂ : C₀ ⥤ C₂} {F₁₃ : C₁ ⥤ C₃} {F₀₃ : C₀ ⥤ C₃}
    {L₀₁ : D₀ ⥤ D₁} {L₁₂ : D₁ ⥤ D₂} {L₂₃ : D₂ ⥤ D₃}
    {L₀₂ : D₀ ⥤ D₂} {L₁₃ : D₁ ⥤ D₃} {L₀₃ : D₀ ⥤ D₃}
    (α₀₁ : Q₀ ⋙ L₀₁ ⟶ F₀₁ ⋙ Q₁) (α₁₂ : Q₁ ⋙ L₁₂ ⟶ F₁₂ ⋙ Q₂)
    (α₂₃ : Q₂ ⋙ L₂₃ ⟶ F₂₃ ⋙ Q₃) (α₀₂ : Q₀ ⋙ L₀₂ ⟶ F₀₂ ⋙ Q₂)
    (α₁₃ : Q₁ ⋙ L₁₃ ⟶ F₁₃ ⋙ Q₃) (α₀₃ : Q₀ ⋙ L₀₃ ⟶ F₀₃ ⋙ Q₃)
    (W : MorphismProperty C₀) [Q₀.IsLocalization W] [L₀₃.IsLeftDerivedFunctor α₀₃ W]
    (c₀₁₂ : F₀₁ ⋙ F₁₂ ⟶ F₀₂) (c₁₂₃ : F₁₂ ⋙ F₂₃ ⟶ F₁₃)
    (c₀₁₃ : F₀₁ ⋙ F₁₃ ⟶ F₀₃) (c₀₂₃ : F₀₂ ⋙ F₂₃ ⟶ F₀₃)
    (d₀₁₂ : L₀₁ ⋙ L₁₂ ⟶ L₀₂) (d₁₂₃ : L₁₂ ⋙ L₂₃ ⟶ L₁₃)
    (d₀₁₃ : L₀₁ ⋙ L₁₃ ⟶ L₀₃) (d₀₂₃ : L₀₂ ⋙ L₂₃ ⟶ L₀₃)
    (fac₀₁₂ : ∀ M, d₀₁₂.app (Q₀.obj M) ≫ α₀₂.app M =
      L₁₂.map (α₀₁.app M) ≫ α₁₂.app (F₀₁.obj M) ≫ Q₂.map (c₀₁₂.app M))
    (fac₁₂₃ : ∀ M, d₁₂₃.app (Q₁.obj M) ≫ α₁₃.app M =
      L₂₃.map (α₁₂.app M) ≫ α₂₃.app (F₁₂.obj M) ≫ Q₃.map (c₁₂₃.app M))
    (fac₀₁₃ : ∀ M, d₀₁₃.app (Q₀.obj M) ≫ α₀₃.app M =
      L₁₃.map (α₀₁.app M) ≫ α₁₃.app (F₀₁.obj M) ≫ Q₃.map (c₀₁₃.app M))
    (fac₀₂₃ : ∀ M, d₀₂₃.app (Q₀.obj M) ≫ α₀₃.app M =
      L₂₃.map (α₀₂.app M) ≫ α₂₃.app (F₀₂.obj M) ≫ Q₃.map (c₀₂₃.app M))
    (hc : Functor.whiskerLeft F₀₁ c₁₂₃ ≫ c₀₁₃ =
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight c₀₁₂ F₂₃ ≫ c₀₂₃) :
    Functor.whiskerLeft L₀₁ d₁₂₃ ≫ d₀₁₃ =
      (Functor.associator _ _ _).inv ≫ Functor.whiskerRight d₀₁₂ L₂₃ ≫ d₀₂₃ := by
  apply L₀₃.leftDerived_ext α₀₃ W
  ext M
  have h := NatTrans.congr_app hc M
  have h₁ := d₁₂₃.naturality (α₀₁.app M)
  have h₂ := α₂₃.naturality (c₀₁₂.app M)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.associator_inv_app, Functor.comp_obj, Functor.comp_map, Category.id_comp,
    Category.assoc] at h h₁ h₂ ⊢
  rw [fac₀₁₃, fac₀₂₃, ← reassoc_of% h₁, reassoc_of% (fac₁₂₃ (F₀₁.obj M)), ← Q₃.map_comp, h,
    ← L₂₃.map_comp_assoc (d₀₁₂.app (Q₀.obj M)) (α₀₂.app M), fac₀₁₂]
  simp only [Functor.map_comp, Category.assoc, reassoc_of% h₂]

/-- If the comparisons of two composites of left derived functors and transformations of the
second factor and of the composite correspond to compatible transformations of the underived
functors, then they are compatible. -/
theorem leftDerived_comparison_whiskerLeft {C₀ C₁ C₂ D₀ D₁ D₂ : Type*} [Category* C₀]
    [Category* C₁] [Category* C₂] [Category* D₀] [Category* D₁] [Category* D₂]
    {Q₀ : C₀ ⥤ D₀} {Q₁ : C₁ ⥤ D₁} {Q₂ : C₂ ⥤ D₂} {F₀₁ : C₀ ⥤ C₁} {F₁₂ F₁₂' : C₁ ⥤ C₂}
    {F₀₂ F₀₂' : C₀ ⥤ C₂} {L₀₁ : D₀ ⥤ D₁} {L₁₂ L₁₂' : D₁ ⥤ D₂} {L₀₂ L₀₂' : D₀ ⥤ D₂}
    (α₀₁ : Q₀ ⋙ L₀₁ ⟶ F₀₁ ⋙ Q₁) (α₁₂ : Q₁ ⋙ L₁₂ ⟶ F₁₂ ⋙ Q₂) (α₁₂' : Q₁ ⋙ L₁₂' ⟶ F₁₂' ⋙ Q₂)
    (α₀₂ : Q₀ ⋙ L₀₂ ⟶ F₀₂ ⋙ Q₂) (α₀₂' : Q₀ ⋙ L₀₂' ⟶ F₀₂' ⋙ Q₂)
    (W : MorphismProperty C₀) [Q₀.IsLocalization W] [L₀₂'.IsLeftDerivedFunctor α₀₂' W]
    (c : F₀₁ ⋙ F₁₂ ⟶ F₀₂) (c' : F₀₁ ⋙ F₁₂' ⟶ F₀₂') (κ : F₁₂ ⟶ F₁₂') (κ' : F₀₂ ⟶ F₀₂')
    (d : L₀₁ ⋙ L₁₂ ⟶ L₀₂) (d' : L₀₁ ⋙ L₁₂' ⟶ L₀₂') (σ : L₁₂ ⟶ L₁₂') (σ' : L₀₂ ⟶ L₀₂')
    (fac : ∀ M, d.app (Q₀.obj M) ≫ α₀₂.app M =
      L₁₂.map (α₀₁.app M) ≫ α₁₂.app (F₀₁.obj M) ≫ Q₂.map (c.app M))
    (fac' : ∀ M, d'.app (Q₀.obj M) ≫ α₀₂'.app M =
      L₁₂'.map (α₀₁.app M) ≫ α₁₂'.app (F₀₁.obj M) ≫ Q₂.map (c'.app M))
    (hσ : ∀ M, σ.app (Q₁.obj M) ≫ α₁₂'.app M = α₁₂.app M ≫ Q₂.map (κ.app M))
    (hσ' : ∀ M, σ'.app (Q₀.obj M) ≫ α₀₂'.app M = α₀₂.app M ≫ Q₂.map (κ'.app M))
    (hc : Functor.whiskerLeft F₀₁ κ ≫ c' = c ≫ κ') :
    d ≫ σ' = Functor.whiskerLeft L₀₁ σ ≫ d' := by
  apply L₀₂'.leftDerived_ext α₀₂' W
  ext M
  have h := NatTrans.congr_app hc M
  have h₁ := σ.naturality (α₀₁.app M)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.comp_obj, Category.assoc]
    at h h₁ ⊢
  rw [hσ', reassoc_of% fac M, fac', ← reassoc_of% h₁, reassoc_of% (hσ (F₀₁.obj M)),
    ← Q₂.map_comp, ← Q₂.map_comp, h]

/-- If the comparisons of two composites of left derived functors and transformations of the
first factor and of the composite correspond to compatible transformations of the underived
functors, then they are compatible. -/
theorem leftDerived_comparison_whiskerRight {C₀ C₁ C₂ D₀ D₁ D₂ : Type*} [Category* C₀]
    [Category* C₁] [Category* C₂] [Category* D₀] [Category* D₁] [Category* D₂]
    {Q₀ : C₀ ⥤ D₀} {Q₁ : C₁ ⥤ D₁} {Q₂ : C₂ ⥤ D₂} {F₀₁ F₀₁' : C₀ ⥤ C₁} {F₁₂ : C₁ ⥤ C₂}
    {F₀₂ F₀₂' : C₀ ⥤ C₂} {L₀₁ L₀₁' : D₀ ⥤ D₁} {L₁₂ : D₁ ⥤ D₂} {L₀₂ L₀₂' : D₀ ⥤ D₂}
    (α₀₁ : Q₀ ⋙ L₀₁ ⟶ F₀₁ ⋙ Q₁) (α₀₁' : Q₀ ⋙ L₀₁' ⟶ F₀₁' ⋙ Q₁) (α₁₂ : Q₁ ⋙ L₁₂ ⟶ F₁₂ ⋙ Q₂)
    (α₀₂ : Q₀ ⋙ L₀₂ ⟶ F₀₂ ⋙ Q₂) (α₀₂' : Q₀ ⋙ L₀₂' ⟶ F₀₂' ⋙ Q₂)
    (W : MorphismProperty C₀) [Q₀.IsLocalization W] [L₀₂'.IsLeftDerivedFunctor α₀₂' W]
    (c : F₀₁ ⋙ F₁₂ ⟶ F₀₂) (c' : F₀₁' ⋙ F₁₂ ⟶ F₀₂') (κ : F₀₁ ⟶ F₀₁') (κ' : F₀₂ ⟶ F₀₂')
    (d : L₀₁ ⋙ L₁₂ ⟶ L₀₂) (d' : L₀₁' ⋙ L₁₂ ⟶ L₀₂') (σ : L₀₁ ⟶ L₀₁') (σ' : L₀₂ ⟶ L₀₂')
    (fac : ∀ M, d.app (Q₀.obj M) ≫ α₀₂.app M =
      L₁₂.map (α₀₁.app M) ≫ α₁₂.app (F₀₁.obj M) ≫ Q₂.map (c.app M))
    (fac' : ∀ M, d'.app (Q₀.obj M) ≫ α₀₂'.app M =
      L₁₂.map (α₀₁'.app M) ≫ α₁₂.app (F₀₁'.obj M) ≫ Q₂.map (c'.app M))
    (hσ : ∀ M, σ.app (Q₀.obj M) ≫ α₀₁'.app M = α₀₁.app M ≫ Q₁.map (κ.app M))
    (hσ' : ∀ M, σ'.app (Q₀.obj M) ≫ α₀₂'.app M = α₀₂.app M ≫ Q₂.map (κ'.app M))
    (hc : Functor.whiskerRight κ F₁₂ ≫ c' = c ≫ κ') :
    d ≫ σ' = Functor.whiskerRight σ L₁₂ ≫ d' := by
  apply L₀₂'.leftDerived_ext α₀₂' W
  ext M
  have h := NatTrans.congr_app hc M
  have h₁ := α₁₂.naturality (κ.app M)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app,
    Functor.comp_obj, Functor.comp_map, Category.assoc] at h h₁ ⊢
  rw [hσ', reassoc_of% fac M, fac', ← L₁₂.map_comp_assoc, hσ, L₁₂.map_comp_assoc,
    reassoc_of% h₁, ← Q₂.map_comp, ← Q₂.map_comp, h]

end DCAG.Cohomology.DerivedBaseChangeComposition

end
