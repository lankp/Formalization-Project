/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Preliminaries.DerivedCategories.HomotopyCategory.MappingConeInvRotate
public import Preliminaries.MoreOnAlgebra.Koszul.Tensor.Defs

/-!
# Exact functors on Koszul objects

Let `R` be a commutative ring and `x₁, …, x_q ∈ R`.  The morphisms `ι` and `π` of the objects
`K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` and `K(x₁)[-1] ⊗^L ⋯ ⊗^L K(x_q)[-1]` are composites of morphisms which sit
in distinguished triangles with multiplication by one `x_i`.  Hence an exact functor on `D(R)` which
sends the multiplications by the `x_i` to zero sends `ι` to a split monomorphism and `π` to a split
epimorphism, and one which sends the multiplications by one `x_i` to isomorphisms sends both objects
to zero.

## Main results

* `DerivedCategory.Koszul.coneπ_eq`: `π(y)` is the projection of the mapping cone of `y`.
* `DerivedCategory.Koszul.ι_cons`, `π_cons`: `ι` and `π` as composites.
* `DerivedCategory.Koszul.exists_obj_iso_and_dualObj_iso`: any factor can be put first.
* `DerivedCategory.Koszul.isSplitMono_map_ι_and_isSplitEpi_map_π`: the splittings.
* `DerivedCategory.Koszul.isZero_map_obj_and_isZero_map_dualObj`: the vanishing.
* `DerivedCategory.Koszul.prop_map_obj_and_prop_map_dualObj`: a triangulated subcategory that
  contains `F(R)` contains the images of both objects.

## References

* [Lan26m] P. Lank, Lemma 2.16.

## Tags

Koszul complex, distinguished triangle, split monomorphism
-/

public section

universe w v u u'

open CategoryTheory Limits MonoidalCategory Pretriangulated DerivedCategory.DerivedTensor

namespace DerivedCategory.Koszul

section Triangle

variable {C : Type u'} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A distinguished triangle `X ⟶ X ⟶ Z ⟶ X[1]`, with `X` replaced by an isomorphic object. -/
private theorem exists_distinguished_of_iso₁₂ {E X Z : C} (e : E ≅ X) {f : X ⟶ X} {g : X ⟶ Z}
    (h : ∃ δ, Triangle.mk f g δ ∈ distTriang C) {m : E ⟶ E} (hm : m ≫ e.hom = e.hom ≫ f) :
    ∃ δ, Triangle.mk m (e.hom ≫ g) δ ∈ distTriang C := by
  obtain ⟨δ, hT⟩ := h
  refine ⟨δ ≫ e.inv⟦1⟧', isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ e e (Iso.refl _) hm (Category.comp_id _) ?_)⟩
  simp [← Functor.map_comp]

/-- A distinguished triangle `Z ⟶ X ⟶ X ⟶ Z[1]`, with `X` replaced by an isomorphic object. -/
private theorem exists_distinguished_of_iso₂₃ {E X Z : C} (e : E ≅ X) {a : Z ⟶ X} {f : X ⟶ X}
    (h : ∃ δ, Triangle.mk a f δ ∈ distTriang C) {m : E ⟶ E} (hm : m ≫ e.hom = e.hom ≫ f) :
    ∃ δ, Triangle.mk (a ≫ e.inv) m δ ∈ distTriang C := by
  obtain ⟨δ, hT⟩ := h
  refine ⟨e.hom ≫ δ, isomorphic_distinguished _ hT _
    (Triangle.isoMk _ _ (Iso.refl _) e e ?_ hm ?_)⟩ <;> simp

private theorem isSplitMono_of_eq_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} [IsSplitMono f]
    (_ : Mono g) {h : X ⟶ Z} (e : h = f ≫ g) : IsSplitMono h :=
  have := isSplitMono_of_mono g
  e ▸ inferInstance

private theorem isSplitEpi_of_eq_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (_ : Epi f)
    [IsSplitEpi g] {h : X ⟶ Z} (e : h = f ≫ g) : IsSplitEpi h :=
  have := isSplitEpi_of_epi f
  e ▸ inferInstance

end Triangle

variable {R : Type u} [CommRing R] [HasDerivedCategory.{w} (ModuleCat.{u} R)]

/-- The Koszul complex of the empty sequence is the unit. -/
@[simp] theorem obj_nil : obj ([] : List R) = 𝟙_ _ := rfl

/-- The Koszul complex of $y, x$ is $K(y)\otimes K(x)$. -/
@[simp] theorem obj_cons (y : R) (x : List R) : obj (y :: x) = cone y ⊗ obj x := rfl

/-- The dual Koszul complex of the empty sequence is the unit. -/
@[simp] theorem dualObj_nil : dualObj ([] : List R) = 𝟙_ _ := rfl

/-- The dual Koszul complex of $y, x$ is $K(y)[-1]\otimes K(x)^\vee$. -/
@[simp] theorem dualObj_cons (y : R) (x : List R) :
    dualObj (y :: x) = (cone y)⟦(-1 : ℤ)⟧ ⊗ dualObj x := rfl

/-- The map `ι` of the empty sequence is the identity. -/
@[simp] theorem ι_nil : ι ([] : List R) = 𝟙 _ := rfl

/-- The map `π` of the empty sequence is the identity. -/
@[simp] theorem π_nil : π ([] : List R) = 𝟙 _ := rfl

/-- The morphism `ι` for `y, x₁, …, x_q` is the composite of `ι` for `x₁, …, x_q` and of
`ι(y) ⊗ K(x₁) ⊗ ⋯ ⊗ K(x_q)`. -/
theorem ι_cons (y : R) (x : List R) :
    ι (y :: x) = ι x ≫ (λ_ _).inv ≫ coneι y ▷ obj x := by
  change (λ_ _).inv ≫ (coneι y ⊗ₘ ι x) = _
  rw [tensorHom_def', leftUnitor_inv_naturality_assoc]

/-- The morphism `π` for `y, x₁, …, x_q` is the composite of `π(y) ⊗ K(x₁)[-1] ⊗ ⋯ ⊗ K(x_q)[-1]` and
of `π` for `x₁, …, x_q`. -/
theorem π_cons (y : R) (x : List R) :
    π (y :: x) = (coneπ y ▷ dualObj x ≫ (λ_ _).hom) ≫ π x := by
  change (coneπ y ⊗ₘ π x) ≫ (λ_ _).hom = _
  rw [MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc, leftUnitor_naturality]

/-- The triangle `R ⟶ R ⟶ K(y) ⟶ R[1]` of the mapping cone is distinguished. -/
theorem coneTriangle_distinguished (y : R) : coneTriangle y ∈ distTriang _ :=
  mappingCone_triangle_distinguished _

/-- The morphism `π(y) : K(y)[-1] ⟶ R` is given by the morphism of complexes `(triangle
y).invRotate.mor₁`, where `triangle y` is the triangle of the mapping cone of `y : R ⟶ R`. By
`CochainComplex.mappingCone.triangle_invRotate_mor₁_f` this is the projection of `K(y)[-1]` onto its
term `R` in degree `0`, without a sign. -/
theorem coneπ_eq (y : R) :
    coneπ y = (Q.commShiftIso (-1 : ℤ)).inv.app _ ≫
      Q.map (CochainComplex.mappingCone.triangle ((CochainComplex.singleFunctor
        (ModuleCat.{u} R) 0).map (y • 𝟙 (ModuleCat.of R R)))).invRotate.mor₁ ≫ (unitIso R).inv :=
  (congrArg (· ≫ (unitIso R).inv) (mapTriangle_invRotate_mor₁ _)).trans (Category.assoc _ _ _)

/-- Multiplication by `y` on the unit `R` of `D(R)`, and on the module `R` in degree `0`. -/
private theorem smul_id_comp_unitIso_hom (y : R) : (y • 𝟙 (𝟙_ _)) ≫ (unitIso R).hom =
    (unitIso R).hom ≫ (singleFunctor (ModuleCat.{u} R) 0).map (y • 𝟙 (ModuleCat.of R R)) := by
  rw [Functor.map_smul, CategoryTheory.Functor.map_id, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- The distinguished triangle `R ⟶ R ⟶ K(y) ⟶ R[1]` with the morphisms `y` and `ι(y)`. -/
theorem exists_distinguished_coneι (y : R) :
    ∃ δ, Triangle.mk (y • 𝟙 (𝟙_ (DerivedCategory (ModuleCat.{u} R)))) (coneι y) δ ∈ distTriang _ :=
  exists_distinguished_of_iso₁₂ (unitIso R) ⟨_, coneTriangle_distinguished y⟩
    (smul_id_comp_unitIso_hom y)

/-- The distinguished triangle `K(y)[-1] ⟶ R ⟶ R ⟶ K(y)` with the morphisms `π(y)` and `y`. -/
theorem exists_distinguished_coneπ (y : R) :
    ∃ δ, Triangle.mk (coneπ y) (y • 𝟙 (𝟙_ (DerivedCategory (ModuleCat.{u} R)))) δ ∈ distTriang _ :=
  exists_distinguished_of_iso₂₃ (unitIso R)
    ⟨_, inv_rot_of_distTriang _ (coneTriangle_distinguished y)⟩ (smul_id_comp_unitIso_hom y)

/-- The tensor product of a distinguished triangle with an object on the right. -/
private theorem exists_distinguished_whiskerRight {X Y Z : DerivedCategory (ModuleCat.{u} R)}
    {f : X ⟶ Y} {g : Y ⟶ Z} (A : DerivedCategory (ModuleCat.{u} R))
    (h : ∃ δ, Triangle.mk f g δ ∈ distTriang _) :
    ∃ δ, Triangle.mk (f ▷ A) (g ▷ A) δ ∈ distTriang _ := by
  obtain ⟨δ, hT⟩ := h
  refine ⟨(β_ _ _).hom ≫ (((tensorLeft A).mapTriangle.obj (Triangle.mk f g δ)).mor₃ :
    A ⊗ Z ⟶ (A ⊗ X)⟦(1 : ℤ)⟧) ≫ (β_ X A).inv⟦(1 : ℤ)⟧', isomorphic_distinguished _
      ((tensorLeft A).map_distinguished _ hT) _ (Triangle.isoMk _ _ (β_ X A) (β_ Y A) (β_ Z A)
        (BraidedCategory.braiding_naturality_left f A)
        (BraidedCategory.braiding_naturality_left g A) ?_)⟩
  have : (β_ X A).inv⟦(1 : ℤ)⟧' ≫ (β_ X A).hom⟦(1 : ℤ)⟧' = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  exact (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
    ((congrArg _ this).trans (Category.comp_id _))))

/-- Multiplication by `y` on `R ⊗ A` and on `A`. -/
private theorem smul_id_comp_leftUnitor_inv (y : R) (A : DerivedCategory (ModuleCat.{u} R)) :
    (y • 𝟙 A) ≫ (λ_ A).inv = (λ_ A).inv ≫ (y • 𝟙 (𝟙_ _)) ▷ A := by
  rw [MonoidalLinear.smul_whiskerRight, id_whiskerRight, Linear.smul_comp, Linear.comp_smul,
    Category.id_comp, Category.comp_id]

/-- The distinguished triangle `A ⟶ A ⟶ K(y) ⊗ A ⟶ A[1]` with the morphisms `y` and `ι(y) ⊗ A`. -/
theorem exists_distinguished_coneι_whiskerRight (y : R) (A : DerivedCategory (ModuleCat.{u} R)) :
    ∃ δ, Triangle.mk (y • 𝟙 A) ((λ_ A).inv ≫ coneι y ▷ A) δ ∈ distTriang _ :=
  exists_distinguished_of_iso₁₂ (λ_ A).symm
    (exists_distinguished_whiskerRight A (exists_distinguished_coneι y))
    (smul_id_comp_leftUnitor_inv y A)

/-- The distinguished triangle `K(y)[-1] ⊗ A ⟶ A ⟶ A` with the morphisms `π(y) ⊗ A` and `y`. -/
theorem exists_distinguished_coneπ_whiskerRight (y : R) (A : DerivedCategory (ModuleCat.{u} R)) :
    ∃ δ, Triangle.mk (coneπ y ▷ A ≫ (λ_ A).hom) (y • 𝟙 A) δ ∈ distTriang _ :=
  exists_distinguished_of_iso₂₃ (λ_ A).symm
    (exists_distinguished_whiskerRight A (exists_distinguished_coneπ y))
    (smul_id_comp_leftUnitor_inv y A)

/-- By commutativity of the tensor product, `K(x₁) ⊗ ⋯ ⊗ K(x_q)` is the tensor product of any of its
factors with some object, and so is `K(x₁)[-1] ⊗ ⋯ ⊗ K(x_q)[-1]`. -/
theorem exists_obj_iso_and_dualObj_iso {y : R} {x : List R} (hy : y ∈ x) :
    (∃ A, Nonempty (obj x ≅ cone y ⊗ A)) ∧
      ∃ A, Nonempty (dualObj x ≅ (cone y)⟦(-1 : ℤ)⟧ ⊗ A) := by
  induction x with
  | nil => cases hy
  | cons z x ih =>
    have h {P Q A Z : DerivedCategory (ModuleCat.{u} R)} (e : P ≅ Q ⊗ A) :
        Nonempty (Z ⊗ P ≅ Q ⊗ Z ⊗ A) :=
      ⟨whiskerLeftIso Z e ≪≫ (α_ _ _ _).symm ≪≫ whiskerRightIso (β_ _ _) A ≪≫ α_ _ _ _⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact ⟨⟨_, ⟨Iso.refl _⟩⟩, _, ⟨Iso.refl _⟩⟩
    · obtain ⟨⟨A, ⟨e⟩⟩, A', ⟨e'⟩⟩ := ih hy
      exact ⟨⟨_, h e⟩, _, h e'⟩

section Functor

variable {C : Type u'} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
  (F : DerivedCategory (ModuleCat.{u} R) ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]

/-- Let `F` be an exact functor on `D(R)` which sends multiplication by each `x_i` to zero.  Then
`F(ι)` is a split monomorphism and `F(π)` is a split epimorphism: they are composites of morphisms
`F(ι(x_i) ⊗ A)` and `F(π(x_i) ⊗ A)`, which split since the third morphism of their triangle is
`F(x_i) = 0`. -/
theorem isSplitMono_map_ι_and_isSplitEpi_map_π {x : List R}
    (h : ∀ y ∈ x, ∀ A, F.map (y • 𝟙 A) = 0) :
    IsSplitMono (F.map (ι x)) ∧ IsSplitEpi (F.map (π x)) := by
  induction x with
  | nil =>
    exact ⟨inferInstanceAs (IsSplitMono (F.map (𝟙 (𝟙_ _)))),
      inferInstanceAs (IsSplitEpi (F.map (𝟙 (𝟙_ _))))⟩
  | cons y x ih =>
    obtain ⟨_, _⟩ := ih fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
    obtain ⟨δ, hT⟩ := exists_distinguished_coneι_whiskerRight y (obj x)
    obtain ⟨δ', hT'⟩ := exists_distinguished_coneπ_whiskerRight y (dualObj x)
    exact ⟨isSplitMono_of_eq_comp
        (Triangle.mono₂ _ (F.map_distinguished _ hT) (h y List.mem_cons_self _))
        ((congrArg F.map (ι_cons y x)).trans (F.map_comp _ _)),
      isSplitEpi_of_eq_comp
        (Triangle.epi₁ _ (F.map_distinguished _ hT') (h y List.mem_cons_self _))
        ((congrArg F.map (π_cons y x)).trans (F.map_comp _ _))⟩

/-- An exact functor on `D(R)` that sends multiplication by some `x_i` to isomorphisms sends
`K(x₁) ⊗ ⋯ ⊗ K(x_q)` and `K(x₁)[-1] ⊗ ⋯ ⊗ K(x_q)[-1]` to zero. -/
theorem isZero_map_obj_and_isZero_map_dualObj {x : List R} {y : R} (hy : y ∈ x)
    (h : ∀ A, IsIso (F.map (y • 𝟙 A))) : IsZero (F.obj (obj x)) ∧ IsZero (F.obj (dualObj x)) := by
  obtain ⟨⟨A, ⟨e⟩⟩, A', ⟨e'⟩⟩ := exists_obj_iso_and_dualObj_iso hy
  obtain ⟨δ, hT⟩ := exists_distinguished_coneι_whiskerRight y A
  obtain ⟨δ', hT'⟩ := exists_distinguished_coneπ_whiskerRight y A'
  exact ⟨((Triangle.isZero₃_iff_isIso₁ _ (F.map_distinguished _ hT)).2 (h A)).of_iso (F.mapIso e),
    ((Triangle.isZero₁_iff_isIso₂ _ (F.map_distinguished _ hT')).2 (h A')).of_iso (F.mapIso e')⟩

/-- Let `F` be an exact functor on `D(R)` and `P` a triangulated subcategory which contains `F(R)`.
Then `P` contains `F(K(x₁) ⊗ ⋯ ⊗ K(x_q))` and `F(K(x₁)[-1] ⊗ ⋯ ⊗ K(x_q)[-1])`. -/
theorem prop_map_obj_and_prop_map_dualObj (P : ObjectProperty C) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (h : P (F.obj (𝟙_ _))) (x : List R) :
    P (F.obj (obj x)) ∧ P (F.obj (dualObj x)) := by
  induction x with
  | nil => exact ⟨h, h⟩
  | cons y x ih =>
    obtain ⟨δ, hT⟩ := exists_distinguished_coneι_whiskerRight y (obj x)
    obtain ⟨δ', hT'⟩ := exists_distinguished_coneπ_whiskerRight y (dualObj x)
    exact ⟨P.ext_of_isTriangulatedClosed₃ _ (F.map_distinguished _ hT) ih.1 ih.1,
      P.ext_of_isTriangulatedClosed₁ _ (F.map_distinguished _ hT') ih.2 ih.2⟩

end Functor

end DerivedCategory.Koszul
