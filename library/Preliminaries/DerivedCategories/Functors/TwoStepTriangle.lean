/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.Functors.TwoStepTriangle.Defs
public import Preliminaries.DerivedCategories.SingleDegree
public import Preliminaries.DerivedCategories.Triangulated.TriangleConj
public import Preliminaries.DerivedCategories.TruncationHomology
import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing

/-!
# Objects of the derived category with cohomology in degrees `-1` and `0`

Let `X` be an object of the derived category of an abelian category with cohomology only in the
degrees `-1` and `0`, together with isomorphisms `H⁰(X) ≅ A₀` and `H⁻¹(X) ≅ A₁`.  The truncation
triangle of `X` for the canonical t-structure is a distinguished triangle
`A₁[1] ⟶ X ⟶ A₀ ⟶ A₁[1][1]`, whose last morphism is the connecting morphism `A₀ ⟶ A₁[2]`.
The isomorphism `H⁻¹(A[1]) ≅ A` is `DerivedCategory.homologyShiftSingleIso`, in
`TwoStepTriangle/Defs.lean`.

## Main definitions

* `DerivedCategory.twoStepTriangle`: the triangle `A₁[1] ⟶ X ⟶ A₀ ⟶ A₁[1][1]`.
* `DerivedCategory.twoStepConnectingHom`: the connecting morphism `A₀ ⟶ A₁[2]`.

## Main results

* `DerivedCategory.twoStepTriangle_distinguished`.
* `DerivedCategory.homologyFunctor_map_twoStepTriangle_mor₁`,
  `DerivedCategory.homologyFunctor_map_twoStepTriangle_mor₂`: the first two morphisms of the
  triangle induce the given isomorphisms on `H⁻¹` and `H⁰`.
* `DerivedCategory.twoStepConnectingHom_naturality`: the connecting morphism is natural.
-/

@[expose] public section

open CategoryTheory Category Pretriangulated

universe w v u

noncomputable section

namespace DerivedCategory

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

open TStructure (t)

/-- A morphism from an object in degrees `≤ n` to an object in degrees `≥ n` is determined by the
map it induces on `Hⁿ` (AxiomMath's
`DerivedCategory.bijective_homologyFunctor_map_of_isLE_of_isGE`). -/
lemma hom_ext_of_homologyFunctor_map {X Y : DerivedCategory C} (n : ℤ) [X.IsLE n] [Y.IsGE n]
    {f g : X ⟶ Y} (h : (homologyFunctor C n).map f = (homologyFunctor C n).map g) : f = g :=
  (bijective_homologyFunctor_map_of_isLE_of_isGE X Y n).1 h

/-- The isomorphism `X ≅ M[-n]` of an isomorphism `φ : Hⁿ(X) ≅ M` induces `φ` on `Hⁿ`. -/
@[reassoc]
lemma homologyFunctor_map_isoSingleFunctorOfHomologyIso_hom (X : DerivedCategory C) (n : ℤ)
    [X.IsGE n] [X.IsLE n] {M : C} (φ : (homologyFunctor C n).obj X ≅ M) :
    (homologyFunctor C n).map (isoSingleFunctorOfHomologyIso X n φ).hom ≫
      (singleFunctorCompHomologyFunctorIso C n).hom.app M = φ.hom := by
  have nat := (singleFunctorCompHomologyFunctorIso C n).hom.naturality φ.hom
  rw [isoSingleFunctorOfHomologyIso_hom, Functor.map_comp, assoc]
  exact (congrArg (_ ≫ ·) nat).trans
    ((homologyFunctor_map_isoSingleFunctorHomology_hom_assoc X n _).trans rfl)

/-- The isomorphism from the object `A` placed in degree `-1` to `A[1]` is natural in `A`. -/
@[reassoc]
lemma shiftSingleIso_inv_naturality {A B : C} (f : A ⟶ B) :
    (singleFunctor C (-1)).map f ≫ (shiftSingleIso B).inv =
      (shiftSingleIso A).inv ≫ ((singleFunctor C 0).map f)⟦(1 : ℤ)⟧' :=
  ((singleFunctors C).shiftIso 1 (-1) 0 (by lia)).inv.naturality f

/-- The isomorphism `H⁻¹(A[1]) ≅ A` is the map induced on `H⁻¹` by the isomorphism of `A[1]` with
`A` placed in degree `-1`, followed by the identification of the cohomology of that object with
`A`. -/
lemma homologyShiftSingleIso_hom (A : C) :
    (homologyShiftSingleIso A).hom = (homologyFunctor C (-1)).map (shiftSingleIso A).hom ≫
      (singleFunctorCompHomologyFunctorIso C (-1)).hom.app A :=
  rfl

/-- The object `A[1]` is in degrees `≥ -1`. -/
instance instIsGEShiftSingle (A : C) : (((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧).IsGE (-1) :=
  t.isGE_of_iso (shiftSingleIso A).symm (-1)

/-- The object `A[1]` is in degrees `≤ -1`. -/
instance instIsLEShiftSingle (A : C) : (((singleFunctor C 0).obj A)⟦(1 : ℤ)⟧).IsLE (-1) :=
  t.isLE_of_iso (shiftSingleIso A).symm (-1)

section TwoStep

variable (X : DerivedCategory C) {A₀ A₁ : C} (h₀ : (homologyFunctor C 0).obj X ≅ A₀)
  (h₁ : (homologyFunctor C (-1)).obj X ≅ A₁)

/-- For `X` in degrees `≤ 0`, the truncation `τ^{≥ 0} X` is `H⁰(X)` in degree zero. -/
def truncGEZeroIso [X.IsLE 0] : (t.truncGE 0).obj X ≅ (singleFunctor C 0).obj A₀ :=
  isoSingleFunctorOfHomologyIso _ 0 ((homologyTruncGEIso X 0 0 le_rfl).symm ≪≫ h₀)

/-- For `X` in degrees `≥ -1`, the truncation `τ^{≤ -1} X` is `H⁻¹(X)[1]`. -/
def truncLENegOneIso [X.IsGE (-1)] :
    (t.truncLE (-1)).obj X ≅ ((singleFunctor C 0).obj A₁)⟦(1 : ℤ)⟧ :=
  isoSingleFunctorOfHomologyIso _ (-1) (homologyTruncLEIso X (-1) (-1) le_rfl ≪≫ h₁) ≪≫
    (shiftSingleIso A₁).symm

variable [X.IsLE 0] [X.IsGE (-1)]

/-- The truncation triangle `A₁[1] ⟶ X ⟶ A₀ ⟶ A₁[1][1]` of an object `X` with cohomology only in
the degrees `-1` and `0`, for isomorphisms `H⁰(X) ≅ A₀` and `H⁻¹(X) ≅ A₁`. -/
def twoStepTriangle : Triangle (DerivedCategory C) :=
  ((t.triangleLEGE (-1) 0 (by lia)).obj X).conj (truncLENegOneIso X h₁) (truncGEZeroIso X h₀)

/-- The truncation triangle `A₁[1] ⟶ X ⟶ A₀ ⟶ A₁[1][1]` is distinguished. -/
lemma twoStepTriangle_distinguished : twoStepTriangle X h₀ h₁ ∈ distTriang _ :=
  conj_distinguished _ (t.triangleLEGE_distinguished (-1) 0 (by lia) _) _ _

/-- The first morphism `A₁[1] ⟶ X` of the truncation triangle induces the inverse of
`H⁻¹(X) ≅ A₁`. -/
@[reassoc]
lemma homologyFunctor_map_twoStepTriangle_mor₁ :
    (homologyFunctor C (-1)).map (twoStepTriangle X h₀ h₁).mor₁ ≫ h₁.hom =
      (homologyShiftSingleIso A₁).hom := by
  have e : (truncLENegOneIso X h₁).hom ≫ (shiftSingleIso A₁).hom =
      (isoSingleFunctorOfHomologyIso _ (-1)
        (homologyTruncLEIso X (-1) (-1) le_rfl ≪≫ h₁)).hom := by
    rw [truncLENegOneIso, Iso.trans_hom, Iso.symm_hom, assoc, Iso.inv_hom_id, comp_id]
  have k : (homologyFunctor C (-1)).map (truncLENegOneIso X h₁).hom ≫
      (homologyShiftSingleIso A₁).hom =
        (homologyFunctor C (-1)).map ((t.truncLEι (-1)).app X) ≫ h₁.hom := by
    rw [homologyShiftSingleIso_hom, ← Functor.map_comp_assoc, e,
      homologyFunctor_map_isoSingleFunctorOfHomologyIso_hom, Iso.trans_hom,
      homologyTruncLEIso_hom]
  have key : (homologyFunctor C (-1)).map
      ((truncLENegOneIso X h₁).inv ≫ (show _ ⟶ X from (t.truncLEι (-1)).app X)) ≫ h₁.hom =
        (homologyShiftSingleIso A₁).hom := by
    rw [Functor.map_comp, assoc]
    exact (congrArg (_ ≫ ·) k.symm).trans ((truncLENegOneIso X h₁).inv_hom_id_map_assoc _ _)
  exact key

/-- The second morphism `X ⟶ A₀` of the truncation triangle induces `H⁰(X) ≅ A₀`. -/
@[reassoc]
lemma homologyFunctor_map_twoStepTriangle_mor₂ :
    (homologyFunctor C 0).map (twoStepTriangle X h₀ h₁).mor₂ ≫
      (singleFunctorCompHomologyFunctorIso C 0).hom.app A₀ = h₀.hom := by
  have key : (homologyFunctor C 0).map
      ((show X ⟶ _ from (t.truncGEπ 0).app X) ≫ (truncGEZeroIso X h₀).hom) ≫
        (singleFunctorCompHomologyFunctorIso C 0).hom.app A₀ = h₀.hom := by
    rw [Functor.map_comp, assoc, truncGEZeroIso,
      homologyFunctor_map_isoSingleFunctorOfHomologyIso_hom, Iso.trans_hom, Iso.symm_hom,
      ← homologyTruncGEIso_hom _ _ _ le_rfl]
    exact (homologyTruncGEIso X 0 0 le_rfl).hom_inv_id_assoc h₀.hom
  exact key

/-- The connecting morphism `A₀ ⟶ A₁[2]` of an object `X` with cohomology only in the degrees
`-1` and `0`, for isomorphisms `H⁰(X) ≅ A₀` and `H⁻¹(X) ≅ A₁`. -/
def twoStepConnectingHom :
    (singleFunctor C 0).obj A₀ ⟶ ((singleFunctor C 0).obj A₁)⟦(2 : ℤ)⟧ :=
  (twoStepTriangle X h₀ h₁).mor₃ ≫
    (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 (by lia)).inv.app _

/-- The connecting morphism is the third morphism of the truncation triangle, up to the
identification of `A₁[1][1]` with `A₁[2]`. -/
lemma twoStepConnectingHom_eq :
    twoStepConnectingHom X h₀ h₁ = (twoStepTriangle X h₀ h₁).mor₃ ≫
      (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 (by lia)).inv.app _ :=
  rfl

end TwoStep

section Naturality

variable {X Y : DerivedCategory C} (m : X ⟶ Y) {A₀ A₁ B₀ B₁ : C}
  (h₀ : (homologyFunctor C 0).obj X ≅ A₀) (h₁ : (homologyFunctor C (-1)).obj X ≅ A₁)
  (k₀ : (homologyFunctor C 0).obj Y ≅ B₀) (k₁ : (homologyFunctor C (-1)).obj Y ≅ B₁)
  (c : A₀ ⟶ B₀) (a : A₁ ⟶ B₁)

/-- The identification of `τ^{≥ 0} X` with `H⁰(X)` is natural in `X`. -/
lemma truncGE_map_comp_truncGEZeroIso_hom [X.IsLE 0] [Y.IsLE 0]
    (hm₀ : (homologyFunctor C 0).map m ≫ k₀.hom = h₀.hom ≫ c) :
    (t.truncGE 0).map m ≫ (truncGEZeroIso Y k₀).hom =
      (truncGEZeroIso X h₀).hom ≫ (singleFunctor C 0).map c := by
  refine isoSingleFunctorOfHomologyIso_hom_naturality 0 _ _ _ c ?_
  rw [Iso.trans_hom, Iso.trans_hom, Iso.symm_hom, Iso.symm_hom,
    homologyTruncGEIso_inv_naturality_assoc, hm₀, assoc]

/-- The identification of `τ^{≤ -1} X` with `H⁻¹(X)[1]` is natural in `X`. -/
lemma truncLE_map_comp_truncLENegOneIso_hom [X.IsGE (-1)] [Y.IsGE (-1)]
    (hm₁ : (homologyFunctor C (-1)).map m ≫ k₁.hom = h₁.hom ≫ a) :
    (t.truncLE (-1)).map m ≫ (truncLENegOneIso Y k₁).hom =
      (truncLENegOneIso X h₁).hom ≫ ((singleFunctor C 0).map a)⟦(1 : ℤ)⟧' := by
  rw [truncLENegOneIso, truncLENegOneIso, Iso.trans_hom, Iso.trans_hom, Iso.symm_hom,
    Iso.symm_hom, isoSingleFunctorOfHomologyIso_hom_naturality_assoc (-1) _
      (homologyTruncLEIso X (-1) (-1) le_rfl ≪≫ h₁) _ a
      (by rw [Iso.trans_hom, Iso.trans_hom, homologyTruncLEIso_hom_naturality_assoc, hm₁, assoc]),
    shiftSingleIso_inv_naturality, assoc]

/-- The diagram chase in the proof of `twoStepConnectingHom_naturality`. -/
private lemma twoStepConnectingHom_naturality_diagram {𝒟 : Type*} [Category* 𝒟]
    {S T U V W S' T' U' V' W' : 𝒟} (i : S ⟶ T) (d : T ⟶ U) (l : U ⟶ V) (s : V ⟶ W) (i' : S' ⟶ T')
    (d' : T' ⟶ U') (l' : U' ⟶ V') (s' : V' ⟶ W') (γ : S ⟶ S') (γ' : T ⟶ T') (α' : U ⟶ U')
    (α : V ⟶ V') (α₂ : W ⟶ W') (w₁ : s ≫ α₂ = α ≫ s') (w₂ : l ≫ α = α' ≫ l') (w₃ : d ≫ α' = γ' ≫ d')
    (w₄ : i ≫ γ' = γ ≫ i') : ((i ≫ d ≫ l) ≫ s) ≫ α₂ = γ ≫ (i' ≫ d' ≫ l') ≫ s' := by
  simp only [assoc, w₁, reassoc_of% w₂, reassoc_of% w₃, reassoc_of% w₄]

/-- The connecting morphisms of objects with cohomology only in the degrees `-1` and `0` are
natural: if `m : X ⟶ Y` induces `c` on `H⁰` and `a` on `H⁻¹`, then `a[2]` and `c` commute with the
connecting morphisms of `X` and `Y`. -/
theorem twoStepConnectingHom_naturality [X.IsLE 0] [X.IsGE (-1)] [Y.IsLE 0] [Y.IsGE (-1)]
    (hm₀ : (homologyFunctor C 0).map m ≫ k₀.hom = h₀.hom ≫ c)
    (hm₁ : (homologyFunctor C (-1)).map m ≫ k₁.hom = h₁.hom ≫ a) :
    twoStepConnectingHom X h₀ h₁ ≫ ((singleFunctor C 0).map a)⟦(2 : ℤ)⟧' =
      (singleFunctor C 0).map c ≫ twoStepConnectingHom Y k₀ k₁ := by
  have e₀ := truncGE_map_comp_truncGEZeroIso_hom m h₀ k₀ c hm₀
  have e₁ := truncLE_map_comp_truncLENegOneIso_hom m h₁ k₁ a hm₁
  have e₀' : (truncGEZeroIso X h₀).inv ≫ (t.truncGE 0).map m =
      (singleFunctor C 0).map c ≫ (truncGEZeroIso Y k₀).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% e₀, Iso.hom_inv_id, comp_id]
  have e₁' : (truncLENegOneIso X h₁).hom⟦(1 : ℤ)⟧' ≫
      ((singleFunctor C 0).map a)⟦(1 : ℤ)⟧'⟦(1 : ℤ)⟧' =
      ((t.truncLE (-1)).map m)⟦(1 : ℤ)⟧' ≫ (truncLENegOneIso Y k₁).hom⟦(1 : ℤ)⟧' := by
    rw [← Functor.map_comp, ← Functor.map_comp, e₁]
  have nat := (shiftFunctorAdd' (DerivedCategory C) (1 : ℤ) 1 2 (by lia)).inv.naturality
    ((singleFunctor C 0).map a)
  have hδ := (t.truncGEδLE (-1) 0 (by lia)).naturality m
  exact twoStepConnectingHom_naturality_diagram _ _ _ _ _ _ _ _ _ _ _ _ _ nat.symm e₁' hδ.symm e₀'

end Naturality

end DerivedCategory
