/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Affine.ScalarMultiplication
public import FourierMukai.BaseChange.Cube
public import FourierMukai.DirectImageLocalization.Koszul.Defs
public import FourierMukai.Mates.BraidedPull
public import FourierMukai.Perfectness.AffineModules
public import StacksFrontier.Homology.Tor.CanonicalTensorDerivedBifunctor

/-!
# Multiplication by a function of the base on a complex

Let `R` be the ring of global functions of an affine scheme and let `f : Y ⟶ Spec R` be a morphism
of algebraic spaces.  An element `r ∈ R` acts on every `C ∈ D(Y)`, naturally in `C`: by the morphism
that multiplication by `r` on `R` induces on `Lf^*R ⊗^L C ≅ C`.  This action is multiplicative in
`r`, compatible with pullback, and on the complex of an affine scheme given by a complex of modules
it is multiplication by the image of `r`.

## Main definitions

* `FourierMukai.DirectImageLocalization.mulNatTrans`: multiplication by `r` on `D(Y)`.

## Main results

* `FourierMukai.DirectImageLocalization.mulNatTrans_pow`: the powers of `r`.
* `FourierMukai.DirectImageLocalization.tensor_map_pullAffine_smul_id_eq_zero_and_isIso`: if
  multiplication by `r` is zero, or an isomorphism, on `C`, then so is the morphism it induces on
  `Lf^*A ⊗^L C`.
* `FourierMukai.DirectImageLocalization.mulNatTrans_app_derivedAssociated`: the case of an affine
  scheme.
* `FourierMukai.DirectImageLocalization.pull_map_mulNatTrans_app_eq_zero_iff`: the compatibility
  with pullback.

## References

* [Lan26m] P. Lank, §2.5 and Lemma 2.16.

## Tags

algebraic space, scalar multiplication, derived tensor product
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory DerivedCategory.DerivedTensor
open FourierMukai.AlgebraicSpace FourierMukai.IntegralTransform FourierMukai.BaseChange

namespace FourierMukai.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ Affine.space U)

section Algebra

attribute [local instance] CochainComplex.Koszul.koszulSymmetric

/-- `R ⊗^L A ≅ A` for the canonical derived tensor product. -/
private theorem nonempty_canonicalTensor_unit_iso {R : Type u} [CommRing R]
    (A : DerivedCategory (ModuleCat.{u} R)) :
    Nonempty (((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct R).tensor.obj
      (𝟙_ _)).obj A ≅ A) := by
  obtain ⟨e⟩ := CochainComplex.DerivedTensor.nonempty_canonicalTensorObj_iso_derivedBifunctorObj R
    (𝟙_ _) A
  exact ⟨e ≪≫ (((CochainComplex.KFlatMonoidal.derivedMonoidalTensorIso (ModuleCat.{u} R)
    (CochainComplex.DerivedTensor.OneSided.exists_kFlat_quasiIso R)).app _).app A).symm ≪≫ λ_ A⟩

/-- Tensor products with a morphism that `- ⊗ C` sends to zero. -/
private theorem whiskerRight_whiskerRight_eq_zero {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞]
    [MonoidalCategory 𝒞] [BraidedCategory 𝒞] [MonoidalPreadditive 𝒞] {A A' C : 𝒞} (a : A ⟶ A')
    (h : a ▷ C = 0) (X : 𝒞) : (a ▷ X) ▷ C = 0 := by
  have h₁ : a ▷ (C ⊗ X) = 0 := by
    rw [whiskerRight_tensor, h, MonoidalPreadditive.zero_whiskerRight, zero_comp, comp_zero]
  have h₂ : a ▷ (X ⊗ C) = 0 := by
    rw [← cancel_mono (A' ◁ (β_ X C).hom), ← whisker_exchange, h₁, comp_zero, zero_comp]
  rw [← cancel_mono (α_ A' X C).hom, associator_naturality_left, h₂, comp_zero, zero_comp]

/-- Tensor products with a morphism that `- ⊗ C` sends to an isomorphism. -/
private theorem isIso_whiskerRight_whiskerRight {𝒞 : Type*} [Category 𝒞] [MonoidalCategory 𝒞]
    [BraidedCategory 𝒞] {A A' C : 𝒞} (a : A ⟶ A') (h : IsIso (a ▷ C)) (X : 𝒞) :
    IsIso ((a ▷ X) ▷ C) := by
  have h₁ : IsIso (a ▷ (C ⊗ X)) := by
    rw [whiskerRight_tensor]
    infer_instance
  have h₂ : IsIso (a ▷ (X ⊗ C)) := by
    rw [← isIso_comp_right_iff _ (A' ◁ (β_ X C).hom), ← whisker_exchange]
    infer_instance
  rw [← isIso_comp_right_iff _ (α_ A' X C).hom, associator_naturality_left]
  infer_instance

/-- The composite of two commutative squares. -/
private theorem comp_square {𝒞 : Type*} [Category 𝒞] {X X' Y Y' Z Z' : 𝒞} {a : X ⟶ X'} {b : Y ⟶ Y'}
    {c : Z ⟶ Z'} {k : X ⟶ Y} {k' : X' ⟶ Y'} {l : Y ⟶ Z} {l' : Y' ⟶ Z'} (h₁ : a ≫ k' = k ≫ b)
    (h₂ : b ≫ l' = l ≫ c) : a ≫ k' ≫ l' = (k ≫ l) ≫ c := by
  rw [reassoc_of% h₁, h₂, Category.assoc]

/-- The image of a commutative square under a functor. -/
private theorem map_square {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] (F : 𝒞 ⥤ 𝒟) {X X' Y Y' : 𝒞}
    {a : X ⟶ X'} {b : Y ⟶ Y'} {k : X ⟶ Y} {k' : X' ⟶ Y'} (h : a ≫ k' = k ≫ b) :
    F.map a ≫ F.map k' = F.map k ≫ F.map b := by
  rw [← F.map_comp, h, F.map_comp]

/-- Naturality of a transformation of bifunctors in the first variable. -/
private theorem app_app_naturality {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    {F G : 𝒞 ⥤ 𝒟 ⥤ ℰ} (τ : F ⟶ G) {X X' : 𝒞} (a : X ⟶ X') (Y : 𝒟) :
    (F.map a).app Y ≫ (τ.app X').app Y = (τ.app X).app Y ≫ (G.map a).app Y := by
  rw [← NatTrans.comp_app, τ.naturality, NatTrans.comp_app]

/-- Multiplication by a scalar commutes with an isomorphism. -/
private theorem smul_id_comp_hom {R 𝒞 : Type*} [Semiring R] [Category 𝒞] [Preadditive 𝒞]
    [Linear R 𝒞] {X Y : 𝒞} (e : X ≅ Y) (r : R) : (r • 𝟙 X) ≫ e.hom = e.hom ≫ (r • 𝟙 Y) := by
  rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Category.comp_id]

/-- Let `Φ` be a functor which commutes with tensor products.  If `I ⊗ A ≅ A` compatibly with
endomorphisms `a r` of `I` and `b r` of `A`, then the same holds for the images under `Φ`. -/
private theorem exists_iso_map_square {R 𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {Φ : 𝒞 ⥤ 𝒟}
    {t : 𝒞 ⥤ 𝒞 ⥤ 𝒞} {t' : 𝒟 ⥤ 𝒟 ⥤ 𝒟}
    (T : t ⋙ (Functor.whiskeringRight 𝒞 𝒞 𝒟).obj Φ ≅
      Φ ⋙ t' ⋙ (Functor.whiskeringLeft 𝒞 𝒟 𝒟).obj Φ) {I A : 𝒞} {a : R → (I ⟶ I)}
    {b : R → (A ⟶ A)}
    (h : ∃ j : (t.obj I).obj A ≅ A, ∀ r, (t.map (a r)).app A ≫ j.hom = j.hom ≫ b r) :
    ∃ j : (t'.obj (Φ.obj I)).obj (Φ.obj A) ≅ Φ.obj A,
      ∀ r, (t'.map (Φ.map (a r))).app (Φ.obj A) ≫ j.hom = j.hom ≫ Φ.map (b r) := by
  obtain ⟨j, hj⟩ := h
  exact ⟨((T.app I).app A).symm ≪≫ Φ.mapIso j, fun r ↦
    comp_square (app_app_naturality T.inv (a r) A) (map_square Φ (hj r))⟩

/-- A natural transformation conjugate to `τ` vanishes where `τ` does. -/
private theorem conj_app_eq_zero_iff {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] [Preadditive 𝒟]
    {F G : 𝒞 ⥤ 𝒟} (α : F ≅ G) (τ : F ⟶ F) (C : 𝒞) :
    (α.inv ≫ τ ≫ α.hom).app C = 0 ↔ τ.app C = 0 := by
  rw [NatTrans.comp_app, NatTrans.comp_app]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_comp, comp_zero]⟩
  rwa [← cancel_mono (α.hom.app C), ← cancel_epi (α.inv.app C), zero_comp, comp_zero]

/-- A natural transformation conjugate to `τ` is invertible where `τ` is. -/
private theorem isIso_conj_app_iff {𝒞 𝒟 : Type*} [Category 𝒞] [Category 𝒟] {F G : 𝒞 ⥤ 𝒟}
    (α : F ≅ G) (τ : F ⟶ F) (C : 𝒞) : IsIso ((α.inv ≫ τ ≫ α.hom).app C) ↔ IsIso (τ.app C) := by
  rw [NatTrans.comp_app, NatTrans.comp_app, isIso_comp_left_iff, isIso_comp_right_iff]

/-- The images under a functor of natural transformations conjugate to each other. -/
private theorem map_conj_app {𝒞 𝒟 ℰ : Type*} [Category 𝒞] [Category 𝒟] [Category ℰ]
    [Preadditive ℰ] {F G : 𝒞 ⥤ 𝒟} (H : 𝒟 ⥤ ℰ) (α : F ≅ G) (τ : F ⟶ F) (C : 𝒞) :
    (H.map ((α.inv ≫ τ ≫ α.hom).app C) = 0 ↔ H.map (τ.app C) = 0) ∧
      (IsIso (H.map ((α.inv ≫ τ ≫ α.hom).app C)) ↔ IsIso (H.map (τ.app C))) := by
  rw [NatTrans.comp_app, NatTrans.comp_app, H.map_comp, H.map_comp, isIso_comp_left_iff,
    isIso_comp_right_iff]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_comp, comp_zero]⟩, Iff.rfl⟩
  rwa [← cancel_mono (H.map (α.hom.app C)), ← cancel_epi (H.map (α.inv.app C)), zero_comp,
    comp_zero]

/-- Of two conjugate morphisms, one is zero or invertible if and only if the other is. -/
private theorem square_iff {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {X X' Y Y' : 𝒞} {a : X ⟶ X'}
    {b : Y ⟶ Y'} (k : X ≅ Y) (k' : X' ≅ Y') (h : a ≫ k'.hom = k.hom ≫ b) :
    (a = 0 ↔ b = 0) ∧ (IsIso a ↔ IsIso b) := by
  obtain rfl : a = k.hom ≫ b ≫ k'.inv := by rw [← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
  refine ⟨⟨fun h ↦ ?_, fun h ↦ by rw [h, zero_comp, comp_zero]⟩, ?_⟩
  · rwa [← cancel_mono k'.inv, ← cancel_epi k.hom, zero_comp, comp_zero]
  · rw [isIso_comp_left_iff, isIso_comp_right_iff]

/-- Multiplication by a unit is an isomorphism. -/
private theorem isIso_smul_id {R 𝒞 : Type*} [Semiring R] [Category 𝒞] [Preadditive 𝒞] [Linear R 𝒞]
    (X : 𝒞) {r : R} (hr : IsUnit r) : IsIso (r • 𝟙 X) := by
  obtain ⟨v, rfl⟩ := hr
  refine ⟨(↑v⁻¹ : R) • 𝟙 X, ?_, ?_⟩ <;>
    simp [Linear.comp_smul, smul_smul]

end Algebra

/-- Under `Lf^*R ⊗^L Lf^*A ≅ Lf^*A`, multiplication by `r` on the first factor is multiplication by
`r` on `A`. -/
theorem exists_iso_tensor_map_pullAffine_smul_id
    (A : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) :
    ∃ k : ((tensor Y).obj ((pullAffine f).obj (𝟙_ _))).obj ((pullAffine f).obj A) ≅
        (pullAffine f).obj A, ∀ r : Γ((toScheme B S hS).obj U, ⊤),
      ((tensor Y).map ((pullAffine f).map (r • 𝟙 (𝟙_ _)))).app ((pullAffine f).obj A) ≫ k.hom =
        k.hom ≫ (pullAffine f).map (r • 𝟙 A) := by
  obtain ⟨T⟩ := Affine.nonempty_tensor_comp_derivedAssociated_iso U
  obtain ⟨j⟩ := nonempty_canonicalTensor_unit_iso A
  refine exists_iso_map_square (pullTensor f) (exists_iso_map_square T ⟨j, fun r ↦ ?_⟩)
  exact (congrArg (· ≫ j.hom) (Stacks.DerivedTensor.map_smul_id_left _ (𝟙_ _) A r)).trans
    (smul_id_comp_hom j r)

/-- If multiplication by `r` vanishes, or is invertible, on `Lf^*R ⊗^L C`, then the same holds on
`Lf^*A ⊗^L C`. -/
theorem tensor_map_pullAffine_smul_id_eq_zero_and_isIso (C : D B S hS Y)
    (r : Γ((toScheme B S hS).obj U, ⊤))
    (A : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) :
    (((tensor Y).map ((pullAffine f).map (r • 𝟙 (𝟙_ (DerivedCategory
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))))))).app C = 0 →
      ((tensor Y).map ((pullAffine f).map (r • 𝟙 A))).app C = 0) ∧
    (IsIso (((tensor Y).map ((pullAffine f).map (r • 𝟙 (𝟙_ (DerivedCategory
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))))))).app C) →
      IsIso (((tensor Y).map ((pullAffine f).map (r • 𝟙 A))).app C)) := by
  obtain ⟨k, hk⟩ := exists_iso_tensor_map_pullAffine_smul_id f A
  let := Mates.monoidalD Y
  let := Mates.symmetricD Y
  have := Perfectness.monoidalPreadditive_monoidalD Y
  have h₁ : (pullAffine f).map (r • 𝟙 A) ≫ k.inv = k.inv ≫
      ((tensor Y).map ((pullAffine f).map (r • 𝟙 (𝟙_ _)))).app ((pullAffine f).obj A) := by
    rw [Iso.comp_inv_eq, Category.assoc, hk, Iso.inv_hom_id_assoc]
  have h₂ := congrArg (fun m ↦ NatTrans.app m C) (map_square (tensor Y) h₁)
  have h₃ := square_iff (((tensor Y).mapIso k.symm).app C) (((tensor Y).mapIso k.symm).app C) h₂
  exact ⟨fun h ↦ h₃.1.2
      (whiskerRight_whiskerRight_eq_zero ((pullAffine f).map (r • 𝟙 (𝟙_ _))) h _),
    fun h ↦ h₃.2.2 (isIso_whiskerRight_whiskerRight ((pullAffine f).map (r • 𝟙 (𝟙_ _))) h _)⟩

/-- For a morphism `φ : V ⟶ Y`, the pullback of `Lf^*A ⊗^L C` is `L(f ∘ φ)^*A ⊗^L Lφ^*C`,
naturally in `A`. -/
theorem exists_iso_pull_tensor_pullAffine {V : AlgebraicSpaces B S hS} (φ : V ⟶ Y)
    (C : D B S hS Y) :
    ∃ e : ∀ A, (pull φ).obj (((tensor Y).obj ((pullAffine f).obj A)).obj C) ≅
        ((tensor V).obj ((pullAffine (φ ≫ f)).obj A)).obj ((pull φ).obj C),
      ∀ {A A' : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} (a : A ⟶ A'),
        (pull φ).map (((tensor Y).map ((pullAffine f).map a)).app C) ≫ (e A').hom =
          (e A).hom ≫ ((tensor V).map ((pullAffine (φ ≫ f)).map a)).app ((pull φ).obj C) := by
  let c (A) := ((pullComp B S hS φ f).app ((Affine.derivedAssociated U).obj A)).symm
  let k (A) := ((pullTensor φ).app ((pullAffine f).obj A)).app C
  refine ⟨fun A ↦ k A ≪≫ ((tensor V).mapIso (c A)).app _, fun {A A'} a ↦ ?_⟩
  exact comp_square (congrArg (fun τ ↦ NatTrans.app τ C)
    ((pullTensor φ).hom.naturality ((pullAffine f).map a)))
    (congrArg (fun τ ↦ NatTrans.app τ ((pull φ).obj C)) (map_square (tensor V)
      ((pullComp B S hS φ f).inv.naturality ((Affine.derivedAssociated U).map a))))

/-! ### Multiplication by `r` as an endomorphism of the identity functor -/

/-- Multiplication by `r ∈ R` on the objects `C ∈ D(Y)`: the endomorphism of
`Lf^*R ⊗^L C ≅ C` induced by `r • 𝟙 R`. -/
def mulNatTrans (r : Γ((toScheme B S hS).obj U, ⊤)) : 𝟭 (D B S hS Y) ⟶ 𝟭 (D B S hS Y) :=
  (tensorPullAffineUnitIso f).inv ≫ (tensor Y).map ((pullAffine f).map (r • 𝟙 (𝟙_ _))) ≫
    (tensorPullAffineUnitIso f).hom

/-- Multiplication by a product is the composite. -/
theorem mulNatTrans_mul (r s : Γ((toScheme B S hS).obj U, ⊤)) :
    mulNatTrans f (r * s) = mulNatTrans f r ≫ mulNatTrans f s := by
  have h : (r * s) • 𝟙 (𝟙_ (DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)))) =
      (r • 𝟙 _) ≫ (s • 𝟙 _) := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul]
  simp only [mulNatTrans, h, Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

private theorem conj_add_eq {𝒞 : Type*} [Category 𝒞] [Preadditive 𝒞] {X Z : 𝒞} (e : X ≅ Z)
    {a b c : X ⟶ X} (h : a = b + c) :
    e.inv ≫ a ≫ e.hom = e.inv ≫ b ≫ e.hom + e.inv ≫ c ≫ e.hom := by
  rw [h, Preadditive.add_comp, Preadditive.comp_add]

/-- Multiplication by a sum is the sum. -/
theorem mulNatTrans_add (r s : Γ((toScheme B S hS).obj U, ⊤)) :
    mulNatTrans f (r + s) = mulNatTrans f r + mulNatTrans f s := by
  let := Mates.monoidalD Y
  have := Perfectness.monoidalPreadditive_monoidalD Y
  have := additive_smallEtaleDerivedModulePullback B S hS f
  let a (t : Γ((toScheme B S hS).obj U, ⊤)) :
    𝟙_ (DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) ⟶ 𝟙_ _ := t • 𝟙 _
  have h : (pullAffine f).map (a (r + s)) = (pullAffine f).map (a r) + (pullAffine f).map (a s) :=
    (congrArg (pullAffine f).map (add_smul r s _)).trans
      ((congrArg (pull f).map (Affine.derivedAssociated U).map_add).trans (pull f).map_add)
  ext C
  exact conj_add_eq ((tensorPullAffineUnitIso f).app C) ((congrArg (· ▷ C) h).trans
    (MonoidalPreadditive.add_whiskerRight _ _))

/-- Multiplication by `1` is the identity. -/
theorem mulNatTrans_one : mulNatTrans f 1 = 𝟙 _ := by
  simp only [mulNatTrans, one_smul, CategoryTheory.Functor.map_id, Category.id_comp,
    Iso.inv_hom_id]

/-- Multiplication by `r ^ n` is the `n`-th power of multiplication by `r`. -/
theorem mulNatTrans_pow (r : Γ((toScheme B S hS).obj U, ⊤)) (n : ℕ) :
    mulNatTrans f (r ^ n) = End.asHom (End.of (mulNatTrans f r) ^ n) := by
  induction n with
  | zero => rw [pow_zero, mulNatTrans_one]; rfl
  | succ n ih => rw [pow_succ', mulNatTrans_mul, ih, pow_succ]; rfl

/-- Multiplication by `r` vanishes on `C` if and only if it vanishes on `Lf^*R ⊗^L C`. -/
theorem mulNatTrans_app_eq_zero_iff (r : Γ((toScheme B S hS).obj U, ⊤)) (C : D B S hS Y) :
    (mulNatTrans f r).app C = 0 ↔ ((tensor Y).map ((pullAffine f).map (r • 𝟙 (𝟙_
      (DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))))))).app C = 0 :=
  conj_app_eq_zero_iff (tensorPullAffineUnitIso f) _ C

/-- Multiplication by `r` is invertible on `C` if and only if it is on `Lf^*R ⊗^L C`. -/
theorem isIso_mulNatTrans_app_iff (r : Γ((toScheme B S hS).obj U, ⊤)) (C : D B S hS Y) :
    IsIso ((mulNatTrans f r).app C) ↔ IsIso (((tensor Y).map ((pullAffine f).map (r • 𝟙 (𝟙_
      (DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))))))).app C) :=
  isIso_conj_app_iff (tensorPullAffineUnitIso f) _ C

/-- Let `C` be the object of `D(Spec(A'))` that corresponds to `N ∈ D(A')`, and let `r'` be the
image of `r` in `A'`.  Then multiplication by `r` on `Lf^*R ⊗^L C` corresponds to multiplication by
`r'` on an object `P`, and `r'` annihilates `P` if it annihilates `N`. -/
private theorem exists_iso_tensor_derivedAssociated {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)
    (N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤))) :
    ∃ (P : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤)))
      (e : ((tensor _).obj ((pullAffine (schemeSpaceMap g)).obj (𝟙_ _))).obj
        ((Affine.derivedAssociated U').obj N) ≅ (Affine.derivedAssociated U').obj P),
      ∀ r : Γ((toScheme B S hS).obj U, ⊤),
        ((tensor _).map ((pullAffine (schemeSpaceMap g)).map (r • 𝟙 (𝟙_ _)))).app
          ((Affine.derivedAssociated U').obj N) ≫ e.hom = e.hom ≫ (Affine.derivedAssociated U').map
            ((representedAffineCommRingCatHom B S hS g).hom r • 𝟙 P) ∧
        ((representedAffineCommRingCatHom B S hS g).hom r • 𝟙 N = 0 →
          (representedAffineCommRingCatHom B S hS g).hom r • 𝟙 P = 0) := by
  obtain ⟨T⟩ := Affine.nonempty_tensor_comp_derivedAssociated_iso U'
  let c := Affine.derivedAssociatedPullIso g
  let t := (CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
    Γ((toScheme B S hS).obj U', ⊤)).tensor
  let M := (Affine.derivedExtendScalars g).obj (𝟙_ _)
  refine ⟨(t.obj M).obj N, ((AlgebraicSpace.tensor (Affine.space U')).mapIso (c.app _)).app _ ≪≫
    ((T.app M).app N).symm, fun r ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · let a : 𝟙_ (DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) ⟶ 𝟙_ _ :=
      r • 𝟙 _
    have h₁ := congrArg (fun τ ↦ NatTrans.app τ ((Affine.derivedAssociated U').obj N))
      (map_square (AlgebraicSpace.tensor (Affine.space U')) (c.hom.naturality a))
    have h₂ := app_app_naturality T.inv ((Affine.derivedExtendScalars g).map a) N
    have h₃ : (t.map ((Affine.derivedExtendScalars g).map a)).app N =
        (representedAffineCommRingCatHom B S hS g).hom r • 𝟙 _ := by
      rw [Affine.derivedExtendScalars_map_smul_id]
      exact Stacks.DerivedTensor.map_smul_id_left _ M N _
    exact (comp_square h₁ h₂).trans (congrArg (fun m ↦ _ ≫ (Affine.derivedAssociated U').map m) h₃)
  · exact (Stacks.DerivedTensor.map_smul_id_right _ M N _).symm.trans
      ((congrArg (t.obj M).map h).trans ((t.obj M).map_zero _ _))

/-- Let `C` be the object of `D(Spec(A'))` that corresponds to `N ∈ D(A')`, and let `r'` be the
image of `r` in `A'`.  If `r'` annihilates `N`, then multiplication by `r` vanishes on `C`; if `r'`
is a unit, then multiplication by `r` is invertible on `C`. -/
theorem mulNatTrans_app_derivedAssociated {U' : BigFppfOver B S hS}
    [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)
    (N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U', ⊤)))
    (r : Γ((toScheme B S hS).obj U, ⊤)) :
    ((representedAffineCommRingCatHom B S hS g).hom r • 𝟙 N = 0 →
      (mulNatTrans (schemeSpaceMap g) r).app ((Affine.derivedAssociated U').obj N) = 0) ∧
    (IsUnit ((representedAffineCommRingCatHom B S hS g).hom r) →
      IsIso ((mulNatTrans (schemeSpaceMap g) r).app ((Affine.derivedAssociated U').obj N))) := by
  obtain ⟨P, e, he⟩ := exists_iso_tensor_derivedAssociated g N
  refine ⟨fun h ↦ (mulNatTrans_app_eq_zero_iff _ _ _).2 ((square_iff e e (he r).1).1.2 ?_),
    fun h ↦ (isIso_mulNatTrans_app_iff _ _ _).2 ((square_iff e e (he r).1).2.2 ?_)⟩
  · exact (congrArg _ ((he r).2 h)).trans (Functor.map_zero _ _ _)
  · exact @Functor.map_isIso _ _ _ _ _ _ _ _ (isIso_smul_id P h)

/-- Multiplication by `r` on `C ∈ D(Y)` pulls back to multiplication by `r` on `Lφ^*C`: the one is
zero or invertible on `Lφ^*C` if and only if the pullback of the other is. -/
theorem pull_map_mulNatTrans_app_eq_zero_iff {V : AlgebraicSpaces B S hS} (φ : V ⟶ Y)
    (C : D B S hS Y) (r : Γ((toScheme B S hS).obj U, ⊤)) :
    ((pull φ).map ((mulNatTrans f r).app C) = 0 ↔
      (mulNatTrans (φ ≫ f) r).app ((pull φ).obj C) = 0) ∧
    (IsIso ((pull φ).map ((mulNatTrans f r).app C)) ↔
      IsIso ((mulNatTrans (φ ≫ f) r).app ((pull φ).obj C))) := by
  obtain ⟨e, he⟩ := exists_iso_pull_tensor_pullAffine f φ C
  let a : 𝟙_ (DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))) ⟶ 𝟙_ _ := r • 𝟙 _
  have h := square_iff (e _) (e _) (he a)
  have h₁ := map_conj_app (pull φ) (tensorPullAffineUnitIso f) ((tensor Y).map
    ((pullAffine f).map a)) C
  exact ⟨h₁.1.trans (h.1.trans (mulNatTrans_app_eq_zero_iff _ _ _).symm),
    h₁.2.trans (h.2.trans (isIso_mulNatTrans_app_iff _ _ _).symm)⟩

end FourierMukai.DirectImageLocalization
