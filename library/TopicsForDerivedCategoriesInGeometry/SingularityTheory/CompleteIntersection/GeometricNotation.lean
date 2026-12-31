/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedPullbackShift
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedTensorShift
public import Preliminaries.DerivedCategories.Shift.ShiftedHomMap
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalExtAction

/-!
# The tensor product over the right action as an integral transform

Let `k` be a commutative ring, `R` a commutative `k`-algebra and `X = Spec R`, with diagonal
$\Delta$ and projections $\pi_1, \pi_2$, where the product `X ×_k X` is `Spec (R ⊗[k] R)`.  For `P`
in `D(R ⊗[k] R)` and `M` in `D(R)` there is an isomorphism
$$\widetilde{P \otimes^{\mathbf L}_R M} \cong
  \mathbf R(\pi_1)_*(\widetilde P \otimes^{\mathbf L} \mathbf L(\pi_2)^* \widetilde M),$$
natural in `P` and `M` and compatible with the shifts of `P`.  Hence, for a class $\xi$ in
$\operatorname{Ext}^2_{R \otimes_k R}(R, R)$, the morphism $\xi \otimes^{\mathbf L}_R M$ is the one
that the integral transform of $\widetilde M$ induces from the morphism
$\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[2]$ corresponding to $\xi$
([Lan26l, Notation 4.1]).

## Main definitions

* `DCAG.CompleteIntersection.affineIntegralTransform`: the bifunctor
  $(N, K) \mapsto \mathbf R(\pi_1)_*(K \otimes^{\mathbf L} \mathbf L(\pi_2)^* N)$.
* `DCAG.CompleteIntersection.tildeBimoduleTensorIso`: the isomorphism above.
* `DCAG.CompleteIntersection.diagonalTildeIso`: the complex of sheaves of the diagonal
  bimodule is $\mathbf R\Delta_*\mathcal O_X$.
* `DCAG.CompleteIntersection.geometricDiagonalMorphism`: the morphism
  $\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[n]$ corresponding to a morphism
  `R ⟶ R⟦n⟧` in `D(R ⊗[k] R)`.

## Main results

* `DCAG.CompleteIntersection.tildeBimoduleTensorIso_naturality`: naturality in `M`.
* `DCAG.CompleteIntersection.affineIntegralTransform_map_diagonalExt`: the geometric
  description of $\xi \otimes^{\mathbf L}_R M$ ([Lan26l, Notation 4.1]).

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-! ### The associated complex of sheaves -/

/-- The functor $M \mapsto \widetilde M$ from `D(A)` to the derived category of modules on
`Spec A`. -/
def associatedSheaf (A : Type u) [CommRing A] :
    DerivedCategory (ModuleCat.{u} A) ⥤ DerivedCategory (SpecModules (CommRingCat.of A)) :=
  specDerivedTilde (CommRingCat.of A)

instance (A : Type u) [CommRing A] : (associatedSheaf A).CommShift ℤ :=
  instCommShiftSpecDerivedTilde (CommRingCat.of A)

/-- For a homomorphism `φ : A → B`, the direct image of $\widetilde N$ along `Spec φ` is the
associated complex of sheaves of the restriction of `N` along `φ`. -/
def associatedSheafPushforwardIso {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    (ModuleCat.restrictScalars φ).mapDerivedCategory ⋙ associatedSheaf A ≅
      associatedSheaf B ⋙ specDerivedPushforward (CommRingCat.ofHom φ) :=
  tildeDerivedPushforwardIso (CommRingCat.ofHom φ)

instance {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    NatTrans.CommShift (associatedSheafPushforwardIso φ).hom ℤ :=
  instCommShiftTildeDerivedPushforwardIsoHom (CommRingCat.ofHom φ)

/-- The isomorphism $\widetilde{X \otimes^{\mathbf L}_A Y} \cong
\widetilde X \otimes^{\mathbf L} \widetilde Y$ on `Spec A`, natural in `X`. -/
def associatedSheafTensorIso (A : Type u) [CommRing A] (Y : DerivedCategory (ModuleCat.{u} A)) :
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor A).flip.obj Y ⋙
        associatedSheaf A ≅
      associatedSheaf A ⋙
        (specDerivedTensor (CommRingCat.of A)).flip.obj ((associatedSheaf A).obj Y) :=
  tildeDerivedTensorIso (CommRingCat.of A) Y

instance (A : Type u) [CommRing A] (Y : DerivedCategory (ModuleCat.{u} A)) :
    NatTrans.CommShift (associatedSheafTensorIso A Y).hom ℤ :=
  instCommShiftTildeDerivedTensorIsoHom (CommRingCat.of A) Y

/-- For a homomorphism `φ : A → B`, the derived pullback of $\widetilde M$ along `Spec φ` is the
associated complex of sheaves of $B \otimes^{\mathbf L}_A M$. -/
def associatedSheafPullbackIso {A B : Type u} [CommRing A] [CommRing B] (φ : A →+* B) :
    associatedSheaf A ⋙ SpecModules.derivedPullback (CommRingCat.ofHom φ) ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} φ).functor ⋙
        associatedSheaf B :=
  tildeDerivedPullbackIso (CommRingCat.ofHom φ)

/-- For a homomorphism `φ : A → B`, the isomorphism `associatedSheafPullbackIso φ` commutes with the
shifts. -/
instance instCommShiftAssociatedSheafPullbackIsoHom {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) : NatTrans.CommShift (associatedSheafPullbackIso φ).hom ℤ :=
  instCommShiftTildeDerivedPullbackIsoHom (CommRingCat.ofHom φ)

/-- The isomorphism $\widetilde{X \otimes^{\mathbf L}_A Y} \cong
\widetilde X \otimes^{\mathbf L} \widetilde Y$ on `Spec A`, as a morphism of functors of `Y`. -/
def associatedSheafTensorRightHom (A : Type u) [CommRing A]
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor A).obj X ⋙
        associatedSheaf A ⟶
      associatedSheaf A ⋙ (specDerivedTensor (CommRingCat.of A)).obj ((associatedSheaf A).obj X) :=
  tildeDerivedTensorRightHom (CommRingCat.of A) X

/-- The morphism `associatedSheafTensorRightHom` commutes with the shifts. -/
instance instCommShiftAssociatedSheafTensorRightHom (A : Type u) [CommRing A]
    (X : DerivedCategory (ModuleCat.{u} A)) :
    NatTrans.CommShift (associatedSheafTensorRightHom A X) ℤ :=
  instCommShiftTildeDerivedTensorRightHom (CommRingCat.of A) X

/-- The isomorphism between the complex of sheaves on `Spec A` associated with a derived tensor
product `X ⊗ᴸ_A Y` and the derived tensor product of the associated complexes of sheaves is natural
in `Y`. -/
lemma associatedSheafTensorIso_naturality (A : Type u) [CommRing A]
    {Y Y' : DerivedCategory (ModuleCat.{u} A)} (f : Y ⟶ Y')
    (X : DerivedCategory (ModuleCat.{u} A)) :
    (associatedSheaf A).map (((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor
        A).obj X).map f) ≫ (associatedSheafTensorIso A Y').hom.app X =
      (associatedSheafTensorIso A Y).hom.app X ≫
        ((specDerivedTensor (CommRingCat.of A)).obj ((associatedSheaf A).obj X)).map
          ((associatedSheaf A).map f) :=
  NatTrans.congr_app (tildeDerivedTensorIso_naturality (CommRingCat.of A) f) X

/-! ### The integral transform -/

-- the first inclusion `R → R ⊗[k] R`, whose spectrum is the first projection
set_option quotPrecheck false in
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

-- the second inclusion `R → R ⊗[k] R`, whose spectrum is the second projection
set_option quotPrecheck false in
local notation "ι₂" => (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

-- the multiplication `R ⊗[k] R → R`, whose spectrum is the diagonal
set_option quotPrecheck false in
local notation "μ" => (Algebra.TensorProduct.lmul' k (S := R)).toRingHom

/-- The functor $P \mapsto \widetilde P$ from complexes of `R`-bimodules to the derived category of
modules on `Spec (R ⊗[k] R)`. -/
def bimoduleSheaf : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) ⥤
    DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R))) :=
  associatedSheaf (R ⊗[k] R)

instance : (bimoduleSheaf k R).CommShift ℤ :=
  inferInstanceAs ((associatedSheaf (R ⊗[k] R)).CommShift ℤ)

/-- The complex of sheaves on `Spec R` of a complex of bimodules with the left action is the direct
image along the first projection. -/
def bimoduleSheafPushforwardIso :
    (ModuleCat.restrictScalars ι₁).mapDerivedCategory ⋙ associatedSheaf R ≅
      bimoduleSheaf k R ⋙ specDerivedPushforward (CommRingCat.ofHom ι₁) :=
  associatedSheafPushforwardIso ι₁

instance : NatTrans.CommShift (bimoduleSheafPushforwardIso k R).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (associatedSheafPushforwardIso ι₁).hom ℤ)

/-- The isomorphism $\widetilde{X \otimes^{\mathbf L} Y} \cong \widetilde X \otimes^{\mathbf L}
\widetilde Y$ on `Spec (R ⊗[k] R)`, natural in `X`. -/
def bimoduleSheafTensorIso (Y : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).flip.obj Y ⋙
        bimoduleSheaf k R ≅
      bimoduleSheaf k R ⋙ (specDerivedTensor (CommRingCat.of (R ⊗[k] R))).flip.obj
        ((bimoduleSheaf k R).obj Y) :=
  associatedSheafTensorIso (R ⊗[k] R) Y

instance (Y : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    NatTrans.CommShift (bimoduleSheafTensorIso k R Y).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (associatedSheafTensorIso (R ⊗[k] R) Y).hom ℤ)

/-- The isomorphism $\widetilde{X \otimes^{\mathbf L} Y} \cong \widetilde X \otimes^{\mathbf L}
\widetilde Y$ on `Spec (R ⊗[k] R)`, as a morphism of functors of `Y`. -/
def bimoduleSheafTensorRightHom (X : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj X ⋙
        bimoduleSheaf k R ⟶
      bimoduleSheaf k R ⋙ (specDerivedTensor (CommRingCat.of (R ⊗[k] R))).obj
        ((bimoduleSheaf k R).obj X) :=
  associatedSheafTensorRightHom (R ⊗[k] R) X

/-- The morphism `bimoduleSheafTensorRightHom` commutes with the shifts. -/
instance instCommShiftBimoduleSheafTensorRightHom
    (X : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    NatTrans.CommShift (bimoduleSheafTensorRightHom k R X) ℤ :=
  instCommShiftAssociatedSheafTensorRightHom (R ⊗[k] R) X

/-- The derived pullback of $\widetilde M$ along the second projection is the complex of sheaves of
the extension of scalars of `M` along the second inclusion. -/
def bimoduleSheafPullbackIso :
    associatedSheaf R ⋙ SpecModules.derivedPullback (CommRingCat.ofHom ι₂) ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u} ι₂).functor ⋙
        bimoduleSheaf k R :=
  associatedSheafPullbackIso ι₂

/-- The functor $E \mapsto (K \mapsto \mathbf R(\pi_1)_*(K \otimes^{\mathbf L} E))$ on complexes of
sheaves on `Spec (R ⊗[k] R)`. -/
def tensorPushforward :
    DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R))) ⥤
      DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R))) ⥤
        DerivedCategory (SpecModules (CommRingCat.of R)) :=
  (specDerivedTensor (CommRingCat.of (R ⊗[k] R))).flip ⋙
    (Functor.whiskeringRight _ _ _).obj (specDerivedPushforward (CommRingCat.ofHom ι₁))

instance (E : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))) :
    ((tensorPushforward k R).obj E).CommShift ℤ :=
  inferInstanceAs (((specDerivedTensor (CommRingCat.of (R ⊗[k] R))).flip.obj E ⋙
      specDerivedPushforward (CommRingCat.ofHom ι₁)).CommShift ℤ)

instance {E E' : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))} (g : E ⟶ E') :
    NatTrans.CommShift ((tensorPushforward k R).map g) ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerRight
    ((specDerivedTensor (CommRingCat.of (R ⊗[k] R))).flip.map g)
      (specDerivedPushforward (CommRingCat.ofHom ι₁))) ℤ)

/-- At an object `E`, the functor `tensorPushforward` is the tensor product with `E` followed by
the derived direct image along the first projection. -/
def tensorPushforwardObjIso (E : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))) :
    (specDerivedTensor (CommRingCat.of (R ⊗[k] R))).flip.obj E ⋙
        specDerivedPushforward (CommRingCat.ofHom ι₁) ≅ (tensorPushforward k R).obj E :=
  Iso.refl _

instance (E : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))) :
    NatTrans.CommShift (tensorPushforwardObjIso k R E).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (𝟙 ((tensorPushforward k R).obj E)) ℤ)

/-- The integral transform $(N, K) \mapsto \mathbf R(\pi_1)_*(K \otimes^{\mathbf L}
\mathbf L(\pi_2)^* N)$, for `N` a complex of sheaves on `Spec R` and `K` one on
`Spec (R ⊗[k] R)`. -/
def affineIntegralTransform :
    DerivedCategory (SpecModules (CommRingCat.of R)) ⥤
      DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R))) ⥤
        DerivedCategory (SpecModules (CommRingCat.of R)) :=
  SpecModules.derivedPullback (CommRingCat.ofHom ι₂) ⋙ tensorPushforward k R

instance (N : DerivedCategory (SpecModules (CommRingCat.of R))) :
    ((affineIntegralTransform k R).obj N).CommShift ℤ :=
  inferInstanceAs (((tensorPushforward k R).obj
    ((SpecModules.derivedPullback (CommRingCat.ofHom ι₂)).obj N)).CommShift ℤ)

/-- The derived extension of scalars of `M` along the second inclusion.  An abbreviation, since it
only shortens the statements below. -/
abbrev derivedExtendRight (M : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
    ι₂).functor.obj M

/-- The functor $P \mapsto P \otimes^{\mathbf L}_R M$ is restriction along the first inclusion of
the derived tensor product with the extension of scalars of `M` along the second. -/
def bimoduleTensorFlipIso (M : DerivedCategory (ModuleCat.{u} R)) :
    (bimoduleTensor k R).flip.obj M ≅
      (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).flip.obj
          (derivedExtendRight k R M) ⋙
        (ModuleCat.restrictScalars ι₁).mapDerivedCategory :=
  Iso.refl _

instance (M : DerivedCategory (ModuleCat.{u} R)) :
    NatTrans.CommShift (bimoduleTensorFlipIso k R M).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (𝟙 ((bimoduleTensor k R).flip.obj M)) ℤ)

/-- For `P` in `D(R ⊗[k] R)` and `M` in `D(R)`, the isomorphism from
$\widetilde{P \otimes^{\mathbf L}_R M}$ to the direct image along the first projection of the
tensor product of $\widetilde P$ with the complex of sheaves of the extension of scalars of `M`. -/
def tildeBimoduleTensorExtendIso (M : DerivedCategory (ModuleCat.{u} R)) :
    (bimoduleTensor k R).flip.obj M ⋙ associatedSheaf R ≅
      bimoduleSheaf k R ⋙ (tensorPushforward k R).obj
        ((bimoduleSheaf k R).obj (derivedExtendRight k R M)) :=
  Functor.isoWhiskerRight (bimoduleTensorFlipIso k R M) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (bimoduleSheafPushforwardIso k R) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (bimoduleSheafTensorIso k R (derivedExtendRight k R M))
      (specDerivedPushforward (CommRingCat.ofHom ι₁)) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (tensorPushforwardObjIso k R _)

instance (M : DerivedCategory (ModuleCat.{u} R)) :
    NatTrans.CommShift (tildeBimoduleTensorExtendIso k R M).hom ℤ := by
  dsimp only [tildeBimoduleTensorExtendIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom]
  infer_instance

/-- For `P` in `D(R ⊗[k] R)` and `M` in `D(R)`, the isomorphism
$$\widetilde{P \otimes^{\mathbf L}_R M} \cong
  \mathbf R(\pi_1)_*(\widetilde P \otimes^{\mathbf L} \mathbf L(\pi_2)^* \widetilde M),$$
natural in `P`. -/
def tildeBimoduleTensorIso (M : DerivedCategory (ModuleCat.{u} R)) :
    (bimoduleTensor k R).flip.obj M ⋙ associatedSheaf R ≅
      bimoduleSheaf k R ⋙
        (affineIntegralTransform k R).obj ((associatedSheaf R).obj M) :=
  tildeBimoduleTensorExtendIso k R M ≪≫ Functor.isoWhiskerLeft _
    ((tensorPushforward k R).mapIso ((bimoduleSheafPullbackIso k R).symm.app M))

/-- The isomorphism `tildeBimoduleTensorIso` commutes with the shifts of `P`. -/
instance instCommShiftTildeBimoduleTensorIsoHom (M : DerivedCategory (ModuleCat.{u} R)) :
    NatTrans.CommShift (tildeBimoduleTensorIso k R M).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift ((tildeBimoduleTensorExtendIso k R M).hom ≫
    Functor.whiskerLeft (bimoduleSheaf k R) ((tensorPushforward k R).map
      ((bimoduleSheafPullbackIso k R).inv.app M))) ℤ)

/-- Identities in a composition can be dropped. -/
private lemma comp_id_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z : 𝒟} {i : X ⟶ X} {a : X ⟶ Y}
    {b : Y ⟶ Z} {j j' : Z ⟶ Z} (hi : i = 𝟙 X) (hj : j = 𝟙 Z) (hj' : j' = 𝟙 Z) :
    i ≫ a ≫ b ≫ j ≫ j' = a ≫ b := by
  subst hi hj hj'
  simp

variable {k R} in
/-- For `P` in `D(R ⊗[k] R)`, the isomorphism `tildeBimoduleTensorExtendIso k R M` at `P` is the
comparison of the restriction of scalars along the first inclusion with the derived pushforward
along `Spec (R ⊗[k] R) ⟶ Spec R`, followed by the pushforward of the comparison of the two derived
tensor products. -/
lemma tildeBimoduleTensorExtendIso_hom_app (M : DerivedCategory (ModuleCat.{u} R))
    (P : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    (tildeBimoduleTensorExtendIso k R M).hom.app P =
      (bimoduleSheafPushforwardIso k R).hom.app
          (((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor
            (R ⊗[k] R)).obj P).obj (derivedExtendRight k R M)) ≫
        (specDerivedPushforward (CommRingCat.ofHom ι₁)).map
          ((bimoduleSheafTensorIso k R (derivedExtendRight k R M)).hom.app P) := by
  have h₁ : (bimoduleTensorFlipIso k R M).hom.app P = 𝟙 _ := rfl
  have h₂ : (tensorPushforwardObjIso k R ((bimoduleSheaf k R).obj
      (derivedExtendRight k R M))).hom.app ((bimoduleSheaf k R).obj P) = 𝟙 _ := rfl
  simp only [tildeBimoduleTensorExtendIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Iso.symm_hom, Functor.associator_hom_app,
    Functor.associator_inv_app, h₁, h₂, Category.id_comp]
  exact comp_id_diagram (CategoryTheory.Functor.map_id _ _) rfl rfl

/-- The diagram chase in the proof of `tildeBimoduleTensorIso_naturality`. -/
private lemma tildeBimoduleTensorIso_naturality_diagram {C₁ C₂ C₃ : Type*} [Category* C₁]
    [Category* C₂] [Category* C₃] (F : C₂ ⥤ C₃) (G : C₁ ⥤ C₂) {X X' : C₃} {Y Y' : C₂}
    {Z Z' W W' : C₁} {t : X ⟶ X'} {p : X ⟶ F.obj Y} {p' : X' ⟶ F.obj Y'} {y : Y ⟶ Y'}
    {a : Y ⟶ G.obj Z} {a' : Y' ⟶ G.obj Z'} {z : Z ⟶ Z'} {b : Z ⟶ W} {b' : Z' ⟶ W'} {w : W ⟶ W'}
    (h₁ : t ≫ p' = p ≫ F.map y) (h₂ : y ≫ a' = a ≫ G.map z) (h₃ : z ≫ b' = b ≫ w) :
    t ≫ (p' ≫ F.map a') ≫ F.map (G.map b') =
      ((p ≫ F.map a) ≫ F.map (G.map b)) ≫ F.map (G.map w) := by
  simp only [Category.assoc, ← F.map_comp, ← G.map_comp, ← h₃]
  rw [reassoc_of% h₁, ← F.map_comp, reassoc_of% h₂, ← G.map_comp]

/-- The isomorphism `tildeBimoduleTensorIso` is natural in `M`. -/
lemma tildeBimoduleTensorIso_naturality {M M' : DerivedCategory (ModuleCat.{u} R)} (f : M ⟶ M') :
    Functor.whiskerRight ((bimoduleTensor k R).flip.map f) (associatedSheaf R) ≫
        (tildeBimoduleTensorIso k R M').hom =
      (tildeBimoduleTensorIso k R M).hom ≫ Functor.whiskerLeft (bimoduleSheaf k R)
        ((affineIntegralTransform k R).map ((associatedSheaf R).map f)) := by
  refine NatTrans.ext (funext fun P ↦ ?_)
  simp only [tildeBimoduleTensorIso, NatTrans.comp_app, Iso.trans_hom,
    tildeBimoduleTensorExtendIso_hom_app]
  exact tildeBimoduleTensorIso_naturality_diagram (specDerivedPushforward (CommRingCat.ofHom ι₁))
    ((specDerivedTensor (CommRingCat.of (R ⊗[k] R))).obj ((bimoduleSheaf k R).obj P))
    ((bimoduleSheafPushforwardIso k R).hom.naturality _)
    (associatedSheafTensorIso_naturality (R ⊗[k] R) _ P)
    ((bimoduleSheafPullbackIso k R).inv.naturality f)

/-! ### The diagonal -/

/-- The structure sheaf $\mathcal O_X$ of `X = Spec A`, in degree `0` of the derived category of
modules on `X`. -/
def structureSheafComplex (A : Type u) [CommRing A] :
    DerivedCategory (SpecModules (CommRingCat.of A)) :=
  (DerivedCategory.singleFunctor (SpecModules (CommRingCat.of A)) 0).obj (SheafOfModules.unit _)

/-- The complex of sheaves of the `A`-module `A` is the structure sheaf of `Spec A`. -/
def associatedSheafSelfIso (A : Type u) [CommRing A] :
    (associatedSheaf A).obj ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj
      (ModuleCat.of A A)) ≅ structureSheafComplex A :=
  (specDerivedTildeSingleIso (CommRingCat.of A) 0).app (ModuleCat.of A A) ≪≫
    (DerivedCategory.singleFunctor (SpecModules (CommRingCat.of A)) 0).mapIso tildeSelf

/-- The complex of sheaves of the diagonal bimodule `R` is the derived direct image
$\mathbf R\Delta_*\mathcal O_X$ of the structure sheaf of `X = Spec R` along the diagonal. -/
def diagonalTildeIso :
    (bimoduleSheaf k R).obj (diagonal k R) ≅
      (specDerivedPushforward (CommRingCat.ofHom μ)).obj (structureSheafComplex R) :=
  (bimoduleSheaf k R).mapIso
      (((ModuleCat.restrictScalars μ).mapDerivedCategorySingleFunctor 0).app
        (ModuleCat.of R R)).symm ≪≫
    (associatedSheafPushforwardIso μ).app _ ≪≫
      (specDerivedPushforward (CommRingCat.ofHom μ)).mapIso (associatedSheafSelfIso R)

variable {k R}

/-- The morphism $\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[n]$
corresponding to a morphism `x : R ⟶ R⟦n⟧` of `D(R ⊗[k] R)`. -/
def geometricDiagonalMorphism {n : ℤ} (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) :
    (specDerivedPushforward (CommRingCat.ofHom μ)).obj (structureSheafComplex R) ⟶
      ((specDerivedPushforward (CommRingCat.ofHom μ)).obj (structureSheafComplex R))⟦n⟧ :=
  (diagonalTildeIso k R).inv ≫ ShiftedHom.map x (bimoduleSheaf k R) ≫
    (diagonalTildeIso k R).hom⟦n⟧'

/-- The identification of the integral transform of $\widetilde M$ with kernel
$\mathbf R\Delta_*\mathcal O_X$ with $\widetilde M$, which corresponds to
$R \otimes^{\mathbf L}_R M \cong M$. -/
def affineIntegralTransformDiagonalIso (M : DerivedCategory (ModuleCat.{u} R)) :
    ((affineIntegralTransform k R).obj ((associatedSheaf R).obj M)).obj
        ((specDerivedPushforward (CommRingCat.ofHom μ)).obj (structureSheafComplex R)) ≅
      (associatedSheaf R).obj M :=
  ((affineIntegralTransform k R).obj ((associatedSheaf R).obj M)).mapIso
      (diagonalTildeIso k R).symm ≪≫
    (tildeBimoduleTensorIso k R M).symm.app (diagonal k R) ≪≫
      (associatedSheaf R).mapIso ((bimoduleTensorDiagonalIso k R).app M)

/-- Tensoring the morphism $\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[n]$ with
$\mathbf L(\pi_2)^*\widetilde M$ and applying $\mathbf R(\pi_1)_*$ gives the morphism
$\widetilde M \to \widetilde M[n]$ associated to `M ⟶ M⟦n⟧`. -/
theorem affineIntegralTransform_map_geometricDiagonalMorphism {n : ℤ}
    (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) (M : DerivedCategory (ModuleCat.{u} R)) :
    (affineIntegralTransformDiagonalIso M).inv ≫
        ShiftedHom.map (geometricDiagonalMorphism x)
          ((affineIntegralTransform k R).obj ((associatedSheaf R).obj M)) ≫
        (affineIntegralTransformDiagonalIso M).hom⟦n⟧' =
      ShiftedHom.map (diagonalOperator x M) (associatedSheaf R) := by
  exact (ShiftedHom.map_conj_of_iso x (tildeBimoduleTensorIso k R M) (diagonalTildeIso k R)
    ((bimoduleTensorDiagonalIso k R).app M)).trans
      (congrArg (ShiftedHom.map · (associatedSheaf R)) (diagonalOperator_eq_shiftedHomMap x M).symm)

/-- **Notation 4.1** (`not:local_action`), the geometric notation.  Let
$\xi \in \operatorname{Ext}^2_{R \otimes_k R}(R, R)$ and `M` in `D(R)`.  Tensoring the morphism
$\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[2]$ corresponding to $\xi$ with
$\mathbf L(\pi_2)^*\widetilde M$ and applying $\mathbf R(\pi_1)_*$ gives the morphism
$\widetilde M \to \widetilde M[2]$ corresponding to $\xi \otimes^{\mathbf L}_R M$.

Source statement: "In geometric notation, let $X=\operatorname{Spec}(R)$,
$\Delta\colon X\to X\times_k X$ be the diagonal, and $\pi_i\colon X\times_k X\to X$ be the
canonical projections.  Under the affine equivalence, $\xi$ corresponds to some
$\mathbf{R}\Delta_\ast\mathcal{O}_X \to \mathbf{R}\Delta_\ast\mathcal{O}_X[2]$.  Tensoring with
$\mathbf{L}(\pi_2)^\ast\widetilde{M}$, and applying $\mathbf{R}(\pi_1)_\ast$, yields
$\widetilde{M}\to\widetilde{M}[2]$. This morphism corresponds to $\xi\otimes_R^{\mathbf{L}}M$."

Here `k` is any commutative ring and `R` any commutative `k`-algebra, and the product $X \times_k X$
is `Spec (R ⊗[k] R)`, with $\Delta$, $\pi_1$, $\pi_2$ the spectra of the multiplication and of the
two inclusions. -/
@[paper Lan26l "not:local_action" "(geometric notation)"]
theorem affineIntegralTransform_map_diagonalExt
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (affineIntegralTransformDiagonalIso M).inv ≫
        ShiftedHom.map (geometricDiagonalMorphism (n := 2) ξ.hom)
          ((affineIntegralTransform k R).obj ((associatedSheaf R).obj M)) ≫
        (affineIntegralTransformDiagonalIso M).hom⟦(2 : ℤ)⟧' =
      ShiftedHom.map (diagonalExtOperator ξ M) (associatedSheaf R) := by
  rw [diagonalExtOperator_eq]
  exact affineIntegralTransform_map_geometricDiagonalMorphism (n := 2) ξ.hom M

end DCAG.CompleteIntersection
