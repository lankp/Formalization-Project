/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.GeometricNotationProduct
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.DerivedIntegralTransformShift
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.TildeDerivedPullbackShift
public import FourierMukai.ForStacks.AlgebraicGeometry.Modules.TildeDerivedTensorShift
public import StacksFrontier.Algebra.Homology.HomotopyCategory.MapHomotopyCategoryMate

/-!
# The identification of the integral transform of the diagonal with the identity

Let `k` be a commutative ring, `R` a commutative `k`-algebra, `X = Spec R`, and let
$\Delta : X \to X \times_k X$ be the diagonal.  The morphism
$\widetilde M \to \widetilde M[2]$ that a class $\xi$ in
$\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ induces through the integral transform with kernel
$\mathbf R\Delta_*\mathcal O_X$ depends on an identification
$$\mathbf R(\pi_1)_*(\mathbf R\Delta_*\mathcal O_X \otimes^{\mathbf L}
  \mathbf L(\pi_2)^* \widetilde M) \cong \widetilde M.$$
It corresponds to $\xi \otimes^{\mathbf L}_R M$ for every such identification that is natural in `M`
and compatible with the shifts of `M`, in particular for the geometric one, given by the projection
formula for $\Delta$ and by $\pi_i \circ \Delta = \operatorname{id}$ ([Lan26l, Notation 4.1]).

## Main definitions

* `FourierMukai.CompleteIntersection.tildeBimoduleTensorRightHom`: the isomorphism
  $\widetilde{P \otimes^{\mathbf L}_R M} \cong \mathbf R(\pi_1)_*(\widetilde P \otimes^{\mathbf L}
  \mathbf L(\pi_2)^* \widetilde M)$ as a morphism of functors of `M`.
* `FourierMukai.CompleteIntersection.productKernelTransform`: the integral transform on `X ×_k X`
  with a fixed kernel.
* `FourierMukai.CompleteIntersection.geometricDiagonalIso`: the geometric identification.

## Main results

* `FourierMukai.CompleteIntersection.productKernelTransform_map_productDiagonalMorphism`: the
  statement for every natural identification compatible with the shifts.
* `FourierMukai.CompleteIntersection.productKernelTransform_map_diagonalExt`: the statement for the
  geometric identification ([Lan26l, Notation 4.1]).

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open AlgebraicGeometry.Scheme.Modules

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

-- the first inclusion `R → R ⊗[k] R`
set_option quotPrecheck false in
local notation "ι₁" =>
  (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R)).toRingHom

-- the second inclusion `R → R ⊗[k] R`
set_option quotPrecheck false in
local notation "ι₂" => (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

/-! ### The comparisons as morphisms of functors of `M` -/

/-- For a homomorphism `φ : A → B`, the isomorphism `associatedSheafPullbackIso φ` commutes with the
shifts. -/
instance instCommShiftAssociatedSheafPullbackIsoHom {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) : NatTrans.CommShift (associatedSheafPullbackIso φ).hom ℤ :=
  instCommShiftTildeDerivedPullbackIsoHom (CommRingCat.ofHom φ)

/-- The inverse of the isomorphism `associatedSheafPullbackIso` commutes with the shifts. -/
instance instCommShiftAssociatedSheafPullbackIsoInv {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) : NatTrans.CommShift (associatedSheafPullbackIso φ).inv ℤ :=
  NatTrans.CommShift.of_iso_inv (associatedSheafPullbackIso φ) ℤ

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

/-- The inverse of the isomorphism `bimoduleSheafPullbackIso` commutes with the shifts. -/
instance instCommShiftBimoduleSheafPullbackIsoInv :
    NatTrans.CommShift (bimoduleSheafPullbackIso k R).inv ℤ :=
  instCommShiftAssociatedSheafPullbackIsoInv ι₂

/-- The integral transform
$N \mapsto \mathbf R(\pi_1)_*(K \otimes^{\mathbf L} \mathbf L(\pi_2)^* N)$ with a kernel `K` on
`Spec (R ⊗[k] R)`. -/
def affineKernelTransform (K : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))) :
    DerivedCategory (SpecModules (CommRingCat.of R)) ⥤
      DerivedCategory (SpecModules (CommRingCat.of R)) :=
  specDerivedPullback (CommRingCat.ofHom ι₂) ⋙
    (specDerivedTensor (CommRingCat.of (R ⊗[k] R))).obj K ⋙
      specDerivedPushforward (CommRingCat.ofHom ι₁)

/-- The integral transform `affineKernelTransform` commutes with the shifts. -/
instance instCommShiftAffineKernelTransform
    (K : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))) :
    (affineKernelTransform k R K).CommShift ℤ :=
  inferInstanceAs ((specDerivedPullback (CommRingCat.ofHom ι₂) ⋙
    (specDerivedTensor (CommRingCat.of (R ⊗[k] R))).obj K ⋙
      specDerivedPushforward (CommRingCat.ofHom ι₁)).CommShift ℤ)

variable (P : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)))

/-- The isomorphism $\widetilde{P \otimes^{\mathbf L}_R M} \cong \mathbf R(\pi_1)_*(\widetilde P
\otimes^{\mathbf L} \mathbf L(\pi_2)^* \widetilde M)$, as a morphism of functors of `M`. -/
def tildeBimoduleTensorRightHom :
    (bimoduleTensor k R).obj P ⋙ associatedSheaf R ⟶
      associatedSheaf R ⋙ affineKernelTransform k R ((bimoduleSheaf k R).obj P) :=
  Functor.kernelTransformHom (bimoduleTensorObjIso k R P).hom (bimoduleSheafPushforwardIso k R).hom
    (bimoduleSheafTensorRightHom k R P) (bimoduleSheafPullbackIso k R).inv

/-- The morphism `tildeBimoduleTensorRightHom` commutes with the shifts of `M`. -/
instance instCommShiftTildeBimoduleTensorRightHom :
    NatTrans.CommShift (tildeBimoduleTensorRightHom k R P) ℤ :=
  Functor.instCommShiftKernelTransformHom (bimoduleTensorObjIso k R P).hom
    (bimoduleSheafPushforwardIso k R).hom (bimoduleSheafTensorRightHom k R P)
      (bimoduleSheafPullbackIso k R).inv

/-- An identity in a composition can be dropped. -/
private lemma map_id_comp_diagram {𝒞 𝒟 : Type*} [Category* 𝒞] [Category* 𝒟] (S : 𝒞 ⥤ 𝒟) {X : 𝒞}
    {Y Z W : 𝒟} (a : S.obj X ⟶ Y) (b : Y ⟶ Z) (c : Z ⟶ W) :
    S.map (𝟙 X) ≫ a ≫ b ≫ c = (a ≫ b) ≫ c := by
  simp

/-- The morphism `tildeBimoduleTensorRightHom` is the isomorphism `tildeBimoduleTensorIso`. -/
lemma tildeBimoduleTensorRightHom_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (tildeBimoduleTensorRightHom k R P).app M = (tildeBimoduleTensorIso k R M).hom.app P :=
  (Functor.kernelTransformHom_app _ _ _ _ M).trans
    ((map_id_comp_diagram (associatedSheaf R) _ _ _).trans
      (congrArg (· ≫ _) (tildeBimoduleTensorExtendIso_hom_app M P).symm))

/-! ### The identification of Notation 4.1 as a morphism of functors of `M` -/

/-- The integral transform
$N \mapsto \mathbf R(\pi_1)_*(K \otimes^{\mathbf L} \mathbf L(\pi_2)^* N)$ with a kernel `K` on the
fibre product `X ×_k X`, for `X = Spec R`. -/
def productKernelTransform
    (K : DerivedCategory (Sheaves (pullback (structureMorphism k R) (structureMorphism k R)))) :
    DerivedCategory (SpecModules (CommRingCat.of R)) ⥤
      DerivedCategory (SpecModules (CommRingCat.of R)) :=
  derivedKernelTransform (pullback.fst (structureMorphism k R) (structureMorphism k R))
    (pullback.snd (structureMorphism k R) (structureMorphism k R)) K

/-- The integral transform `productKernelTransform` commutes with the shifts. -/
instance instCommShiftProductKernelTransform
    (K : DerivedCategory (Sheaves (pullback (structureMorphism k R) (structureMorphism k R)))) :
    (productKernelTransform k R K).CommShift ℤ :=
  instCommShiftDerivedKernelTransform _ _ K

variable {k R} in
/-- The morphism of integral transforms induced by a morphism of kernels on `X ×_k X`. -/
def productKernelTransformMap
    {K K' : DerivedCategory (Sheaves (pullback (structureMorphism k R) (structureMorphism k R)))}
    (g : K ⟶ K') : productKernelTransform k R K ⟶ productKernelTransform k R K' :=
  derivedKernelTransformMap _ _ g

/-- The morphism `productKernelTransformMap` commutes with the shifts. -/
instance instCommShiftProductKernelTransformMap
    {K K' : DerivedCategory (Sheaves (pullback (structureMorphism k R) (structureMorphism k R)))}
    (g : K ⟶ K') : NatTrans.CommShift (productKernelTransformMap g) ℤ :=
  instCommShiftDerivedKernelTransformMap _ _ g

/-- The comparison of the transform with a kernel `K` on `Spec (R ⊗[k] R)` with the transform on
`X ×_k X` with the pullback of `K` as its kernel. -/
def affineKernelTransformHom (K : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))) :
    affineKernelTransform k R K ⟶ productKernelTransform k R ((productPullback k R).obj K) :=
  derivedKernelTransformHom (productIsoSpec k R).hom (productIsoSpec_hom_fst k R)
    (productIsoSpec_hom_snd k R) K

/-- The comparison `affineKernelTransformHom` commutes with the shifts. -/
instance instCommShiftAffineKernelTransformHom
    (K : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))) :
    NatTrans.CommShift (affineKernelTransformHom k R K) ℤ :=
  instCommShiftDerivedKernelTransformHom (productIsoSpec k R).hom (productIsoSpec_hom_fst k R)
    (productIsoSpec_hom_snd k R) K

/-- The transformation `affineKernelTransformHom` for a complex `K` on `Spec (R ⊗[k] R)` is the
general transformation `derivedKernelTransformHom` for the isomorphism from `X ×_k X` to
`Spec (R ⊗[k] R)`, where `X = Spec R`. -/
lemma affineKernelTransformHom_eq
    (K : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R)))) :
    affineKernelTransformHom k R K = derivedKernelTransformHom (productIsoSpec k R).hom
      (productIsoSpec_hom_fst k R) (productIsoSpec_hom_snd k R) K :=
  rfl

/-- The isomorphism between the integral transforms on `Spec (R ⊗[k] R)` and on `X ×_k X`, for
`X = Spec R`, is the general isomorphism `derivedIntegralTransformIso` for the isomorphism of the
two schemes. -/
lemma affineIntegralTransformIso_eq (N : DerivedCategory (SpecModules (CommRingCat.of R))) :
    affineIntegralTransformIso k R N = derivedIntegralTransformIso (productIsoSpec k R).hom
      (productIsoSpec_hom_fst k R) (productIsoSpec_hom_snd k R) N :=
  rfl

/-- The morphism `affineKernelTransformHom` is the isomorphism `affineIntegralTransformIso`. -/
lemma affineKernelTransformHom_app (K : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R))))
    (N : DerivedCategory (SpecModules (CommRingCat.of R))) :
    (affineKernelTransformHom k R K).app N = (affineIntegralTransformIso k R N).hom.app K := by
  rw [affineKernelTransformHom_eq, affineIntegralTransformIso_eq]
  exact derivedKernelTransformHom_app _ _ _ _ _

/-- The comparison of the transform with kernel $\widetilde R$ on `Spec (R ⊗[k] R)` with the
transform with kernel $\mathbf R\Delta_*\mathcal O_X$ on `X ×_k X`. -/
def affineDiagonalKernelTransformHom :
    affineKernelTransform k R ((bimoduleSheaf k R).obj (diagonal k R)) ⟶
      productKernelTransform k R (diagonalStructureSheaf k R) :=
  affineKernelTransformHom k R ((bimoduleSheaf k R).obj (diagonal k R)) ≫
    productKernelTransformMap (K := (productPullback k R).obj
      ((bimoduleSheaf k R).obj (diagonal k R))) (diagonalProductIso k R).hom

/-- The comparison `affineDiagonalKernelTransformHom` commutes with the shifts. -/
instance instCommShiftAffineDiagonalKernelTransformHom :
    NatTrans.CommShift (affineDiagonalKernelTransformHom k R) ℤ := by
  have h₂ := instCommShiftAffineKernelTransformHom k R
    ((bimoduleSheaf k R).obj (diagonal k R))
  have h₃ := instCommShiftProductKernelTransformMap k R (K := (productPullback k R).obj
    ((bimoduleSheaf k R).obj (diagonal k R))) (diagonalProductIso k R).hom
  dsimp only [affineDiagonalKernelTransformHom]
  infer_instance

/-- The inverse of the identification of the integral transform of $\widetilde M$ with kernel
$\mathbf R\Delta_*\mathcal O_X$ with $\widetilde M$ that corresponds to
$R \otimes^{\mathbf L}_R M \cong M$, as a morphism of functors of `M`. -/
def diagonalKernelTransformInv :
    associatedSheaf R ⟶
      associatedSheaf R ⋙ productKernelTransform k R (diagonalStructureSheaf k R) :=
  (Functor.leftUnitor _).inv ≫
    Functor.whiskerRight (bimoduleTensorDiagonalIso k R).inv (associatedSheaf R) ≫
      tildeBimoduleTensorRightHom k R (diagonal k R) ≫
        Functor.whiskerLeft (associatedSheaf R) (affineDiagonalKernelTransformHom k R)

/-- The morphism `diagonalKernelTransformInv` commutes with the shifts of `M`. -/
instance instCommShiftDiagonalKernelTransformInv :
    NatTrans.CommShift (diagonalKernelTransformInv k R) ℤ := by
  have := NatTrans.CommShift.of_iso_inv (bimoduleTensorDiagonalIso k R) ℤ
  have h₁ := instCommShiftTildeBimoduleTensorRightHom k R (diagonal k R)
  dsimp only [diagonalKernelTransformInv]
  infer_instance

/-! ### Comparison with the identification of Notation 4.1 -/

/-- The components of a composite. -/
private lemma app_of_eq_comp {C D : Type*} [Category* C] [Category* D] {F G H : C ⥤ D} {a : F ⟶ H}
    {b : F ⟶ G} {c : G ⟶ H} (h : a = b ≫ c) (X : C) : a.app X = b.app X ≫ c.app X := by
  rw [h, NatTrans.comp_app]

/-- The components of a composite of whiskered natural transformations. -/
private lemma app_of_eq_unit_whisker {C D : Type*} [Category* C] [Category* D] {S : C ⥤ D}
    {B : C ⥤ C} {K₁ K₂ : D ⥤ D} {a : S ⟶ S ⋙ K₂} {u : 𝟭 C ⟶ B} {t : B ⋙ S ⟶ S ⋙ K₁} {x : K₁ ⟶ K₂}
    (h : a = (Functor.leftUnitor S).inv ≫ Functor.whiskerRight u S ≫ t ≫ Functor.whiskerLeft S x)
    (X : C) : a.app X = S.map (u.app X) ≫ t.app X ≫ x.app (S.obj X) := by
  simp [h]

/-- The inverse of the composite of three isomorphisms induced by functors. -/
private lemma inv_of_eq_mapIso_trans {C D E E' : Type*} [Category* C] [Category* D] [Category* E]
    [Category* E'] {B : C ⥤ D} {T : D ⥤ E} {T' : C ⥤ E'} {Φ : E' ⥤ E} {i : B ⋙ T ≅ T' ⋙ Φ} {X : C}
    {K : E'} {κ : T'.obj X ≅ K} {Z : D} {u : B.obj X ≅ Z} {a : Φ.obj K ≅ T.obj Z}
    (h : a = Φ.mapIso κ.symm ≪≫ i.symm.app X ≪≫ T.mapIso u) :
    a.inv = T.map u.inv ≫ i.hom.app X ≫ Φ.map κ.hom := by
  simp [h]

/-- At a complex `N` on `X = Spec R`, the transformation `affineDiagonalKernelTransformHom` is the
comparison of the integral transforms on `Spec (R ⊗[k] R)` and on `X ×_k X` with kernel the diagonal
bimodule, followed by the identification of this kernel with `RΔ_*𝒪_X`. -/
lemma affineDiagonalKernelTransformHom_app (N : DerivedCategory (SpecModules (CommRingCat.of R))) :
    (affineDiagonalKernelTransformHom k R).app N =
      (affineIntegralTransformIso k R N).hom.app
          ((bimoduleSheaf k R).obj (diagonal k R)) ≫
        ((productIntegralTransform k R).obj N).map (diagonalProductIso k R).hom := by
  have h : affineDiagonalKernelTransformHom k R =
      affineKernelTransformHom k R ((bimoduleSheaf k R).obj (diagonal k R)) ≫
        productKernelTransformMap (K := (productPullback k R).obj
          ((bimoduleSheaf k R).obj (diagonal k R))) (diagonalProductIso k R).hom := by
    rw [affineDiagonalKernelTransformHom]
  exact (app_of_eq_comp h N).trans (congrArg (· ≫ _) (affineKernelTransformHom_app k R _ N))

/-- At a complex `M` of `R`-modules, the transformation `diagonalKernelTransformInv` is the inverse
of the unit isomorphism `R ⊗ᴸ_R M ≅ M`, followed by the comparison of `R ⊗ᴸ_R M` with the integral
transform on `Spec (R ⊗[k] R)` and by the transformation to the integral transform with kernel
`RΔ_*𝒪_X`. -/
lemma diagonalKernelTransformInv_app_eq (M : DerivedCategory (ModuleCat.{u} R)) :
    (diagonalKernelTransformInv k R).app M =
      (associatedSheaf R).map ((bimoduleTensorDiagonalIso k R).inv.app M) ≫
      (tildeBimoduleTensorRightHom k R (diagonal k R)).app M ≫
      (affineDiagonalKernelTransformHom k R).app ((associatedSheaf R).obj M) := by
  have h : diagonalKernelTransformInv k R = (Functor.leftUnitor _).inv ≫
      Functor.whiskerRight (bimoduleTensorDiagonalIso k R).inv (associatedSheaf R) ≫
        tildeBimoduleTensorRightHom k R (diagonal k R) ≫
          Functor.whiskerLeft (associatedSheaf R) (affineDiagonalKernelTransformHom k R) := by
    rw [diagonalKernelTransformInv]
  exact app_of_eq_unit_whisker h M

/-- The inverse of the isomorphism from the integral transform of `M` with kernel `RΔ_*𝒪_X` to `M`
is the inverse of the unit isomorphism `R ⊗ᴸ_R M ≅ M`, followed by the comparison of `R ⊗ᴸ_R M` with
the integral transform on `X ×_k X` and by the identification of the diagonal bimodule with
`RΔ_*𝒪_X`. -/
lemma productIntegralTransformDiagonalIso_inv (M : DerivedCategory (ModuleCat.{u} R)) :
    (productIntegralTransformDiagonalIso M).inv =
      (associatedSheaf R).map ((bimoduleTensorDiagonalIso k R).app M).inv ≫
        (tildeBimoduleTensorProductIso k R M).hom.app (diagonal k R) ≫
          ((productIntegralTransform k R).obj ((associatedSheaf R).obj M)).map
            (diagonalProductIso k R).hom := by
  have h : productIntegralTransformDiagonalIso M =
      ((productIntegralTransform k R).obj ((associatedSheaf R).obj M)).mapIso
        (diagonalProductIso k R).symm ≪≫
      (tildeBimoduleTensorProductIso k R M).symm.app (diagonal k R) ≪≫
        (associatedSheaf R).mapIso ((bimoduleTensorDiagonalIso k R).app M) := by
    rw [productIntegralTransformDiagonalIso]
  exact inv_of_eq_mapIso_trans h

/-- The components of a composite with a whiskered natural transformation. -/
private lemma app_of_eq_comp_whiskerLeft {C D D' E : Type*} [Category* C] [Category* D]
    [Category* D'] [Category* E] {S : C ⥤ D} {L : D ⥤ D'} {A : C ⥤ E} {B : D ⥤ E} {G : D' ⥤ E}
    {t : A ⟶ (S ⋙ L) ⋙ G} {a : A ⟶ S ⋙ B} {c : B ⟶ L ⋙ G}
    (h : t = a ≫ Functor.whiskerLeft S c ≫ (Functor.associator S L G).inv) (X : C) :
    t.app X = a.app X ≫ c.app (S.obj X) := by
  simp [h]

/-- At `P` in `D(R ⊗[k] R)`, the isomorphism from the complex of sheaves of `P ⊗ᴸ_R M` to the
integral transform on `X ×_k X` is the isomorphism to the integral transform on `Spec (R ⊗[k] R)`,
followed by the comparison of the two integral transforms. -/
lemma tildeBimoduleTensorProductIso_hom_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (tildeBimoduleTensorProductIso k R M).hom.app P =
      (tildeBimoduleTensorIso k R M).hom.app P ≫
        (affineIntegralTransformIso k R ((associatedSheaf R).obj M)).hom.app
          ((bimoduleSheaf k R).obj P) :=
  app_of_eq_comp_whiskerLeft (S := bimoduleSheaf k R) (L := productPullback k R)
    (B := (affineIntegralTransform k R).obj ((associatedSheaf R).obj M))
    (G := (productIntegralTransform k R).obj ((associatedSheaf R).obj M))
    (a := (tildeBimoduleTensorIso k R M).hom)
    (c := (affineIntegralTransformIso k R ((associatedSheaf R).obj M)).hom)
    (tildeBimoduleTensorProductIso_hom k R M) P

/-- Associativity of a fourfold composite. -/
private lemma comp_assoc_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z W V : 𝒟} (u : X ⟶ Y) (a : Y ⟶ Z)
    (b : Z ⟶ W) (c : W ⟶ V) {l r : X ⟶ V} (hl : l = u ≫ a ≫ b ≫ c)
    (hr : r = u ≫ (a ≫ b) ≫ c) : l = r := by
  rw [hl, hr, Category.assoc]

/-- The morphism `diagonalKernelTransformInv` is the inverse of the isomorphism
`productIntegralTransformDiagonalIso`. -/
lemma diagonalKernelTransformInv_app (M : DerivedCategory (ModuleCat.{u} R)) :
    (diagonalKernelTransformInv k R).app M = (productIntegralTransformDiagonalIso M).inv := by
  have hl := diagonalKernelTransformInv_app_eq k R M
  rw [tildeBimoduleTensorRightHom_app, affineDiagonalKernelTransformHom_app] at hl
  have hr := productIntegralTransformDiagonalIso_inv k R M
  rw [tildeBimoduleTensorProductIso_hom_app] at hr
  exact comp_assoc_diagram _ _ _ _ hl hr

/-! ### Every natural identification -/

/-- Conjugation of a shifted morphism by two isomorphisms that differ by an automorphism which
commutes with the conjugate. -/
private lemma conj_eq_of_comm {𝒟 : Type*} [Category* 𝒟] (T : 𝒟 ⥤ 𝒟) {X Z : 𝒟} {a κ : X ≅ Z}
    {y : X ⟶ T.obj X} {f : Z ⟶ T.obj Z} (h : a.inv ≫ y ≫ T.map a.hom = f)
    (hf : f ≫ T.map (a.inv ≫ κ.hom) = (a.inv ≫ κ.hom) ≫ f) :
    κ.inv ≫ y ≫ T.map κ.hom = f := by
  have hy : y ≫ T.map κ.hom = a.hom ≫ f ≫ T.map (a.inv ≫ κ.hom) := by
    rw [← h]
    simp [← T.map_comp_assoc]
  rw [hy, hf]
  simp

variable {k R}

/-- For an identification `κ` of the integral transform of $\widetilde M$ with kernel
$\mathbf R\Delta_*\mathcal O_X$ with $\widetilde M$ that is natural in `M` and compatible with the
shifts of `M`, the morphism $\widetilde M \to \widetilde M[n]$ induced by
$\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[n]$ through `κ` is the one
associated to `M ⟶ M⟦n⟧`. -/
theorem productKernelTransform_map_productDiagonalMorphism
    (κ : associatedSheaf R ⋙ productKernelTransform k R (diagonalStructureSheaf k R) ≅
      associatedSheaf R) [NatTrans.CommShift κ.hom ℤ] {n : ℤ}
    (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) (M : DerivedCategory (ModuleCat.{u} R)) :
    κ.inv.app M ≫ ShiftedHom.map (productDiagonalMorphism x)
        ((productIntegralTransform k R).obj ((associatedSheaf R).obj M)) ≫ (κ.hom.app M)⟦n⟧' =
      ShiftedHom.map (diagonalOperator x M) (associatedSheaf R) := by
  have h := ShiftedHom.map_comp_shift_app (diagonalOperator x M)
    (diagonalKernelTransformInv k R ≫ κ.hom)
  rw [app_of_eq_comp rfl M, diagonalKernelTransformInv_app] at h
  exact conj_eq_of_comm (shiftFunctor _ n) (κ := κ.app M)
    (productIntegralTransform_map_productDiagonalMorphism x M) h

/-! ### The geometric identification -/

variable (k R)

/-- The morphism $\mathbf R(\pi_1)_*(\mathbf R\Delta_*\mathcal O_X \otimes^{\mathbf L}
\mathbf L(\pi_2)^* N) \to N$ given by the projection formula for the diagonal $\Delta$ and by
$\pi_1 \circ \Delta = \operatorname{id} = \pi_2 \circ \Delta$, as a morphism of functors of
`N`. -/
def diagonalKernelTransformHom :
    productKernelTransform k R (diagonalStructureSheaf k R) ⟶
      𝟭 (DerivedCategory (SpecModules (CommRingCat.of R))) :=
  sectionKernelTransformHom (pullback.diagonal (structureMorphism k R))
    (pullback.diagonal_fst (structureMorphism k R)) (pullback.diagonal_snd (structureMorphism k R))

/-- The morphism `diagonalKernelTransformHom` commutes with the shifts of `N`. -/
instance instCommShiftDiagonalKernelTransformHom :
    NatTrans.CommShift (diagonalKernelTransformHom k R) ℤ :=
  instCommShiftSectionKernelTransformHom (pullback.diagonal (structureMorphism k R))
    (pullback.diagonal_fst (structureMorphism k R)) (pullback.diagonal_snd (structureMorphism k R))

/-- The morphism `diagonalKernelTransformHom` is an isomorphism on $\widetilde M$. -/
instance isIso_diagonalKernelTransformHom_app (M : DerivedCategory (ModuleCat.{u} R)) :
    IsIso ((diagonalKernelTransformHom k R).app ((associatedSheaf R).obj M)) :=
  NatTrans.isIso_app_of_heq (diagonalKernelTransformHom k R)
    (sectionKernelTransformHom (pullback.diagonal (structureMorphism k R))
      (pullback.diagonal_fst _) (pullback.diagonal_snd _)) rfl rfl HEq.rfl
    ((associatedSheaf R).obj M)
    (isIso_sectionKernelTransformHom_app (pullback.diagonal (structureMorphism k R))
      (pullback.diagonal_fst _) (pullback.diagonal_snd _) ((associatedSheaf R).obj M)
      (isQuasicoherent_homology_specDerivedTilde (CommRingCat.of R) M))

/-- A natural transformation from an endofunctor to the identity that is invertible on the values of
a functor `S` becomes an isomorphism after composition with `S`. -/
private lemma isIso_whiskerLeft_comp_rightUnitor {C D : Type*} [Category* C] [Category* D]
    {S : C ⥤ D} {T : D ⥤ D} (t : T ⟶ 𝟭 D) (h : ∀ X, IsIso (t.app (S.obj X))) :
    IsIso (Functor.whiskerLeft S t ≫ (Functor.rightUnitor S).hom) := by
  have : ∀ X, IsIso ((Functor.whiskerLeft S t).app X) := h
  have := NatIso.isIso_of_isIso_app (Functor.whiskerLeft S t)
  infer_instance

/-- The geometric identification of the integral transform of $\widetilde M$ with kernel
$\mathbf R\Delta_*\mathcal O_X$ with $\widetilde M$, natural in `M`: the projection formula for the
diagonal $\Delta$, and $\pi_1 \circ \Delta = \operatorname{id} = \pi_2 \circ \Delta$. -/
def geometricDiagonalIso :
    associatedSheaf R ⋙ productKernelTransform k R (diagonalStructureSheaf k R) ≅
      associatedSheaf R :=
  @asIso _ _ _ _ (Functor.whiskerLeft (associatedSheaf R) (diagonalKernelTransformHom k R) ≫
      (Functor.rightUnitor (associatedSheaf R)).hom)
    (by exact isIso_whiskerLeft_comp_rightUnitor _ (isIso_diagonalKernelTransformHom_app k R))

/-- The geometric identification commutes with the shifts of `M`. -/
instance instCommShiftGeometricDiagonalIsoHom :
    NatTrans.CommShift (geometricDiagonalIso k R).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft (associatedSheaf R)
    (diagonalKernelTransformHom k R) ≫ (Functor.rightUnitor (associatedSheaf R)).hom) ℤ)

variable {k R}

/-- **Notation 4.1** (`not:local_action`), the geometric notation on `X ×_k X`.  Let
$\xi \in \operatorname{Ext}^2_{R \otimes_k R}(R, R)$ and `M` in `D(R)`.  Tensoring the morphism
$\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[2]$ on the fibre product
`X ×_k X` corresponding to $\xi$ with $\mathbf L(\pi_2)^*\widetilde M$ and applying
$\mathbf R(\pi_1)_*$ gives the morphism $\widetilde M \to \widetilde M[2]$ corresponding to
$\xi \otimes^{\mathbf L}_R M$.

Source statement: "In geometric notation, let $X=\operatorname{Spec}(R)$,
$\Delta\colon X\to X\times_k X$ be the diagonal, and $\pi_i\colon X\times_k X\to X$ be the
canonical projections.  Under the affine equivalence, $\xi$ corresponds to some
$\mathbf{R}\Delta_\ast\mathcal{O}_X \to \mathbf{R}\Delta_\ast\mathcal{O}_X[2]$.  Tensoring with
$\mathbf{L}(\pi_2)^\ast\widetilde{M}$, and applying $\mathbf{R}(\pi_1)_\ast$, yields
$\widetilde{M}\to\widetilde{M}[2]$. This morphism corresponds to $\xi\otimes_R^{\mathbf{L}}M$."

Here `k` is any commutative ring and `R` any commutative `k`-algebra, and the affine equivalence is
$P \mapsto \mathbf Le^*\widetilde P$ for `e : X ×_k X ≅ Spec (R ⊗[k] R)`.  The transform of
$\mathbf R\Delta_*\mathcal O_X$ is identified with $\widetilde M$ by the projection formula for
$\Delta$ and $\pi_1 \circ \Delta = \operatorname{id} = \pi_2 \circ \Delta$
(`geometricDiagonalIso`); every other identification natural in `M` and compatible with its shifts
gives the same morphism (`productKernelTransform_map_productDiagonalMorphism`). -/
@[paper Lan26l "not:local_action" "(geometric notation, fibre product)"]
theorem productKernelTransform_map_diagonalExt
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (geometricDiagonalIso k R).inv.app M ≫
        ShiftedHom.map (productDiagonalMorphism (n := 2) ξ.hom)
          ((productIntegralTransform k R).obj ((associatedSheaf R).obj M)) ≫
        ((geometricDiagonalIso k R).hom.app M)⟦(2 : ℤ)⟧' =
      ShiftedHom.map (diagonalExtOperator ξ M) (associatedSheaf R) :=
  productKernelTransform_map_productDiagonalMorphism (geometricDiagonalIso k R) (n := 2) ξ.hom M

end FourierMukai.CompleteIntersection
