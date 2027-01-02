/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.RestrictionToAnOpen
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.PullbackOnRingedSpaces
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.ModulesOnSites.Sheaf.FlatOpenRestriction
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedIntegralTransform
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.GeometricNotation
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.RelativeTorAmplitudeAffine

/-!
# The tensor product over the right action as an integral transform on `X ×_k X`

Let `k` be a commutative ring, `R` a commutative `k`-algebra and `X = Spec R`, with the diagonal
$\Delta : X \to X \times_k X$ and the projections $\pi_1, \pi_2 : X \times_k X \to X$ of the fibre
product of schemes.  Along the isomorphism `e : X ×_k X ≅ Spec (R ⊗[k] R)` a complex `P` of
`R ⊗[k] R`-modules has the complex of sheaves $\Gamma(P) = \mathbf Le^* \widetilde P$ on
`X ×_k X`.  For `M` in `D(R)` there is an isomorphism
$$\widetilde{P \otimes^{\mathbf L}_R M} \cong
  \mathbf R(\pi_1)_*(\Gamma(P) \otimes^{\mathbf L} \mathbf L(\pi_2)^* \widetilde M),$$
natural in `P` and `M` and compatible with the shifts of `P`, and
$\Gamma(R) \cong \mathbf R\Delta_*\mathcal O_X$.  Hence the morphism $\xi \otimes^{\mathbf L}_R M$
of a class $\xi$ in $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ is the one that the integral
transform induces from the morphism $\mathbf R\Delta_*\mathcal O_X \to \mathbf
R\Delta_*\mathcal O_X[2]$ corresponding to $\xi$ ([Lan26l, Notation 4.1]).

## Main definitions

* `DCAG.CompleteIntersection.productSheaf`: the functor $\Gamma$.
* `DCAG.CompleteIntersection.productIntegralTransform`: the integral transforms on
  `X ×_k X`.
* `DCAG.CompleteIntersection.tildeBimoduleTensorProductIso`: the first isomorphism.
* `DCAG.CompleteIntersection.diagonalProductIso`: the second isomorphism.
* `DCAG.CompleteIntersection.productDiagonalMorphism`: the morphism corresponding to a
  morphism `R ⟶ R⟦n⟧` in `D(R ⊗[k] R)`.

## Main results

* `DCAG.CompleteIntersection.productIntegralTransform_map_diagonalExt`: the geometric
  description of $\xi \otimes^{\mathbf L}_R M$ ([Lan26l, Notation 4.1]), through the
  identification of $\mathbf R(\pi_1)_*(\mathbf R\Delta_*\mathcal O_X \otimes^{\mathbf L}
  \mathbf L(\pi_2)^* \widetilde M)$ with $\widetilde M$ that corresponds to
  $R \otimes^{\mathbf L}_R M \cong M$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.AffineRelativeTorAmplitude (specMap)

open AlgebraicGeometry.Scheme.Modules

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-! ### The fibre product -/

/-- The isomorphism of the fibre product `X ×_k X` with `Spec (R ⊗[k] R)`, for `X = Spec R`. -/
def productIsoSpec : pullback (specMap k R) (specMap k R) ≅
    Spec (CommRingCat.of (R ⊗[k] R)) :=
  pullbackSpecIso k R R

-- the first inclusion `R → R ⊗[k] R`
local notation "ι₁" =>
  AlgHom.toRingHom (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R) (B := R))

-- the second inclusion `R → R ⊗[k] R`
local notation "ι₂" =>
  AlgHom.toRingHom (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R))

-- the multiplication `R ⊗[k] R → R`
local notation "μ" => AlgHom.toRingHom (Algebra.TensorProduct.lmul' k (S := R))

/-- For `X = Spec R`, the isomorphism from `X ×_k X` to `Spec (R ⊗[k] R)`, followed by the morphism
to `X` given by the first inclusion `R → R ⊗[k] R`, is the first projection. -/
lemma productIsoSpec_hom_fst : (productIsoSpec k R).hom ≫ Spec.map (CommRingCat.ofHom ι₁) =
    pullback.fst (specMap k R) (specMap k R) :=
  pullbackSpecIso_hom_fst k R R

/-- For `X = Spec R`, the isomorphism from `X ×_k X` to `Spec (R ⊗[k] R)`, followed by the morphism
to `X` given by the second inclusion `R → R ⊗[k] R`, is the second projection. -/
lemma productIsoSpec_hom_snd : (productIsoSpec k R).hom ≫ Spec.map (CommRingCat.ofHom ι₂) =
    pullback.snd (specMap k R) (specMap k R) :=
  pullbackSpecIso_hom_snd k R R

/-- For `X = Spec R`, the isomorphism from `Spec (R ⊗[k] R)` to `X ×_k X`, followed by the first
projection, is the morphism given by the first inclusion `R → R ⊗[k] R`. -/
lemma productIsoSpec_inv_fst : (productIsoSpec k R).inv ≫
    pullback.fst (specMap k R) (specMap k R) =
      Spec.map (CommRingCat.ofHom ι₁) := by
  rw [Iso.inv_comp_eq, productIsoSpec_hom_fst]

/-- For `X = Spec R`, the isomorphism from `Spec (R ⊗[k] R)` to `X ×_k X`, followed by the second
projection, is the morphism given by the second inclusion `R → R ⊗[k] R`. -/
lemma productIsoSpec_inv_snd : (productIsoSpec k R).inv ≫
    pullback.snd (specMap k R) (specMap k R) =
      Spec.map (CommRingCat.ofHom ι₂) := by
  rw [Iso.inv_comp_eq, productIsoSpec_hom_snd]

/-- For `X = Spec R`, the diagonal of `X ×_k X`, followed by the isomorphism to `Spec (R ⊗[k] R)`,
is the morphism given by the multiplication `R ⊗[k] R → R`. -/
lemma diagonal_productIsoSpec_hom :
    pullback.diagonal (specMap k R) ≫ (productIsoSpec k R).hom =
      Spec.map (CommRingCat.ofHom μ) := by
  rw [← Iso.eq_comp_inv]
  refine pullback.hom_ext ?_ ?_
  · rw [pullback.diagonal_fst, Category.assoc, productIsoSpec_inv_fst,
      ← Spec.map_comp, ← Spec.map_id]
    exact congrArg (fun φ : R →ₐ[k] R ↦ Spec.map (CommRingCat.ofHom φ.toRingHom))
      Algebra.TensorProduct.lmul'_comp_includeLeft.symm
  · rw [pullback.diagonal_snd, Category.assoc, productIsoSpec_inv_snd,
      ← Spec.map_comp, ← Spec.map_id]
    exact congrArg (fun φ : R →ₐ[k] R ↦ Spec.map (CommRingCat.ofHom φ.toRingHom))
      Algebra.TensorProduct.lmul'_comp_includeRight.symm

/-! ### The integral transform -/

/-- The derived pullback along the isomorphism `X ×_k X ≅ Spec (R ⊗[k] R)`. -/
def productPullback : DerivedCategory (SpecModules (CommRingCat.of (R ⊗[k] R))) ⥤
    DerivedCategory (pullback (specMap k R) (specMap k R)).Modules :=
  derivedPullback (productIsoSpec k R).hom

instance : (productPullback k R).CommShift ℤ :=
  instCommShiftDerivedPullback (productIsoSpec k R).hom

/-- The functor $\Gamma$ from `D(R ⊗[k] R)` to the derived category of modules on `X ×_k X`: the
pullback of $\widetilde P$ along the isomorphism `X ×_k X ≅ Spec (R ⊗[k] R)`. -/
def productSheaf : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) ⥤
    DerivedCategory (pullback (specMap k R) (specMap k R)).Modules :=
  bimoduleSheaf k R ⋙ productPullback k R

instance : (productSheaf k R).CommShift ℤ :=
  inferInstanceAs ((bimoduleSheaf k R ⋙ productPullback k R).CommShift ℤ)

/-- The integral transform $(N, K) \mapsto \mathbf R(\pi_1)_*(K \otimes^{\mathbf L}
\mathbf L(\pi_2)^* N)$ for the projections of the fibre product `X ×_k X`, `X = Spec R`. -/
def productIntegralTransform :
    DerivedCategory (SpecModules (CommRingCat.of R)) ⥤
      DerivedCategory (pullback (specMap k R) (specMap k R)).Modules ⥤
        DerivedCategory (SpecModules (CommRingCat.of R)) :=
  derivedIntegralTransform (pullback.fst (specMap k R) (specMap k R))
    (pullback.snd (specMap k R) (specMap k R))

instance (N : DerivedCategory (SpecModules (CommRingCat.of R))) :
    ((productIntegralTransform k R).obj N).CommShift ℤ :=
  instCommShiftDerivedIntegralTransformObj (pullback.fst (specMap k R) (specMap k R))
    (pullback.snd (specMap k R) (specMap k R)) N

/-- The transform on `Spec (R ⊗[k] R)` with kernel `K` is the transform on `X ×_k X` with the
pullback of `K` as its kernel. -/
def affineIntegralTransformIso (N : DerivedCategory (SpecModules (CommRingCat.of R))) :
    (affineIntegralTransform k R).obj N ≅
      productPullback k R ⋙ (productIntegralTransform k R).obj N :=
  derivedIntegralTransformIso (productIsoSpec k R).hom (productIsoSpec_hom_fst k R)
    (productIsoSpec_hom_snd k R) N

instance (N : DerivedCategory (SpecModules (CommRingCat.of R))) :
    NatTrans.CommShift (affineIntegralTransformIso k R N).hom ℤ :=
  instCommShiftDerivedIntegralTransformIsoHom (productIsoSpec k R).hom
    (productIsoSpec_hom_fst k R) (productIsoSpec_hom_snd k R) N

/-- The isomorphism between the integral transforms on `Spec (R ⊗[k] R)` and on `X ×_k X`, for
`X = Spec R`, is natural in the complex on `X` that is transformed. -/
lemma affineIntegralTransformIso_naturality
    {N N' : DerivedCategory (SpecModules (CommRingCat.of R))} (g : N ⟶ N') :
    (affineIntegralTransform k R).map g ≫ (affineIntegralTransformIso k R N').hom =
      (affineIntegralTransformIso k R N).hom ≫ Functor.whiskerLeft
        (productPullback k R) ((productIntegralTransform k R).map g) :=
  derivedIntegralTransformIso_naturality (productIsoSpec k R).hom (productIsoSpec_hom_fst k R)
    (productIsoSpec_hom_snd k R) g

/-- For `P` in `D(R ⊗[k] R)` and `M` in `D(R)`, the isomorphism
$$\widetilde{P \otimes^{\mathbf L}_R M} \cong
  \mathbf R(\pi_1)_*(\Gamma(P) \otimes^{\mathbf L} \mathbf L(\pi_2)^* \widetilde M),$$
for the projections of the fibre product `X ×_k X`, natural in `P`. -/
def tildeBimoduleTensorProductIso (M : DerivedCategory (ModuleCat.{u} R)) :
    (bimoduleTensor k R).flip.obj M ⋙ associatedSheaf R ≅
      productSheaf k R ⋙ (productIntegralTransform k R).obj ((associatedSheaf R).obj M) :=
  tildeBimoduleTensorIso k R M ≪≫
    Functor.isoWhiskerLeft (bimoduleSheaf k R)
      (affineIntegralTransformIso k R ((associatedSheaf R).obj M)) ≪≫
    (Functor.associator _ _ _).symm

/-- The composite of an isomorphism, a whiskering and an associator, as a natural transformation. -/
private lemma trans_isoWhiskerLeft_trans_associator_hom {C D D' E : Type*} [Category* C]
    [Category* D] [Category* D'] [Category* E] {S : C ⥤ D} {L : D ⥤ D'} {A : C ⥤ E} {B : D ⥤ E}
    {G : D' ⥤ E} (a : A ≅ S ⋙ B) (c : B ≅ L ⋙ G) :
    (a ≪≫ Functor.isoWhiskerLeft S c ≪≫ (Functor.associator S L G).symm).hom =
      a.hom ≫ Functor.whiskerLeft S c.hom ≫ (Functor.associator S L G).inv :=
  rfl

/-- For `M` in `D(R)`, the isomorphism from the complex of sheaves of `P ⊗ᴸ_R M` to the integral
transform on `X ×_k X`, as an isomorphism of functors of `P`, is the isomorphism to the integral
transform on `Spec (R ⊗[k] R)`, followed by the comparison of the two integral transforms. -/
lemma tildeBimoduleTensorProductIso_hom (M : DerivedCategory (ModuleCat.{u} R)) :
    (tildeBimoduleTensorProductIso k R M).hom = (tildeBimoduleTensorIso k R M).hom ≫
      Functor.whiskerLeft (bimoduleSheaf k R)
        (affineIntegralTransformIso k R ((associatedSheaf R).obj M)).hom ≫
      (Functor.associator (bimoduleSheaf k R) (productPullback k R)
        ((productIntegralTransform k R).obj ((associatedSheaf R).obj M))).inv :=
  trans_isoWhiskerLeft_trans_associator_hom (tildeBimoduleTensorIso k R M)
    (affineIntegralTransformIso k R ((associatedSheaf R).obj M))

/-- The isomorphism `tildeBimoduleTensorProductIso` commutes with the shifts of `P`. -/
instance instCommShiftTildeBimoduleTensorProductIsoHom (M : DerivedCategory (ModuleCat.{u} R)) :
    NatTrans.CommShift (tildeBimoduleTensorProductIso k R M).hom ℤ := by
  rw [tildeBimoduleTensorProductIso_hom]
  exact inferInstanceAs (NatTrans.CommShift ((tildeBimoduleTensorIso k R M).hom ≫
    Functor.whiskerLeft (bimoduleSheaf k R)
      (affineIntegralTransformIso k R ((associatedSheaf R).obj M)).hom ≫
    (Functor.associator (bimoduleSheaf k R) (productPullback k R)
      ((productIntegralTransform k R).obj ((associatedSheaf R).obj M))).inv) ℤ)

/-- Whiskering of a composite of two naturality squares. -/
private lemma whisker_naturality {C D D' E : Type*} [Category* C] [Category* D] [Category* D']
    [Category* E] {S : C ⥤ D} {L : D ⥤ D'} {A A' : C ⥤ E} {B B' : D ⥤ E} {G G' : D' ⥤ E}
    {t : A ⟶ A'} {a : A ⟶ S ⋙ B} {a' : A' ⟶ S ⋙ B'} {b : B ⟶ B'} {c : B ⟶ L ⋙ G}
    {c' : B' ⟶ L ⋙ G'} {g : G ⟶ G'} (h₁ : t ≫ a' = a ≫ Functor.whiskerLeft S b)
    (h₂ : b ≫ c' = c ≫ Functor.whiskerLeft L g) :
    t ≫ a' ≫ Functor.whiskerLeft S c' ≫ (Functor.associator S L G').inv =
      (a ≫ Functor.whiskerLeft S c ≫ (Functor.associator S L G).inv) ≫
        Functor.whiskerLeft (S ⋙ L) g := by
  rw [reassoc_of% h₁, ← Functor.whiskerLeft_comp_assoc, h₂]
  ext X
  simp

/-- The isomorphism `tildeBimoduleTensorProductIso` is natural in `M`. -/
lemma tildeBimoduleTensorProductIso_naturality {M M' : DerivedCategory (ModuleCat.{u} R)}
    (f : M ⟶ M') :
    Functor.whiskerRight ((bimoduleTensor k R).flip.map f) (associatedSheaf R) ≫
        (tildeBimoduleTensorProductIso k R M').hom =
      (tildeBimoduleTensorProductIso k R M).hom ≫ Functor.whiskerLeft (productSheaf k R)
        ((productIntegralTransform k R).map ((associatedSheaf R).map f)) := by
  rw [tildeBimoduleTensorProductIso_hom, tildeBimoduleTensorProductIso_hom]
  exact whisker_naturality (tildeBimoduleTensorIso_naturality k R f)
    (affineIntegralTransformIso_naturality k R ((associatedSheaf R).map f))

/-! ### The diagonal -/

/-- The object $\mathbf R\Delta_*\mathcal O_X$ of the derived category of modules on `X ×_k X`, for
the diagonal $\Delta$ of `X = Spec R` over `k`. -/
def diagonalStructureSheaf :
    DerivedCategory (pullback (specMap k R) (specMap k R)).Modules :=
  (derivedPushforward (pullback.diagonal (specMap k R))).obj (structureSheafComplex R)

/-- The pullback of the direct image along `Spec R ⟶ Spec (R ⊗[k] R)` is the direct image along the
diagonal `X ⟶ X ×_k X`. -/
def productPullbackPushforwardIso : specDerivedPushforward (CommRingCat.ofHom μ) ⋙
    productPullback k R ≅ derivedPushforward (pullback.diagonal (specMap k R)) :=
  Functor.isoWhiskerRight (derivedPushforwardFactorIso
      (pullback.diagonal (specMap k R)) (productIsoSpec k R).hom
        (Spec.map (CommRingCat.ofHom μ)) (diagonal_productIsoSpec_hom k R)).symm
      (derivedPullback (productIsoSpec k R).hom) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedCounitIso (productIsoSpec k R).hom) ≪≫
    Functor.rightUnitor _

/-- The complex of sheaves on `X ×_k X` of the diagonal bimodule `R` is
$\mathbf R\Delta_*\mathcal O_X$. -/
def diagonalProductIso :
    (productSheaf k R).obj (diagonal k R) ≅ diagonalStructureSheaf k R :=
  (productPullback k R).mapIso (diagonalTildeIso k R) ≪≫
    (productPullbackPushforwardIso k R).app (structureSheafComplex R)

variable {k R}

/-- The morphism $\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[n]$ on `X ×_k X`
corresponding to a morphism `x : R ⟶ R⟦n⟧` of `D(R ⊗[k] R)`. -/
def productDiagonalMorphism {n : ℤ} (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) :
    diagonalStructureSheaf k R ⟶ (diagonalStructureSheaf k R)⟦n⟧ :=
  (diagonalProductIso k R).inv ≫ ShiftedHom.map x (productSheaf k R) ≫
    (diagonalProductIso k R).hom⟦n⟧'

/-- The identification of the integral transform of $\widetilde M$ with kernel
$\mathbf R\Delta_*\mathcal O_X$ with $\widetilde M$, which corresponds to
$R \otimes^{\mathbf L}_R M \cong M$. -/
def productIntegralTransformDiagonalIso (M : DerivedCategory (ModuleCat.{u} R)) :
    ((productIntegralTransform k R).obj ((associatedSheaf R).obj M)).obj
        (diagonalStructureSheaf k R) ≅ (associatedSheaf R).obj M :=
  ((productIntegralTransform k R).obj ((associatedSheaf R).obj M)).mapIso
      (diagonalProductIso k R).symm ≪≫
    (tildeBimoduleTensorProductIso k R M).symm.app (diagonal k R) ≪≫
      (associatedSheaf R).mapIso ((bimoduleTensorDiagonalIso k R).app M)

/-- Tensoring the morphism $\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[n]$ on
`X ×_k X` with $\mathbf L(\pi_2)^*\widetilde M$ and applying $\mathbf R(\pi_1)_*$ gives the morphism
$\widetilde M \to \widetilde M[n]$ associated to `M ⟶ M⟦n⟧`. -/
theorem productIntegralTransform_map_productDiagonalMorphism {n : ℤ}
    (x : diagonal k R ⟶ (diagonal k R)⟦n⟧) (M : DerivedCategory (ModuleCat.{u} R)) :
    (productIntegralTransformDiagonalIso M).inv ≫
        ShiftedHom.map (productDiagonalMorphism x)
          ((productIntegralTransform k R).obj ((associatedSheaf R).obj M)) ≫
        (productIntegralTransformDiagonalIso M).hom⟦n⟧' =
      ShiftedHom.map (diagonalOperator x M) (associatedSheaf R) := by
  exact (ShiftedHom.map_conj_of_iso x (tildeBimoduleTensorProductIso k R M)
    (diagonalProductIso k R) ((bimoduleTensorDiagonalIso k R).app M)).trans
      (congrArg (ShiftedHom.map · (associatedSheaf R)) (diagonalOperator_eq_shiftedHomMap x M).symm)

/-- Let $\xi \in \operatorname{Ext}^2_{R \otimes_k R}(R, R)$ and `M` in `D(R)`.  Through the
isomorphism `productIntegralTransformDiagonalIso`, the integral transform on `X ×_k X` carries the
morphism $\mathbf R\Delta_*\mathcal O_X \to \mathbf R\Delta_*\mathcal O_X[2]$ corresponding to
$\xi$ to the morphism $\widetilde M \to \widetilde M[2]$ corresponding to
$\xi \otimes^{\mathbf L}_R M$. -/
theorem productIntegralTransform_map_diagonalExt
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (productIntegralTransformDiagonalIso M).inv ≫
        ShiftedHom.map (productDiagonalMorphism (n := 2) ξ.hom)
          ((productIntegralTransform k R).obj ((associatedSheaf R).obj M)) ≫
        (productIntegralTransformDiagonalIso M).hom⟦(2 : ℤ)⟧' =
      ShiftedHom.map (diagonalExtOperator ξ M) (associatedSheaf R) := by
  rw [diagonalExtOperator_eq]
  exact productIntegralTransform_map_productDiagonalMorphism (n := 2) ξ.hom M

end DCAG.CompleteIntersection
