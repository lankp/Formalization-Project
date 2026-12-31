/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.CommutativeAlgebra.DirectSum.HomogeneousPolynomial
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.SymmetricAlgebraCommute
public import Preliminaries.DerivedCategories.Modules.ModuleCatAlgebra
public import Preliminaries.DerivedCategories.Shift.CommShiftTwo
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BimoduleTensorUnit

/-!
# The action of the self-extensions of the diagonal bimodule on the derived category

Let `k` be a commutative ring and `R` a commutative `k`-algebra.  A class
$\xi \in \operatorname{Ext}^2_{R \otimes_k R}(R, R)$ is a morphism `ξ : R ⟶ R⟦2⟧` in
`D(R ⊗[k] R)`, where `R` is the diagonal bimodule.  Tensoring it over the right action with an
object `M` of `D(R)` gives a morphism `ξ ⊗ᴸ_R M : M ⟶ M⟦2⟧`, natural in `M`
([Lan26l, Notation 4.1]).  This morphism is `diagonalExtOperator ξ M`, defined in
`TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalAction.Defs`.
These morphisms are central: they commute
with every morphism `M ⟶ N⟦n⟧` ([Lan26l, Lemma 4.2]).

## Main definitions

* `DCAG.CompleteIntersection.diagonalExtSMul`: the `R`-bilinear action
  $\xi \cdot u = u[2] \circ (\xi \otimes^{\mathbf L}_R M)$ on the groups `M ⟶ N⟦n⟧`.
* `DCAG.CompleteIntersection.instModuleSymmetricAlgebraExt`: the module structure
  of $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ over the symmetric algebra of
  $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$.

## Main results

* `DCAG.CompleteIntersection.diagonalExtOperator_comm`: for `u : M ⟶ N⟦n⟧`,
  $(\xi \otimes^{\mathbf L}_R N)[n] \circ u = u[2] \circ (\xi \otimes^{\mathbf L}_R M)$.
* `DCAG.CompleteIntersection.diagonalExtSMul_comm`: the actions of two classes commute.
* `DCAG.CompleteIntersection.gradedSMul_symmetricAlgebraExt`: the module over the symmetric
  algebra is graded, with the Ext module in degree two.
* `DCAG.CompleteIntersection.includeRight_smul_ext_diagonalModule`: the two actions of
  `R` on $\operatorname{Ext}^n_{R \otimes_k R}(R, R)$ agree.

## Implementation notes

$\operatorname{Ext}^n_{R \otimes_k R}(R, R)$ is Mathlib's
`CategoryTheory.Abelian.Ext (diagonalModule k R) (diagonalModule k R) n`.  When `R` is flat over
`k` this is the Hochschild cohomology of `R` over `k`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1,
  Lemma 4.2.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]

/-- The morphism `diagonalOperator x M` is the composite $M \cong R \otimes^{\mathbf L}_R M \to
R[n] \otimes^{\mathbf L}_R M \cong (R \otimes^{\mathbf L}_R M)[n] \cong M[n]$. -/
lemma diagonalOperator_eq {n : ℤ} (x : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    diagonalOperator x M = (bimoduleTensorDiagonalIso k R).inv.app M ≫
      ((bimoduleTensor k R).flip.obj M).map x ≫
        (((bimoduleTensor k R).flip.obj M).commShiftIso n).hom.app (diagonal k R) ≫
          ((bimoduleTensorDiagonalIso k R).hom.app M)⟦n⟧' :=
  (diagonalOperator_eq_unitShiftedHomAction x M).trans
    (Functor.unitShiftedHomAction_eq _ _ _ x M)

/-- The morphism `diagonalOperator x M` is the image of `x` under `- ⊗ᴸ_R M`, a morphism
$R \otimes^{\mathbf L}_R M \to (R \otimes^{\mathbf L}_R M)[n]$, conjugated by
$R \otimes^{\mathbf L}_R M \cong M$. -/
lemma diagonalOperator_eq_shiftedHomMap {n : ℤ} (x : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    diagonalOperator x M = ((bimoduleTensorDiagonalIso k R).app M).inv ≫
      ShiftedHom.map x ((bimoduleTensor k R).flip.obj M) ≫
        ((bimoduleTensorDiagonalIso k R).app M).hom⟦n⟧' := by
  simp only [diagonalOperator_eq, ShiftedHom.map, Category.assoc, Iso.app_inv, Iso.app_hom]

/-- For a morphism `x : R ⟶ R⟦n⟧` of the diagonal bimodule in the derived category, the morphisms
`x ⊗ᴸ_R M : M ⟶ M⟦n⟧` are natural in `M`. -/
@[reassoc]
lemma diagonalOperator_naturality {n : ℤ} (x : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    {M N : DerivedCategory (ModuleCat.{u} R)} (f : M ⟶ N) :
    f ≫ diagonalOperator x N = diagonalOperator x M ≫ f⟦n⟧' := by
  simp only [diagonalOperator_eq_unitShiftedHomAction]
  exact Functor.unitShiftedHomAction_naturality _ _ _ x f

/-- For `n` even, the morphism `x ⊗ᴸ_R (M⟦m⟧)` is the shift of `x ⊗ᴸ_R M`, up to the exchange
`M⟦n⟧⟦m⟧ ≅ M⟦m⟧⟦n⟧` of the two shifts. -/
lemma diagonalOperator_shift {n : ℤ} (hn : Even n) (x : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (M : DerivedCategory (ModuleCat.{u} R)) (m : ℤ) :
    diagonalOperator x (M⟦m⟧) =
      (diagonalOperator x M)⟦m⟧' ≫ (shiftFunctorComm _ n m).hom.app M := by
  simp only [diagonalOperator_eq_unitShiftedHomAction]
  exact Functor.unitShiftedHomAction_shift_of_even _ _ hn x M m

/-- For a class `ξ` in `Ext²` of the diagonal bimodule with itself, the morphisms
`ξ ⊗ᴸ_R M : M ⟶ M⟦2⟧` are natural in `M`. -/
@[reassoc]
lemma diagonalExtOperator_naturality
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    {M N : DerivedCategory (ModuleCat.{u} R)} (f : M ⟶ N) :
    f ≫ diagonalExtOperator ξ N = diagonalExtOperator ξ M ≫ f⟦(2 : ℤ)⟧' := by
  simp only [diagonalExtOperator_eq]
  exact diagonalOperator_naturality _ f

/-- For a class `ξ` in `Ext²` of the diagonal bimodule with itself, the morphism `ξ ⊗ᴸ_R M⟦m⟧` is
the shift by `m` of `ξ ⊗ᴸ_R M`, up to the isomorphism that exchanges the two shifts. -/
lemma diagonalExtOperator_shift (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M : DerivedCategory (ModuleCat.{u} R)) (m : ℤ) :
    diagonalExtOperator ξ (M⟦m⟧) =
      (diagonalExtOperator ξ M)⟦m⟧' ≫ (shiftFunctorComm _ 2 m).hom.app M := by
  simp only [diagonalExtOperator_eq]
  exact diagonalOperator_shift even_two _ M m

/-- **Lemma 4.2** (`lem:central`), first claim.  The operators $\xi \otimes^{\mathbf L}_R -$ are
central: for every `u : M ⟶ N⟦n⟧` in `D(R)`,
$(\xi \otimes^{\mathbf L}_R N)[n] \circ u = u[2] \circ (\xi \otimes^{\mathbf L}_R M)$.

Source statement: "Let $\xi\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$.  Choose $M,N\in D(R)$.
For every $u\colon M\to N[n]$,
$$(\xi\otimes_R^{\mathbf{L}}N)[n]\circ u=u[2]\circ(\xi\otimes_R^{\mathbf{L}}M).$$"

The two sides are morphisms to `N⟦2⟧⟦n⟧` and to `N⟦n⟧⟦2⟧`; they are compared by the canonical
isomorphism `shiftFunctorComm`, which carries no sign (the "$(-1)^{2n}=1$" of the source). -/
@[paper Lan26l "lem:central" "(first claim)"]
theorem diagonalExtOperator_comm (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    {M N : DerivedCategory (ModuleCat.{u} R)} (n : ℤ) (u : M ⟶ N⟦n⟧) :
    u ≫ (diagonalExtOperator ξ N)⟦n⟧' ≫ (shiftFunctorComm _ 2 n).hom.app N =
      diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' := by
  rw [← diagonalExtOperator_shift, diagonalExtOperator_naturality]

/-! ### Linearity

The category of `R ⊗[k] R`-modules is `R`-linear through the first inclusion `R → R ⊗[k] R`
(Mathlib's left algebra structure on a tensor product), and so are its derived category and its
`Ext` groups. -/

open ModuleCat.Algebra

/-- Restriction of scalars along the first inclusion `R → R ⊗[k] R` is `R`-linear. -/
instance instLinearRestrictScalarsIncludeLeft :
    (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
        (B := R)).toRingHom).Linear R where
  map_smul g r := by
    ext m
    rfl

/-- The derived tensor product over `R ⊗[k] R` is `R`-linear in the first variable. -/
instance instLinearFlipObjCanonicalDerivedTensorProductFunctorIncludeLeft
    (Y : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    ((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).flip.obj
      Y).Linear R where
  map_smul f r := by
    rw [DerivedCategory.smul_eq_algebraMap_smul, Functor.map_smul,
      ← DerivedCategory.smul_eq_algebraMap_smul]

/-- The functor `P ↦ P ⊗ᴸ_R M` is additive. -/
instance instAdditiveFlipObjBimoduleTensor (M : DerivedCategory (ModuleCat.{u} R)) :
    ((bimoduleTensor k R).flip.obj M).Additive :=
  inferInstanceAs
    (((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).flip.obj
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom).functor.obj
            M) ⋙
      (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
          (B := R)).toRingHom).mapDerivedCategory).Additive)

/-- The functor `P ↦ P ⊗ᴸ_R M` is `R`-linear, for the action of `R` on bimodules through the
first inclusion. -/
instance instLinearFlipObjBimoduleTensor (M : DerivedCategory (ModuleCat.{u} R)) :
    ((bimoduleTensor k R).flip.obj M).Linear R :=
  inferInstanceAs
    (((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).flip.obj
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom).functor.obj
            M) ⋙
      (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
          (B := R)).toRingHom).mapDerivedCategory).Linear R)

/-- The kernel of the multiplication `R ⊗[k] R → R` annihilates
$\operatorname{Ext}^n_{R \otimes_k R}(R, R)$: an element of the kernel acts through its
multiplication on the target, which is zero on the diagonal bimodule. -/
lemma smul_ext_diagonalModule_eq_zero {n : ℕ} (e : R ⊗[k] R)
    (he : Algebra.TensorProduct.lmul' k (S := R) e = 0)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n) : e • ξ = 0 := by
  have h : e • 𝟙 (diagonalModule k R) = 0 := by
    refine ModuleCat.hom_ext (LinearMap.ext fun m ↦ (diagonalModuleEquiv k R).injective ?_)
    refine (diagonalModuleEquiv_smul e m).trans ?_
    rw [he, zero_mul]
    exact (map_zero _).symm
  rw [Abelian.Ext.smul_eq_comp_mk₀, h, Abelian.Ext.mk₀_zero, Abelian.Ext.comp_zero]

/-- The action of $R$ on $\operatorname{Ext}^n_{R \otimes_k R}(R, R)$ is that of the first factor of
$R \otimes_k R$. -/
lemma algebraMap_smul_ext {n : ℕ} (r : R)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n) :
    algebraMap R (R ⊗[k] R) r • ξ = r • ξ := by
  ext
  rw [Abelian.Ext.smul_hom, Abelian.Ext.smul_hom, DerivedCategory.smul_eq_algebraMap_smul r]

/-- The two actions of `R` on $\operatorname{Ext}^n_{R \otimes_k R}(R, R)$, through the two
inclusions `R → R ⊗[k] R`, agree. -/
lemma includeRight_smul_ext_diagonalModule {n : ℕ} (r : R)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n) :
    (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R) r) • ξ = r • ξ := by
  have h₂ := smul_ext_diagonalModule_eq_zero
    (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R) r -
      algebraMap R (R ⊗[k] R) r) (by simp [Algebra.TensorProduct.algebraMap_apply]) ξ
  rw [← algebraMap_smul_ext, ← sub_eq_zero, ← sub_smul, h₂]

variable (k) in
/-- The element $r \otimes r$ acts on $\operatorname{Ext}^n_{R \otimes_k R}(R, R)$ as $r^2$, because
the kernel of $R \otimes_k R \to R$ annihilates it. -/
theorem tmul_self_smul_ext {n : ℕ} (r : R)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) n) :
    (r ⊗ₜ[k] r : R ⊗[k] R) • ξ = r ^ 2 • ξ := by
  have h := smul_ext_diagonalModule_eq_zero (k := k) (r ⊗ₜ[k] r - algebraMap R (R ⊗[k] R) (r ^ 2))
    (by simp [Algebra.TensorProduct.algebraMap_apply, sq]) ξ
  rw [sub_smul, sub_eq_zero] at h
  rw [h, algebraMap_smul_ext]

/-- The morphism `x ⊗ᴸ_R M : M ⟶ M⟦n⟧` is additive in the morphism `x : R ⟶ R⟦n⟧` of the diagonal
bimodule. -/
lemma diagonalOperator_add {n : ℤ} (x y : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    diagonalOperator (x + y) M = diagonalOperator x M + diagonalOperator y M := by
  simp only [diagonalOperator_eq_unitShiftedHomAction]
  exact Functor.unitShiftedHomAction_add _ _ _ x y M

/-- The morphism `x ⊗ᴸ_R M : M ⟶ M⟦n⟧` is `R`-homogeneous in the morphism `x : R ⟶ R⟦n⟧` of the
diagonal bimodule: `(r • x) ⊗ᴸ_R M = r • (x ⊗ᴸ_R M)`. -/
lemma diagonalOperator_smul {n : ℤ} (r : R) (x : diagonal k R ⟶ (diagonal k R)⟦n⟧)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    diagonalOperator (r • x) M = r • diagonalOperator x M := by
  simp only [diagonalOperator_eq_unitShiftedHomAction]
  exact Functor.unitShiftedHomAction_smul _ _ _ r x M

/-- The morphism `ξ ⊗ᴸ_R M : M ⟶ M⟦2⟧` is additive in the class `ξ` in `Ext²` of the diagonal
bimodule with itself. -/
lemma diagonalExtOperator_add (ξ ζ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    diagonalExtOperator (ξ + ζ) M = diagonalExtOperator ξ M + diagonalExtOperator ζ M := by
  simp only [diagonalExtOperator_eq, Abelian.Ext.add_hom]
  exact diagonalOperator_add _ _ M

/-- The morphism `ξ ⊗ᴸ_R M : M ⟶ M⟦2⟧` is `R`-homogeneous in the class `ξ` in `Ext²` of the diagonal
bimodule with itself: `(r • ξ) ⊗ᴸ_R M = r • (ξ ⊗ᴸ_R M)`. -/
lemma diagonalExtOperator_smul (r : R)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    diagonalExtOperator (r • ξ) M = r • diagonalExtOperator ξ M := by
  simp only [diagonalExtOperator_eq, Abelian.Ext.smul_hom]
  exact diagonalOperator_smul r _ M

/-- The action of $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ on the groups
$\operatorname{Ext}^n_R(M, N)$: the `R`-bilinear map sending `ξ` and `u : M ⟶ N⟦n⟧` to
$\xi \cdot u = u[2] \circ (\xi \otimes^{\mathbf L}_R M)$ in `M ⟶ N⟦n + 2⟧`. -/
def diagonalExtSMul (M N : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2 →ₗ[R]
      (M ⟶ N⟦n⟧) →ₗ[R] (M ⟶ N⟦n + 2⟧) :=
  LinearMap.mk₂ R
    (fun ξ u ↦ diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' ≫
      (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app N)
    (fun ξ ζ u ↦ by simp [diagonalExtOperator_add])
    (fun r ξ u ↦ by simp [diagonalExtOperator_smul])
    (fun ξ u v ↦ by simp)
    (fun r ξ u ↦ by simp)

/-- A class `ξ` in `Ext²` of the diagonal bimodule with itself acts on `u : M ⟶ N⟦n⟧` by composing
`ξ ⊗ᴸ_R M : M ⟶ M⟦2⟧` with `u⟦2⟧`, which gives a morphism `M ⟶ N⟦n + 2⟧`. -/
lemma diagonalExtSMul_apply (M N : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) (u : M ⟶ N⟦n⟧) :
    diagonalExtSMul M N n ξ u = diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' ≫
      (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app N :=
  rfl

/-- The operators $\xi \otimes^{\mathbf L}_R M$ and $\zeta \otimes^{\mathbf L}_R M$ commute. -/
lemma diagonalExtOperator_comp_comm
    (ξ ζ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M : DerivedCategory (ModuleCat.{u} R)) :
    diagonalExtOperator ξ M ≫ (diagonalExtOperator ζ M)⟦(2 : ℤ)⟧' =
      diagonalExtOperator ζ M ≫ (diagonalExtOperator ξ M)⟦(2 : ℤ)⟧' := by
  have h := diagonalExtOperator_comm ξ 2 (diagonalExtOperator ζ M)
  rw [shiftFunctorComm_eq_refl, Iso.refl_hom, NatTrans.id_app] at h
  exact h.symm.trans (congrArg (diagonalExtOperator ζ M ≫ ·) (Category.comp_id _))

/-- The actions of two classes of $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ on
$\bigoplus_n \operatorname{Ext}^n_R(M, N)$ commute. -/
lemma diagonalExtSMul_comm (M N : DerivedCategory (ModuleCat.{u} R)) (n : ℤ)
    (ξ ζ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) (u : M ⟶ N⟦n⟧) :
    diagonalExtSMul M N (n + 2) ξ (diagonalExtSMul M N n ζ u) =
      diagonalExtSMul M N (n + 2) ζ (diagonalExtSMul M N n ξ u) := by
  simp only [diagonalExtSMul_apply, Functor.map_comp, Category.assoc]
  rw [reassoc_of% diagonalExtOperator_comp_comm ξ ζ M]

/-! ### The graded module over the symmetric algebra -/

/-- The endomorphism of degree two of the graded `R`-module
$\bigoplus_{n \in \mathbb Z} \operatorname{Ext}^n_R(M, N)$ given by a class of
$\operatorname{Ext}^2_{R \otimes_k R}(R, R)$, as an `R`-linear map in the class. -/
def diagonalExtEnd (M N : DerivedCategory (ModuleCat.{u} R)) :
    Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2 →ₗ[R]
      Module.End R (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) where
  toFun ξ := DirectSum.homogeneousEnd 2 fun n ↦ diagonalExtSMul M N n ξ
  map_add' ξ ζ := DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by simp
  map_smul' r ξ := DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ by simp

/-- The endomorphism `diagonalExtEnd M N ξ` of the direct sum of the groups `Hom(M, N⟦n⟧)` is
homogeneous of degree two, with the action of `ξ` on `Hom(M, N⟦n⟧)` as its component of degree
`n`. -/
lemma diagonalExtEnd_apply (M N : DerivedCategory (ModuleCat.{u} R))
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) :
    diagonalExtEnd M N ξ = DirectSum.homogeneousEnd 2 fun n ↦ diagonalExtSMul M N n ξ :=
  rfl

/-- The endomorphisms of the direct sum of the groups `Hom(M, N⟦n⟧)` given by two classes in `Ext²`
of the diagonal bimodule with itself commute. -/
lemma commute_diagonalExtEnd (M N : DerivedCategory (ModuleCat.{u} R))
    (ξ ζ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) :
    Commute (diagonalExtEnd M N ξ) (diagonalExtEnd M N ζ) :=
  DirectSum.commute_homogeneousEnd 2 2 _ _ fun n u ↦
    congrArg (DirectSum.of _ _) (diagonalExtSMul_comm M N n ξ ζ u)

/-- The action of the symmetric algebra of $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ on
$\bigoplus_{n \in \mathbb Z} \operatorname{Ext}^n_R(M, N)$ for which `ξ` acts by
$u \mapsto \xi \cdot u = u[2] \circ (\xi \otimes^{\mathbf L}_R M)$: the extension, by the universal
property of the symmetric algebra (`SymmetricAlgebra.moduleOfCommute`), of the `R`-linear map
`diagonalExtEnd` to the endomorphisms of degree two, whose values commute
(`commute_diagonalExtEnd`). -/
instance instModuleSymmetricAlgebraExt (M N : DerivedCategory (ModuleCat.{u} R)) :
    Module (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2))
      (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) :=
  SymmetricAlgebra.moduleOfCommute (diagonalExtEnd M N) (commute_diagonalExtEnd M N)

/-- The generator `ξ` of the symmetric algebra sends `u` of degree `n` to `ξ · u` of degree
`n + 2`. -/
theorem ι_smul_of_diagonalExt (M N : DerivedCategory (ModuleCat.{u} R))
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) (n : ℤ) (u : M ⟶ N⟦n⟧) :
    SymmetricAlgebra.ι R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) ξ •
        DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u =
      DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2) (diagonalExtSMul M N n ξ u) :=
  SymmetricAlgebra.moduleOfCommute_ι_smul_of 2 (diagonalExtEnd M N) (commute_diagonalExtEnd M N)
    (fun ξ n ↦ diagonalExtSMul M N n ξ) (fun _ ↦ rfl) ξ n u

/-- The endomorphism `diagonalExtEnd M N ξ` sends `u : M ⟶ N⟦n⟧`, placed in degree `n`, to the
morphism `ξ • u : M ⟶ N⟦n + 2⟧`, placed in degree `n + 2`. -/
lemma diagonalExtEnd_of (M N : DerivedCategory (ModuleCat.{u} R))
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) (n : ℤ) (u : M ⟶ N⟦n⟧) :
    diagonalExtEnd M N ξ (DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u) =
      DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2) (diagonalExtSMul M N n ξ u) :=
  DirectSum.homogeneousEnd_of 2 (fun n ↦ diagonalExtSMul M N n ξ) n u

/-- **Lemma 4.2** (`lem:central`), second claim.  The graded `R`-module
$\bigoplus_{n \in \mathbb Z} \operatorname{Ext}^n_R(M, N)$ is a graded module over the symmetric
algebra $\operatorname{Sym}_R(\operatorname{Ext}^2_{R \otimes_k R}(R, R))$, with the Ext module
in degree two: an element of degree `e` of the symmetric algebra sends $\operatorname{Ext}^n$ to
$\operatorname{Ext}^{e + n}$.  The module structure is `instModuleSymmetricAlgebraExt`: the
generator `ξ` acts by $u \mapsto \xi \cdot u = u[2] \circ (\xi \otimes^{\mathbf L}_R M)$
(`ι_smul_of_diagonalExt`).

Source statement: "Let $\xi\in\operatorname{Ext}^2_{R\otimes_k R}(R,R)$. Choose $M,N\in D(R)$. [...]
Consequently, $\oplus_{n\in\mathbb{Z}}\operatorname{Ext}^n_R(M,N)$ is a graded module over the
symmetric algebra $\operatorname{Sym}_R(\operatorname{Ext}^2_{R\otimes_k R}(R,R))$ where the Ext
module inside the symmetric algebra is placed in degree two." -/
@[paper Lan26l "lem:central" "(graded module)"]
theorem gradedSMul_symmetricAlgebraExt (M N : DerivedCategory (ModuleCat.{u} R)) :
    SetLike.GradedSMul (SymmetricAlgebra.homogeneousSubmodule R
        (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) 2)
      (fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n)) :=
  SymmetricAlgebra.gradedSMul_moduleOfCommute (diagonalExtEnd M N) (commute_diagonalExtEnd M N)
    fun ξ n u ↦ ⟨_, diagonalExtEnd_of M N ξ n u⟩

/-- **Lemma 4.2** (`lem:central`), the uniqueness of the action.  A module structure over the
symmetric algebra $\operatorname{Sym}_R(\operatorname{Ext}^2_{R \otimes_k R}(R, R))$ on
$\bigoplus_{n \in \mathbb Z} \operatorname{Ext}^n_R(M, N)$ which extends that over `R`, and for
which each generator `ξ` sends `u` of degree `n` to $\xi \cdot u$ of degree `n + 2`, is
`instModuleSymmetricAlgebraExt`.

Source statement (last sentence of the proof): "By the universal property of the symmetric algebra,
it extends uniquely to the claimed graded action of
$\operatorname{Sym}_R(\operatorname{Ext}^2_{R\otimes_k R}(R,R))$." -/
@[paper Lan26l "lem:central" "(uniqueness of the action)"]
theorem eq_instModuleSymmetricAlgebraExt (M N : DerivedCategory (ModuleCat.{u} R))
    (m : Module (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2))
      (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)))
    (hm : @IsScalarTower R (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R)
      (diagonalModule k R) 2)) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) _ m.toSMul _)
    (h : ∀ (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) (n : ℤ) (u : M ⟶ N⟦n⟧),
      m.smul (SymmetricAlgebra.ι R _ ξ) (DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u) =
        DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2) (diagonalExtSMul M N n ξ u)) :
    m = instModuleSymmetricAlgebraExt M N := by
  refine @SymmetricAlgebra.eq_moduleOfCommute _ _ _ _ _ _ _ _ _ (commute_diagonalExtEnd M N) m hm
    fun ξ v ↦ ?_
  induction v using DirectSum.induction_on with
  | zero => exact (@smul_zero _ _ _ m.toDistribSMul.toSMulZeroClass _).trans (map_zero _).symm
  | of n u => exact (h ξ n u).trans (diagonalExtEnd_of M N ξ n u).symm
  | add v w hv hw =>
    exact (@smul_add _ _ _ m.toDistribSMul _ v w).trans
      ((congrArg₂ _ hv hw).trans (map_add _ v w).symm)

/-! ### The graded module structure over the polynomial ring -/

/-- For classes `χ i` in $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$, the module structure over the
polynomial ring `R[t_i]` on $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ for which `t_i` acts by
$u \mapsto u[2] \circ (\chi_i \otimes^{\mathbf L}_R M)$.  Reducible, as
`MvPolynomial.moduleOfCommute`: it is a non-instance used as a local instance. -/
abbrev extModuleOfClasses {ι : Type*}
    (χ : ι → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M N : DerivedCategory (ModuleCat.{u} R)) :
    Module (MvPolynomial ι R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) :=
  MvPolynomial.moduleOfCommute (fun i ↦ diagonalExtEnd M N (χ i))
    fun i j ↦ commute_diagonalExtEnd M N (χ i) (χ j)

/-- For classes `χ i` in $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$,
$\bigoplus_n \operatorname{Ext}^n_R(M, N)$ is a graded module over the polynomial ring `R[t_i]`
whose variables have degree two. -/
theorem gradedSMul_extModuleOfClasses {ι : Type*}
    (χ : ι → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    (M N : DerivedCategory (ModuleCat.{u} R)) :
    letI := extModuleOfClasses χ M N
    SetLike.GradedSMul
      (fun e : ℤ ↦ MvPolynomial.weightedHomogeneousSubmodule R (fun _ : ι ↦ (2 : ℤ)) e)
      (fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n)) :=
  DirectSum.gradedSMul_moduleOfCommute _ _ fun i n u ↦ ⟨_, diagonalExtEnd_of M N (χ i) n u⟩

end DCAG.CompleteIntersection
