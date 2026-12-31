/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.MoreOnAlgebra.Tor.DerivedRestrictScalarsComp
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeSelfTensor

/-!
# The symmetry of the base change of the diagonal bimodule

Let `k` be a commutative ring and `A → R` a surjection of commutative `k`-algebras, given as an
extension `P : Algebra.Extension k R` with `A = P.Ring` projective over `k`.  The object
$\mathcal T_{R/A} = (R \otimes_k R) \otimes^{\mathbf L}_{A \otimes_k A} A$ of `D(R ⊗[k] R)` is
invariant under the exchange of the two factors, because the diagonal bimodule `A` is.  Hence the
object of `D(R)` underlying $\mathcal T_{R/A}$ is $R \otimes^{\mathbf L}_A R$ for the action of `R`
through either factor.

## Main definitions

* `DCAG.CompleteIntersection.diagonalBaseChangeSwapIso`: the symmetry of
  $\mathcal T_{R/A}$.
* `DCAG.CompleteIntersection.diagonalBaseChangeRestrictRightIso`: the isomorphism of
  $\mathcal T_{R/A}$ with $R \otimes^{\mathbf L}_A R$ in `D(R)` for the second action.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat CochainComplex.DerivedExtensionScalars RingTheory.TorIndependence

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

section Swap

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- The exchange of the two factors of `R ⊗[k] R`, as a homomorphism of rings. -/
def swapHom : R ⊗[k] R →+* R ⊗[k] R :=
  (Algebra.TensorProduct.comm k R R).toAlgHom.toRingHom

/-- The exchange of the two factors of `R ⊗[k] R` sends `r ⊗ s` to `s ⊗ r`. -/
@[simp]
lemma swapHom_tmul (r s : R) : swapHom k R (r ⊗ₜ[k] s) = s ⊗ₜ[k] r :=
  rfl

/-- The exchange of the two factors of `R ⊗[k] R` is bijective. -/
lemma swapHom_bijective : Function.Bijective (swapHom k R) :=
  (Algebra.TensorProduct.comm k R R).bijective

/-- The multiplication `R ⊗[k] R → R` is invariant under the exchange of the two factors. -/
lemma lmul'_comp_swapHom :
    (Algebra.TensorProduct.lmul' k (S := R)).toRingHom =
      (Algebra.TensorProduct.lmul' k (S := R)).toRingHom.comp (swapHom k R) := by
  refine RingHom.ext fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul a b => exact mul_comm a b
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- The diagonal bimodule `R` is invariant under the exchange of the two factors. -/
def restrictSwapDiagonalModuleIso :
    (restrictScalars.{u, u, u} (swapHom k R)).obj (diagonalModule k R) ≅ diagonalModule k R :=
  (restrictScalarsComp'App (swapHom k R) (Algebra.TensorProduct.lmul' k (S := R)).toRingHom
    (Algebra.TensorProduct.lmul' k (S := R)).toRingHom (lmul'_comp_swapHom k R)
      (ModuleCat.of R R)).symm

/-- Restriction of scalars along the exchange of the two factors preserves projective modules. -/
instance instPreservesProjectiveObjectsRestrictSwap :
    (restrictScalars.{u, u, u} (swapHom k R)).PreservesProjectiveObjects :=
  let e : (R ⊗[k] R) ≃ₗ[R ⊗[k] R]
      (restrictScalars.{u, u, u} (swapHom k R)).obj (ModuleCat.of (R ⊗[k] R) (R ⊗[k] R)) :=
    AddEquiv.toLinearEquiv
      (M₂ := (restrictScalars.{u, u, u} (swapHom k R)).obj
        (ModuleCat.of (R ⊗[k] R) (R ⊗[k] R)))
      (Algebra.TensorProduct.comm k R R).toAddEquiv fun a x ↦ map_mul (swapHom k R) a x
  have := Module.Projective.of_equiv e
  preservesProjectiveObjects_restrictScalars _

end Swap

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- For a presentation `A → R` of `k`-algebras, the square formed by `A ⊗[k] A → R ⊗[k] R`, twice,
and by the exchanges of the factors of the two tensor squares is a pushout of commutative rings. -/
lemma isPushout_swapHom :
    IsPushout (CommRingCat.ofHom (swapHom k P.Ring)) (CommRingCat.ofHom (extensionTensorMap P))
      (CommRingCat.ofHom (extensionTensorMap P)) (CommRingCat.ofHom (swapHom k R)) :=
  have h (B : Type u) [CommRing B] [Algebra k B] : IsIso (CommRingCat.ofHom (swapHom k B)) :=
    (ConcreteCategory.isIso_iff_bijective _).2 (swapHom_bijective k B)
  have := h P.Ring
  have := h R
  .of_horiz_isIso ⟨CommRingCat.hom_ext (RingHom.ext fun x ↦ by
    induction x using TensorProduct.inductionOn with
    | tmul a b => simp
    | add x y hx hy => rw [map_add, map_add, hx, hy])⟩

/-- A resolution of a bimodule isomorphic to the diagonal bimodule `A` by projective
`A ⊗[k] A`-modules, tensored with `R ⊗[k] R`, computes $\mathcal T_{R/A}$. -/
def diagonalBaseChangeIsoOfResolution {M : ModuleCat.{u} (P.Ring ⊗[k] P.Ring)}
    (N : ProjectiveResolution M) (e : M ≅ diagonalModule k P.Ring) :
    diagonalBaseChange P ≅ DerivedCategory.Q.obj
      ((((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
        N.complex).extend ComplexShape.embeddingDownNat) :=
  (totalDerivedExtensionScalars.{u, u, u} (extensionTensorMap P)).functor.mapIso
      (projectiveResolutionIsoSingle N ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso e).symm ≪≫
    derivedExtensionComparisonIso (extensionTensorMap P)
      (N.complex.extend ComplexShape.embeddingDownNat) ≪≫
    DerivedCategory.Q.mapIso (HomologicalComplex.mapHomologicalComplexExtendIso
      (extendScalars.{u, u, u} (extensionTensorMap P)) N.complex ComplexShape.embeddingDownNat).symm

variable [Module.Projective k P.Ring]

/-- The tensored bar complex computing $\mathcal T_{R/A}$, with the two actions of `R` exchanged, is
the bar resolution of `A` with the two actions of `A` exchanged, tensored with `R ⊗[k] R`. -/
def restrictSwapBarComplexIso :
    ((restrictScalars.{u, u, u} (swapHom k R)).mapHomologicalComplex _).obj
        (((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
          (diagonalBarResolution k P.Ring).complex) ≅
      ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex _).obj
        ((restrictScalars.{u, u, u} (swapHom k P.Ring)).mapProjectiveResolution
          (diagonalBarResolution k P.Ring)).complex :=
  ((NatIso.mapHomologicalComplex (extendScalarsBaseChangeIso (swapHom k P.Ring)
    (extensionTensorMap P) (extensionTensorMap P) (swapHom k R) (isPushout_swapHom P))
      (ComplexShape.down ℕ)).app (diagonalBarResolution k P.Ring).complex).symm

/-- The symmetry of $\mathcal T_{R/A}$: it is isomorphic to itself with the two actions of `R`
exchanged. -/
def diagonalBaseChangeSwapIso :
    (restrictScalars.{u, u, u} (swapHom k R)).mapDerivedCategory.obj (diagonalBaseChange P) ≅
      diagonalBaseChange P :=
  let G := restrictScalars.{u, u, u} (swapHom k R)
  let e := ComplexShape.embeddingDownNat
  G.mapDerivedCategory.mapIso (diagonalBaseChangeIsoExtend P) ≪≫
    G.mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.mapHomologicalComplexExtendIso G _ e).symm ≪≫
      (e.extendFunctor _).mapIso (restrictSwapBarComplexIso P)) ≪≫
    (diagonalBaseChangeIsoOfResolution P
      ((restrictScalars.{u, u, u} (swapHom k P.Ring)).mapProjectiveResolution
        (diagonalBarResolution k P.Ring)) (restrictSwapDiagonalModuleIso k P.Ring)).symm

variable [Module.Projective k R]

/-- **Remark 4.3** (`rmk:bar_notation`), the derived tensor product of `R` with itself, for the
second action: the object of `D(R)` underlying $\mathcal T_{R/A}$, with `R` acting through the
second factor, is $R \otimes^{\mathbf L}_A R$, the derived extension of scalars along `A → R` of the
`A`-module `R`.  For the first factor this is `diagonalBaseChangeRestrictIso`, from which it follows
by the symmetry of $\mathcal T_{R/A}$.

Source statement: "The use of the two-sided bar resolution allows us to retain the two $R$-actions
arising from the two tensor factors.  In particular, $R\otimes_A^{\mathbf{L}}R$ is realized in
$D(R\otimes_k R)$ by this complex". -/
@[paper Lan26l "rmk:bar_notation" "(derived self-tensor product, second action)"]
def diagonalBaseChangeRestrictRightIso :
    (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeRight
      (R := k) (A := R) (B := R)).toRingHom).mapDerivedCategory.obj (diagonalBaseChange P) ≅
      (totalDerivedExtensionScalars.{u, u, u} (algebraMap P.Ring R)).functor.obj
        ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of P.Ring R)) :=
  ((derivedRestrictScalarsCompIso
      (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R) (swapHom k R)).app
        (diagonalBaseChange P)).symm ≪≫
    (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeftRingHom :
      R →+* R ⊗[k] R)).mapDerivedCategory.mapIso (diagonalBaseChangeSwapIso P) ≪≫
    diagonalBaseChangeRestrictIso P

end DCAG.CompleteIntersection
