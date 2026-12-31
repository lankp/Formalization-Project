/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalConnectingHom.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalAction.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChange.Defs
import Preliminaries.DerivedCategories.Functors.ExactFunctorChainComplex.Defs
import Preliminaries.DerivedCategories.Functors.TwoStepTriangle.Defs
import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import Preliminaries.MoreOnAlgebra.Perfect.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.BarResolutionTwoActions
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalSplitting
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalTorNaturality
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalTorSequence
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalTriangleCharacterization
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangePrincipal
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBaseChangeTorAction
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalResolutionDualNumbers
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.FiniteGeneration

/-!
# The solution of the second-tier comparator for [Lan26l]

Each statement of `preprints/Spaces/Lan26l.lean`, proved from the library's tagged theorems: the
solution module of `comparator/Spaces/Lan26l.json`.
-/

namespace Lan26l

section

open CategoryTheory DCAG.CompleteIntersection
open ModuleCat.Algebra
open scoped TensorProduct

universe u

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Lemma 4.2**, first claim, by `diagonalExtOperator_comm`. -/
theorem lem_central_commutation {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2)
    {M N : DerivedCategory (ModuleCat.{u} R)} (n : ℤ) (u : M ⟶ N⟦n⟧) :
    u ≫ (diagonalExtOperator ξ N)⟦n⟧' ≫ (shiftFunctorComm _ 2 n).hom.app N =
      diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' :=
  diagonalExtOperator_comm ξ n u

/-- **Lemma 4.2**, second claim, by `gradedSMul_symmetricAlgebraExt` and
`eq_instModuleSymmetricAlgebraExt`. -/
theorem lem_central_graded_module {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (M N : DerivedCategory (ModuleCat.{u} R)) :
    ∃! _ : Module (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2))
        (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)),
      IsScalarTower R (SymmetricAlgebra R (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2))
        (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) ∧
      (∀ (ξ : Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) (n : ℤ) (u : M ⟶ N⟦n⟧),
        SymmetricAlgebra.ι R _ ξ • DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u =
          DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2) (diagonalExtOperator ξ M ≫ u⟦(2 : ℤ)⟧' ≫
            (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app N)) ∧
      SetLike.GradedSMul (SymmetricAlgebra.homogeneousSubmodule R
          (Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2) 2)
        fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n) :=
  ⟨instModuleSymmetricAlgebraExt M N, ⟨SymmetricAlgebra.isScalarTower_moduleOfCommute _ _,
    fun ξ n u ↦ ι_smul_of_diagonalExt M N ξ n u, gradedSMul_symmetricAlgebraExt M N⟩,
    fun m hm ↦ eq_instModuleSymmetricAlgebraExt M N m hm.1 hm.2.1⟩

section Remark

open Pretriangulated DerivedCategory MonoidalCategory Polynomial

open DerivedCategory.TStructure (t)

open ModuleCat (extendScalars restrictScalars extendRestrictScalarsAdj)

open scoped TensorProduct

-- the instances that the challenge and its solution must choose in the same way
attribute [local instance 10000] Module.Projective.of_free PiTensorProduct.instAddCommGroup
  ModuleCat.additive_extendScalars Functor.preservesZeroMorphisms_of_additive

/-- **Remark 4.3**, by `exists_barComplex_conormalTruncationTriangle`. -/
theorem rmk_bar_notation_truncation_triangle {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) :
    ∃ (K : ChainComplex (ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) ℕ)
      (e : ∀ n, K.X n ≃+ ⨂[k]^(n + 2) P.Ring)
      (π : K ⟶ (ChainComplex.single₀ _).obj (diagonalModule k P.Ring)),
      (∀ (n : ℕ) (a b x y : P.Ring) (v : Fin n → P.Ring),
        (a ⊗ₜ[k] b) • (e n).symm (PiTensorProduct.tprod k
            (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)) =
          (e n).symm (PiTensorProduct.tprod k
            (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → P.Ring) :
              Fin (n + 2) → P.Ring))) ∧
      (∀ (n : ℕ) (v : Fin (n + 3) → P.Ring),
        e n (K.d (n + 1) n ((e (n + 1)).symm (PiTensorProduct.tprod k v))) =
          ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            PiTensorProduct.tprod k (Fin.contractNth j.castSucc (· * ·) v)) ∧
      (∀ a b : P.Ring, (π.f 0 ((e 0).symm (PiTensorProduct.tprod k ![a, b])) : P.Ring) = a * b) ∧
      QuasiIso π ∧ (∀ n, Module.Free (P.Ring ⊗[k] P.Ring) (K.X n)) ∧
      let L := ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      (∃ f : ∀ n, L.X n ≃+ (R ⊗[k] ⨂[k]^n P.Ring) ⊗[k] R,
        (∀ (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring),
          f n ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app (K.X n)
              ((e n).symm (PiTensorProduct.tprod k
                (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
            (algebraMap P.Ring R x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y) ∧
        ∀ (n : ℕ) (b c x y : R) (w : ⨂[k]^n P.Ring),
          (b ⊗ₜ[k] c) • (f n).symm ((x ⊗ₜ[k] w) ⊗ₜ[k] y) =
            (f n).symm (((b * x) ⊗ₜ[k] w) ⊗ₜ[k] (c * y))) ∧
      ∃ (β : diagonalBaseChange P ≅ Q.obj (L.extend ComplexShape.embeddingDownNat))
        (p : (conormalBimodule P)⟦(1 : ℤ)⟧ ⟶ diagonalBaseChangeTruncGE P)
        (q : diagonalBaseChangeTruncGE P ⟶ DCAG.CompleteIntersection.diagonal k R),
        Triangle.mk p q (conormalConnectingHom P ≫ (shiftFunctorAdd'
          (DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) (1 : ℤ) 1 2 one_add_one_eq_two).hom.app _) ∈
            distTriang _ ∧
        (∀ c : L.cycles 0,
          L.iCycles 0 c = (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app
            (K.X 0) ((e 0).symm (PiTensorProduct.tprod k ![1, 1])) →
          ((singleFunctorCompHomologyFunctorIso _ 0).hom.app (diagonalModule k R)
            ((homologyFunctor _ 0).map (β.inv ≫ (t.truncGEπ (-1)).app _ ≫ q)
              ((homologyExtendIso L 0).inv (L.homologyπ 0 c))) : R) = (1 : R)) ∧
        ∀ (i : P.ker) (c : L.cycles 1),
          L.iCycles 1 c = (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app
            (K.X 1) ((e 1).symm (PiTensorProduct.tprod k ![1, i, 1])) →
          (homologyFunctor _ (-1)).map (β.inv ≫ (t.truncGEπ (-1)).app _)
              ((homologyExtendIso L 1).inv (L.homologyπ 1 c)) =
            (homologyFunctor _ (-1)).map p ((homologyShiftSingleIso ((restrictScalars.{u, u, u}
              (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
                (ModuleCat.of R P.Cotangent))).inv (Algebra.Extension.Cotangent.mk i)) := by
  obtain ⟨K, e, π, h₁, h₂, h₃, h₄, h₅, h₆⟩ := exists_barComplex_conormalTruncationTriangle P
  exact ⟨K, e, π, h₁, h₂, h₃, h₄, h₅ inferInstance, h₆⟩

section TwoActions

variable {k R : Type u} [Field k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

set_option quotPrecheck false in
/-- The second inclusion `A → A ⊗[k] A`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := P.Ring)).toRingHom

set_option quotPrecheck false in
/-- The first inclusion `A → A ⊗[k] R`. -/
local notation "j₁" => (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)

set_option quotPrecheck false in
/-- The second inclusion `R → A ⊗[k] R`. -/
local notation "j₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The first inclusion `R → R ⊗[k] R`. -/
local notation "i₁" => (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[k] R)

set_option quotPrecheck false in
/-- The second inclusion `R → R ⊗[k] R`. -/
local notation "i₂" => (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom

set_option quotPrecheck false in
/-- The homomorphism `A ⊗[k] A → A ⊗[k] R` induced by `A → R` on the second factor. -/
local notation "ρ" => (Algebra.TensorProduct.map (AlgHom.id k P.Ring)
  (IsScalarTower.toAlgHom k P.Ring R)).toRingHom

set_option quotPrecheck false in
/-- The homomorphism `A ⊗[k] R → R ⊗[k] R` induced by `A → R` on the first factor. -/
local notation "σ" => (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P.Ring R)
  (AlgHom.id k R)).toRingHom

/-- **Remark 4.3**, by `exists_barComplex_twoActions`. -/
theorem rmk_bar_notation_two_actions :
    ∃ (K : ChainComplex (ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) ℕ)
      (e : ∀ n, K.X n ≃+ ⨂[k]^(n + 2) P.Ring)
      (π : K ⟶ (ChainComplex.single₀ _).obj (diagonalModule k P.Ring)),
      (∀ (n : ℕ) (a b x y : P.Ring) (v : Fin n → P.Ring),
        (a ⊗ₜ[k] b) • (e n).symm (PiTensorProduct.tprod k
            (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)) =
          (e n).symm (PiTensorProduct.tprod k
            (Fin.cons (a * x) (Fin.snoc v (b * y) : Fin (n + 1) → P.Ring) :
              Fin (n + 2) → P.Ring))) ∧
      (∀ (n : ℕ) (v : Fin (n + 3) → P.Ring),
        e n (K.d (n + 1) n ((e (n + 1)).symm (PiTensorProduct.tprod k v))) =
          ∑ j : Fin (n + 2), (-1 : ℤ) ^ (j : ℕ) •
            PiTensorProduct.tprod k (Fin.contractNth j.castSucc (· * ·) v)) ∧
      (∀ a b : P.Ring, (π.f 0 ((e 0).symm (PiTensorProduct.tprod k ![a, b])) : P.Ring) = a * b) ∧
      QuasiIso π ∧ (∀ n, Module.Free (P.Ring ⊗[k] P.Ring) (K.X n)) ∧
      let K' := ((extendScalars.{u, u, u} ρ).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      let L := ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
        (ComplexShape.down ℕ)).obj K
      (∃ c : ((restrictScalars.{u, u, u} ι₂ ⋙ extendScalars.{u, u, u}
          (algebraMap P.Ring R)).mapHomologicalComplex _).obj K ≅
            ((restrictScalars.{u, u, u} j₂).mapHomologicalComplex _).obj K',
        ∀ (n : ℕ) (z : K.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} ι₂).obj (K.X n)) z) =
          (extendRestrictScalarsAdj.{u, u, u} ρ).unit.app (K.X n) z) ∧
      (∃ (f : ∀ n, K'.X n ≃+ (P.Ring ⊗[k] ⨂[k]^n P.Ring) ⊗[k] R)
        (π' : ((restrictScalars.{u, u, u} j₁).mapHomologicalComplex _).obj K' ⟶
          (ChainComplex.single₀ _).obj (ModuleCat.of P.Ring R))
        (s₀ : R →+ K'.X 0) (s : ∀ n, K'.X n →+ K'.X (n + 1)),
        (∀ (n : ℕ) (x y : P.Ring) (v : Fin n → P.Ring),
          f n ((extendRestrictScalarsAdj.{u, u, u} ρ).unit.app (K.X n)
              ((e n).symm (PiTensorProduct.tprod k
                (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)))) =
            (x ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] algebraMap P.Ring R y) ∧
        (∀ (n : ℕ) (b x : P.Ring) (c y : R) (w : ⨂[k]^n P.Ring),
          (b ⊗ₜ[k] c) • (f n).symm ((x ⊗ₜ[k] w) ⊗ₜ[k] y) =
            (f n).symm (((b * x) ⊗ₜ[k] w) ⊗ₜ[k] (c * y))) ∧
        (∀ n, Module.Free P.Ring ((restrictScalars.{u, u, u} j₁).obj (K'.X n))) ∧
        QuasiIso π' ∧
        (∀ z : K.X 0, (show R from π'.f 0 ((extendRestrictScalarsAdj.{u, u, u}
            ρ).unit.app (K.X 0) z)) =
          algebraMap P.Ring R (show P.Ring from π.f 0 z)) ∧
        (∀ (r : R) (x : K'.X 0), (show R from π'.f 0 (((1 : P.Ring) ⊗ₜ[k] r) • x)) =
          r * (show R from π'.f 0 x)) ∧
        (∀ r : R, s₀ r = (f 0).symm ((1 ⊗ₜ[k] PiTensorProduct.tprod k ![]) ⊗ₜ[k] r)) ∧
        (∀ (n : ℕ) (a : P.Ring) (v : Fin n → P.Ring) (r : R),
          s n ((f n).symm ((a ⊗ₜ[k] PiTensorProduct.tprod k v) ⊗ₜ[k] r)) = (f (n + 1)).symm
            ((1 ⊗ₜ[k] PiTensorProduct.tprod k (Fin.cons a v : Fin (n + 1) → P.Ring)) ⊗ₜ[k] r)) ∧
        (∀ r : R, (show R from π'.f 0 (s₀ r)) = r) ∧
        (∀ x : K'.X 0, K'.d 1 0 (s 0 x) + s₀ (show R from π'.f 0 x) = x) ∧
        (∀ (n : ℕ) (x : K'.X (n + 1)),
          K'.d (n + 2) (n + 1) (s (n + 1) x) + s n (K'.d (n + 1) n x) = x) ∧
        (∀ r r' : R, s₀ (r * r') = ((1 : P.Ring) ⊗ₜ[k] r) • s₀ r') ∧
        ∀ (n : ℕ) (r : R) (x : K'.X n),
          s n (((1 : P.Ring) ⊗ₜ[k] r) • x) = ((1 : P.Ring) ⊗ₜ[k] r) • s n x) ∧
      (∃ c : ((restrictScalars.{u, u, u} j₁ ⋙ extendScalars.{u, u, u}
          (algebraMap P.Ring R)).mapHomologicalComplex _).obj K' ≅
            ((restrictScalars.{u, u, u} i₁).mapHomologicalComplex _).obj L,
        (∀ (n : ℕ) (z : K.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n))
              ((extendRestrictScalarsAdj.{u, u, u} ρ).unit.app (K.X n) z)) =
          (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app (K.X n) z) ∧
        ∀ (n : ℕ) (r : R) (x : K'.X n), c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n))
              (((1 : P.Ring) ⊗ₜ[k] r) • x)) =
          ((1 : R) ⊗ₜ[k] r) • (show L.X n from c.hom.f n ((extendRestrictScalarsAdj.{u, u, u}
            (algebraMap P.Ring R)).unit.app ((restrictScalars.{u, u, u} j₁).obj (K'.X n)) x))) ∧
      Nonempty (diagonalBaseChange P ≅
        Q.obj (L.extend ComplexShape.embeddingDownNat)) ∧
      Nonempty
        ((CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          σ).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj
            ((restrictScalars.{u, u, u} σ).obj (diagonalModule k R))) ≅
        Q.obj (L.extend ComplexShape.embeddingDownNat)) ∧
      Nonempty ((restrictScalars.{u, u, u} i₁).mapDerivedCategory.obj (diagonalBaseChange P) ≅
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap P.Ring R)).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of P.Ring R))) ∧
      Nonempty ((restrictScalars.{u, u, u} i₂).mapDerivedCategory.obj (diagonalBaseChange P) ≅
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (algebraMap P.Ring R)).functor.obj
          ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of P.Ring R))) :=
  exists_barComplex_twoActions P

end TwoActions

/-- **Remark 4.3**, by `diagonalBaseChangeHomologyIsoTor_hom_tmul_smul`. -/
theorem rmk_bar_notation_tor {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) (n : ℕ) :
    ∃ e : (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).obj
        ((DerivedCategory.homologyFunctor _ (-(n : ℤ))).obj (diagonalBaseChange P)) ≅
          ((Tor (ModuleCat.{u} P.Ring) n).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R),
      ∀ (r s : R) (x : (DerivedCategory.homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-(n : ℤ))).obj
          (diagonalBaseChange P)),
        e.hom ((r ⊗ₜ[k] s) • x) =
          ((Tor (ModuleCat.{u} P.Ring) n).map (ModuleCat.ofHom (LinearMap.mulLeft P.Ring r))).app
            (ModuleCat.of P.Ring R) (((Tor (ModuleCat.{u} P.Ring) n).obj
              (ModuleCat.of P.Ring R)).map (ModuleCat.ofHom (LinearMap.mulLeft P.Ring s))
                (e.hom x)) :=
  ⟨diagonalBaseChangeHomologyIsoTor P n, diagonalBaseChangeHomologyIsoTor_hom_tmul_smul P n⟩

/-- **Remark 4.3**, by `exact_torOne_kerTensorToRing`. -/
theorem rmk_bar_notation_tor_sequence {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) :
    ∃ (δ : ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).obj
          (ModuleCat.of P.Ring R) ⟶ ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R)
      (μ : ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R ⟶ ModuleCat.of P.Ring R)
      (ε : ModuleCat.of P.Ring R ⟶ ModuleCat.of P.Ring R ⊗ ModuleCat.of P.Ring R),
      (∀ (i : P.ker) (r : R), μ (i ⊗ₜ[P.Ring] r) = (i : P.Ring) • r) ∧
      (∀ r : R, ε r = (1 : R) ⊗ₜ[P.Ring] r) ∧
      Mono δ ∧ (∃ h, (ShortComplex.mk δ μ h).Exact) ∧ μ = 0 ∧
      (∃ h, (ShortComplex.mk μ ε h).Exact) ∧ Epi ε :=
  ⟨_, _, _, kerTensorToRing_tmul P, ringToTensorSelf_apply P, exact_torOne_kerTensorToRing P⟩

/-- **Remark 4.3**, by `homologyIsoTor_diagonalBaseChangeSquareMap`. -/
theorem rmk_bar_notation_degree_minus_one (k : Type u) [Field k] :
    ∃ (K : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        ChainComplex (ModuleCat.{u} (P.Ring ⊗[k] P.Ring)) ℕ)
      (e : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R) (n : ℕ),
        (K R P).X n ≃+ ⨂[k]^(n + 2) P.Ring)
      (β : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        diagonalBaseChange P ≅ DerivedCategory.Q.obj
          ((((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
            (ComplexShape.down ℕ)).obj (K R P)).extend ComplexShape.embeddingDownNat))
      (a : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        (restrictScalars.{u, u, u} (algebraMap P.Ring (R ⊗[k] R))).obj
            ((homologyFunctor _ (-1)).obj (diagonalBaseChange P)) ≅
          ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R))
      (b : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring R)).obj (ModuleCat.of P.Ring R) ≅
          ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R)
      (c : ∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        ModuleCat.of P.Ring P.ker ⊗ ModuleCat.of P.Ring R ≅ ModuleCat.of P.Ring P.Cotangent),
      (∀ (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R),
        let L := ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
          (ComplexShape.down ℕ)).obj (K R P)
        let j := fun (n : ℕ) (v : Fin (n + 2) → P.Ring) ↦
          (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app ((K R P).X n)
            ((e R P n).symm (PiTensorProduct.tprod k v))
        (∀ (n : ℕ) (r s x y : P.Ring) (v : Fin n → P.Ring),
          (r ⊗ₜ[k] s) • (e R P n).symm (PiTensorProduct.tprod k
              (Fin.cons x (Fin.snoc v y : Fin (n + 1) → P.Ring) : Fin (n + 2) → P.Ring)) =
            (e R P n).symm (PiTensorProduct.tprod k
              (Fin.cons (r * x) (Fin.snoc v (s * y) : Fin (n + 1) → P.Ring) :
                Fin (n + 2) → P.Ring))) ∧
        (∀ (n : ℕ) (v : Fin (n + 3) → P.Ring),
          e R P n ((K R P).d (n + 1) n ((e R P (n + 1)).symm (PiTensorProduct.tprod k v))) =
            ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
              PiTensorProduct.tprod k (Fin.contractNth i.castSucc (· * ·) v)) ∧
        (∀ (r : P.Ring) (i : P.ker) (z₁ z₂ z₃ : L.cycles 1),
          L.iCycles 1 z₁ =
            (algebraMap P.Ring R r ⊗ₜ[k] (1 : R)) • (show L.X 1 from j 1 ![1, i, 1]) →
          L.iCycles 1 z₂ = j 1 ![1, r * i, 1] →
          L.iCycles 1 z₃ =
            ((1 : R) ⊗ₜ[k] algebraMap P.Ring R r) • (show L.X 1 from j 1 ![1, i, 1]) →
          L.homologyπ 1 z₁ = L.homologyπ 1 z₂ ∧ L.homologyπ 1 z₂ = L.homologyπ 1 z₃) ∧
        (∀ (r s : R) (x : (homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-1)).obj
            (diagonalBaseChange P)),
          (a R P).hom ((r ⊗ₜ[k] s) • x) =
            ((Tor (ModuleCat.{u} P.Ring) 1).map (ModuleCat.ofHom (LinearMap.mulLeft P.Ring r))).app
              (ModuleCat.of P.Ring R) (((Tor (ModuleCat.{u} P.Ring) 1).obj
                (ModuleCat.of P.Ring R)).map (ModuleCat.ofHom (LinearMap.mulLeft P.Ring s))
                  ((a R P).hom x))) ∧
        (∀ (N : ProjectiveResolution (ModuleCat.of P.Ring R)) (q : N.complex.X 1)
          (x : P.ker ⊗[P.Ring] N.complex.X 0) (z : (((tensorLeft
            (ModuleCat.of P.Ring R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
              N.complex).cycles 1),
          (((tensorLeft (ModuleCat.of P.Ring R)).mapHomologicalComplex (ComplexShape.down ℕ)).obj
            N.complex).iCycles 1 z = (1 : R) ⊗ₜ[P.Ring] q →
          TensorProduct.lift ((LinearMap.lsmul P.Ring (N.complex.X 0)).comp P.ker.subtype) x =
            N.complex.d 1 0 q →
          (b R P).hom ((N.isoLeftDerivedObj (tensorLeft (ModuleCat.of P.Ring R)) 1).inv
              ((((tensorLeft (ModuleCat.of P.Ring R)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N.complex).homologyπ 1 z)) =
            (ModuleCat.of P.Ring P.ker ◁ N.π.f 0) x) ∧
        (∀ (i : P.ker) (r : R), (show P.Cotangent from (c R P).hom (i ⊗ₜ[P.Ring] r)) =
          r • Algebra.Extension.Cotangent.mk i) ∧
        (∀ (w : R ⊗[k] R) (x : (homologyFunctor (ModuleCat.{u} (R ⊗[k] R)) (-1)).obj
            (diagonalBaseChange P)),
          (show P.Cotangent from (c R P).hom ((b R P).hom ((a R P).hom (w • x)))) =
            Algebra.TensorProduct.lmul' k (S := R) w •
              (show P.Cotangent from (c R P).hom ((b R P).hom ((a R P).hom x)))) ∧
        ∀ (i : P.ker) (z : L.cycles 1), L.iCycles 1 z = j 1 ![1, i, 1] →
          (show P.Cotangent from (c R P).hom ((b R P).hom ((a R P).hom
            ((homologyFunctor _ (-1)).map (β R P).inv
              ((homologyExtendIso L 1).inv (L.homologyπ 1 z)))))) =
            Algebra.Extension.Cotangent.mk i) ∧
      ∀ (S R : Type u) [CommRing S] [CommRing R] [Algebra k S] [Algebra k R] [Algebra S R]
        [IsScalarTower k S R] (P : Algebra.Extension.{u} k S) (P' : Algebra.Extension.{u} k R)
        (g : P.Hom P'),
        ∃ (ψ : ((extendScalars.{u, u, u} (extensionTensorMap P)).mapHomologicalComplex
              (ComplexShape.down ℕ)).obj (K S P) ⟶
            ((tensorRestrict k S R).mapHomologicalComplex _).obj
              (((extendScalars.{u, u, u} (extensionTensorMap P')).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj (K R P')))
          (t : ((Tor (ModuleCat.{u} P.Ring) 1).obj (ModuleCat.of P.Ring S)).obj
              (ModuleCat.of P.Ring S) →+
            ((Tor (ModuleCat.{u} P'.Ring) 1).obj (ModuleCat.of P'.Ring R)).obj
              (ModuleCat.of P'.Ring R))
          (m : P.ker ⊗[P.Ring] S →+ P'.ker ⊗[P'.Ring] R),
          (∀ (n : ℕ) (v : Fin (n + 2) → P.Ring),
            ψ.f n ((extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P)).unit.app
                ((K S P).X n) ((e S P n).symm (PiTensorProduct.tprod k v))) =
              (extendRestrictScalarsAdj.{u, u, u} (extensionTensorMap P')).unit.app
                ((K R P').X n) ((e R P' n).symm (PiTensorProduct.tprod k (g.toAlgHom ∘ v)))) ∧
          (∀ (N : ProjectiveResolution (ModuleCat.of P.Ring S))
            (N' : ProjectiveResolution (ModuleCat.of P'.Ring R))
            (φ : N.complex ⟶
              ((restrictScalars.{u, u, u} g.toRingHom).mapHomologicalComplex _).obj N'.complex),
            (∀ q : N.complex.X 0, (show R from N'.π.f 0 (φ.f 0 q)) =
              algebraMap S R (show S from N.π.f 0 q)) →
            ∀ (z : (((tensorLeft (ModuleCat.of P.Ring S)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N.complex).cycles 1)
              (z' : (((tensorLeft (ModuleCat.of P'.Ring R)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N'.complex).cycles 1) (q : N.complex.X 1),
              (((tensorLeft (ModuleCat.of P.Ring S)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N.complex).iCycles 1 z = (1 : S) ⊗ₜ[P.Ring] q →
              (((tensorLeft (ModuleCat.of P'.Ring R)).mapHomologicalComplex
                (ComplexShape.down ℕ)).obj N'.complex).iCycles 1 z' =
                  (1 : R) ⊗ₜ[P'.Ring] (show N'.complex.X 1 from φ.f 1 q) →
              t ((N.isoLeftDerivedObj (tensorLeft (ModuleCat.of P.Ring S)) 1).inv
                  ((((tensorLeft (ModuleCat.of P.Ring S)).mapHomologicalComplex
                    (ComplexShape.down ℕ)).obj N.complex).homologyπ 1 z)) =
                (N'.isoLeftDerivedObj (tensorLeft (ModuleCat.of P'.Ring R)) 1).inv
                  ((((tensorLeft (ModuleCat.of P'.Ring R)).mapHomologicalComplex
                    (ComplexShape.down ℕ)).obj N'.complex).homologyπ 1 z')) ∧
          (∀ (i : P.ker) (i' : P'.ker) (s : S), (i' : P'.Ring) = g.toAlgHom i →
            m (i ⊗ₜ[P.Ring] s) = i' ⊗ₜ[P'.Ring] algebraMap S R s) ∧
          (∀ x : (homologyFunctor (ModuleCat.{u} (S ⊗[k] S)) (-1)).obj (diagonalBaseChange P),
            (a R P').hom (((tensorRestrict k S R).mapDerivedCategoryHomologyIso (-1)).hom.app _
              ((homologyFunctor _ (-1)).map ((β S P).hom ≫
                (tensorRestrict k S R).extendToMapDerivedCategory ψ ≫
                  (tensorRestrict k S R).mapDerivedCategory.map (β R P').inv) x)) =
              t ((a S P).hom x)) ∧
          (∀ y, (b R P').hom (t y) = m ((b S P).hom y)) ∧
          ∀ y : P.ker ⊗[P.Ring] S, (show P'.Cotangent from (c R P').hom (m y)) =
            Algebra.Extension.Cotangent.map g (show P.Cotangent from (c S P).hom y) := by
  have hcycle (R : Type u) [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R) (r : P.Ring) :
      ModuleCat.ExtendScalars.mk (extensionTensorMap P) 1 ((barTermEquiv k P.Ring 2).symm
        (PiTensorProduct.tprod k ![1, r, 1])) = conormalCycle P r :=
    congrArg (ModuleCat.ExtendScalars.mk (extensionTensorMap P) 1)
      (barTermEquiv_symm_tprod_one_mid_one r)
  exact ⟨fun R _ _ P ↦ (diagonalBarResolution k P.Ring).complex,
    fun R _ _ P n ↦ barTermEquiv k P.Ring (n + 1), fun R _ _ P ↦ diagonalBaseChangeIsoExtend P,
    fun R _ _ P ↦ diagonalBaseChangeHomologyIsoTor P 1, fun R _ _ P ↦ torOneKerTensorIso P,
    fun R _ _ P ↦ kerTensorCotangentIso P, fun R _ _ P ↦ ⟨tmul_smul_barTermEquiv_symm,
      barTermEquiv_diagonalBarResolution_d P, fun r i z₁ z₂ z₃ h₁ h₂ h₃ ↦
        homologyπ_eq_of_iCycles_eq P r i z₁ z₂ z₃ (h₁.trans (congrArg _ (hcycle R P i)))
          (h₂.trans (hcycle R P (r * i))) (h₃.trans (congrArg _ (hcycle R P i))),
      diagonalBaseChangeHomologyIsoTor_hom_tmul_smul P 1, fun N q x z hz hx ↦
        torOneKerTensorIso_hom_class P N z q hz x hx, kerTensorCotangentIso_hom_tmul P,
      kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor_smul P, fun i z hz ↦
        kerTensorCotangentIso_torOneKerTensorIso_homologyIsoTor_class P i z
          (hz.trans (hcycle R P i))⟩,
    fun S R _ _ _ _ _ _ P P' g ↦ ⟨diagonalBaseChangeBarComplexSquareMap g, torOneSquareMap g,
      kerTensorSquareMap g, diagonalBaseChangeBarComplexSquareMap_f_barTermEquiv_symm g,
      torOneSquareMap_class g, fun i i' s h ↦
        congrArg (· ⊗ₜ[P'.Ring] algebraMap S R s) (Subtype.ext h.symm : kerSquareMap g i = i'),
      homologyIsoTor_diagonalBaseChangeSquareMap g, torOneKerTensorIso_torOneSquareMap g,
      kerTensorCotangentIso_kerTensorSquareMap g⟩⟩

/-- **Remark 4.3**, by `conormalExtClass`. -/
theorem rmk_bar_notation_extension_class {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) :
    (∀ n : ℤ, 0 < n → Limits.IsZero ((homologyFunctor _ n).obj (diagonalBaseChange P))) ∧
    ∀ ν : P.Cotangent →ₗ[R] R,
      ∃ ν' : (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
          (ModuleCat.of R P.Cotangent) ⟶ diagonalModule k R,
        (∀ c : P.Cotangent, (show R from ν' c) = ν c) ∧
        Abelian.Ext.homEquiv (conormalExtClass P ν) =
          conormalConnectingHom P ≫ ((singleFunctor _ 0).map ν')⟦(2 : ℤ)⟧' :=
  ⟨fun n hn ↦ (diagonalBaseChange P).isZero_of_isLE 0 n hn, fun ν ↦
    ⟨(restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).map
      (ModuleCat.ofHom ν), fun _ ↦ rfl, Abelian.Ext.homEquiv.apply_symm_apply _⟩⟩

/-- **Remark 4.3**, by `exists_section_conormalTruncationTriangle`. -/
theorem rmk_bar_notation_splitting {k R : Type u} [Field k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) :
    Subsingleton (Abelian.Ext (ModuleCat.of R R) (ModuleCat.of R P.Cotangent) 2) ∧
    (∃ s, s ≫ (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeLeft
      (R := k) (S := k) (A := R) (B := R)).toRingHom).mapDerivedCategory.map
        (conormalTruncationTriangle P).mor₂ = 𝟙 _) ∧
    ∃ s, s ≫ (restrictScalars.{u, u, u} (Algebra.TensorProduct.includeRight
      (R := k) (A := R) (B := R)).toRingHom).mapDerivedCategory.map
        (conormalTruncationTriangle P).mor₂ = 𝟙 _ :=
  ⟨subsingleton_ext_two_cotangent P, exists_section_conormalTruncationTriangle_includeLeft P,
    exists_section_conormalTruncationTriangle_includeRight P⟩

/-- **Remark 4.3**, by `exists_algEquiv_tensor_quotientXSq`. -/
theorem rmk_bar_notation_example_ring (k : Type u) [Field k] :
    ∃ e : (MvPolynomial (Fin 2) k ⧸ Ideal.span
          {(MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ^ 2, MvPolynomial.X 1 ^ 2}) ≃ₐ[k]
        (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}) ⊗[k] (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2}),
      e (Ideal.Quotient.mk _ (MvPolynomial.X 0)) = Ideal.Quotient.mk _ X ⊗ₜ[k] 1 ∧
        e (Ideal.Quotient.mk _ (MvPolynomial.X 1)) = 1 ⊗ₜ[k] Ideal.Quotient.mk _ X :=
  exists_algEquiv_tensor_quotientXSq k

/-- **Remark 4.3**, by `exists_minimalResolution_of_ker_eq_span_X_sq`. -/
theorem rmk_bar_notation_example_minimal_resolution {k R : Type u} [Field k] [CommRing R]
    [Algebra k R] {φ : k[X] →ₐ[k] R} (hφ : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span {X ^ 2}) :
    (∃ e : MvPolynomial (Fin 2) k ≃ₐ[k] k[X] ⊗[k] k[X],
      e (MvPolynomial.X 0) = X ⊗ₜ[k] 1 ∧ e (MvPolynomial.X 1) = 1 ⊗ₜ[k] X) ∧
    (X : k[X]) ⊗ₜ[k] (1 : k[X]) - (1 : k[X]) ⊗ₜ[k] (X : k[X]) ∈ nonZeroDivisors (k[X] ⊗[k] k[X]) ∧
    RingHom.ker (Algebra.TensorProduct.lmul' k (S := k[X])) =
      Ideal.span {(X : k[X]) ⊗ₜ[k] (1 : k[X]) - (1 : k[X]) ⊗ₜ[k] (X : k[X])} ∧
    Nonempty (diagonalBaseChange (Algebra.Extension.ofSurjective φ hφ) ≅
      Q.obj (HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := -1) (i₁ := 0)
        (ModuleCat.ofHom (LinearMap.mulLeft (R ⊗[k] R) (φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X)))
          (by simp))) ∧
    Nonempty ((Algebra.Extension.ofSurjective φ hφ).Cotangent ≃ₗ[R] R) ∧
    (∀ z : R ⊗[k] R, (φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X) * z = 0 ↔
      z ∈ Ideal.span {φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X}) ∧
    (∀ z : R ⊗[k] R, (φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X) * z = 0 ↔
      z ∈ Ideal.span {φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X}) ∧
    ∃ (_ : IsLocalRing (R ⊗[k] R)) (F : ChainComplex (ModuleCat.{u} (R ⊗[k] R)) ℕ)
      (e : ∀ n, F.X n ≃ₗ[R ⊗[k] R] R ⊗[k] R)
      (π : F ⟶ (ChainComplex.single₀ _).obj (diagonalModule k R)),
      (∀ (n : ℕ) (z : F.X (n + 1)), e n (F.d (n + 1) n z) =
        (if Even n then φ X ⊗ₜ[k] 1 - 1 ⊗ₜ[k] φ X else φ X ⊗ₜ[k] 1 + 1 ⊗ₜ[k] φ X) * e (n + 1) z) ∧
      (∀ z : R ⊗[k] R, (show R from π.f 0 ((e 0).symm z)) = Algebra.TensorProduct.lmul' k z) ∧
      QuasiIso π ∧
      ∀ n, LinearMap.range (F.d (n + 1) n).hom ≤
        IsLocalRing.maximalIdeal (R ⊗[k] R) • (⊤ : Submodule (R ⊗[k] R) (F.X n)) :=
  exists_minimalResolution_of_ker_eq_span_X_sq hφ hker

/-- **Remark 4.3**, by `projectiveDimension_diagonalModule_quotientXSq`. -/
theorem rmk_bar_notation_example_perfect (k : Type u) [Field k] :
    DCAG.Perfect.IsPerfect (diagonalBaseChange
      (Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ k (Ideal.span {(X : k[X]) ^ 2}))
        Ideal.Quotient.mk_surjective)) ∧
    projectiveDimension (diagonalModule k (k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})) = ⊤ :=
  ⟨isPerfect_diagonalBaseChange_quotientXSq k, projectiveDimension_diagonalModule_quotientXSq k⟩

/-- **Remark 4.3**, by `conormalConnectingHom_quotientXSq_ne_zero`. -/
theorem rmk_bar_notation_example_nonzero (k : Type u) [Field k] :
    conormalConnectingHom
      (Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ k (Ideal.span {(X : k[X]) ^ 2}))
        Ideal.Quotient.mk_surjective) ≠ 0 :=
  conormalConnectingHom_quotientXSq_ne_zero k

/-- **Remark 4.3**, by `not_essImage_diagonalBaseChangeTruncGE_quotientXSq`. -/
theorem rmk_bar_notation_essential_image (k : Type u) [Field k] :
    ¬ (restrictScalars.{u, u, u} (Algebra.TensorProduct.lmul' k
      (S := k[X] ⧸ Ideal.span {(X : k[X]) ^ 2})).toRingHom).mapDerivedCategory.essImage
        (diagonalBaseChangeTruncGE
      (Algebra.Extension.ofSurjective (Ideal.Quotient.mkₐ k (Ideal.span {(X : k[X]) ^ 2}))
        Ideal.Quotient.mk_surjective)) :=
  not_essImage_diagonalBaseChangeTruncGE_quotientXSq k

end Remark

/-- **Lemma 4.4**, part (1), by `conormalConnectingHom_comp_map`. -/
theorem lem_theta_functorial_base {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    {P P' : Algebra.Extension.{u} k R} (g : P.Hom P') [Module.Projective k P.Ring]
    [Module.Projective k P'.Ring] [Module.Projective k R] :
    conormalConnectingHom P ≫ (conormalBimoduleMap g)⟦(2 : ℤ)⟧' = conormalConnectingHom P' :=
  conormalConnectingHom_comp_map g

/-- **Lemma 4.4**, part (2), by `conormalConnectingHom_comp_squareMap`. -/
theorem lem_theta_functorial_target {k S R : Type u} [CommRing k] [CommRing S] [CommRing R]
    [Algebra k S] [Algebra k R] [Algebra S R] [IsScalarTower k S R]
    {P : Algebra.Extension.{u} k S} {P' : Algebra.Extension.{u} k R} (g : P.Hom P')
    [Module.Projective k P.Ring] [Module.Projective k P'.Ring] [Module.Projective k S]
    [Module.Projective k R] :
    conormalConnectingHom P ≫ (conormalBimoduleSquareMap g)⟦(2 : ℤ)⟧' =
      diagonalSquareMap k S R ≫
        (tensorRestrict k S R).mapDerivedCategory.map (conormalConnectingHom P') ≫
          ((tensorRestrict k S R).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app _ :=
  conormalConnectingHom_comp_squareMap g

/-- **Lemma 4.5**, by `exact_diagonalExtSMul_shiftedHomMap`. -/
theorem lem_hypersurface {k R : Type u} [CommRing k] [CommRing R] [Algebra k R]
    (P : Algebra.Extension.{u} k R) [Module.Projective k P.Ring] [Module.Projective k R]
    {f : P.Ring} (hf : f ∈ nonZeroDivisors P.Ring) (hI : P.ker = Ideal.span {f}) (hfI : f ∈ P.ker)
    (ν : P.Cotangent →ₗ[R] R) (hν : ν (Algebra.Extension.Cotangent.mk ⟨f, hfI⟩) = 1)
    (M N : DerivedCategory (ModuleCat.{u} R)) (n : ℤ) :
    Function.Exact
      (fun u : M ⟶ N⟦n⟧ ↦ (diagonalExtOperator (conormalExtClass P ν) M ≫ u⟦(2 : ℤ)⟧' ≫
        (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app N :
          M ⟶ N⟦n + 2⟧))
      (fun u : ShiftedHom M N (n + 2) ↦
        u.map (ModuleCat.restrictScalars.{u, u, u} (algebraMap P.Ring R)).mapDerivedCategory) :=
  exact_diagonalExtSMul_shiftedHomMap P hf hI hfI ν hν M N n

/-- **Lemma 4.6**, by `map_diagonalExtOperator_conormalExtClass`. -/
theorem lem_restriction {k S R : Type u} [CommRing k] [CommRing S] [CommRing R] [Algebra k S]
    [Algebra k R] [Algebra S R] [IsScalarTower k S R] {P : Algebra.Extension.{u} k S}
    {P' : Algebra.Extension.{u} k R} (g : P.Hom P') [Module.Projective k P.Ring]
    [Module.Projective k P'.Ring] [Module.Projective k S] [Module.Projective k R]
    (ν' : P.Cotangent →ₗ[S] S) (ν : P'.Cotangent →ₗ[R] R)
    (h : ∀ c : P.Cotangent, ν (Algebra.Extension.Cotangent.map g c) = algebraMap S R (ν' c))
    (M : DerivedCategory (ModuleCat.{u} R)) :
    (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.map
          (diagonalExtOperator (conormalExtClass P' ν) M) ≫
        ((ModuleCat.restrictScalars.{u, u, u}
          (algebraMap S R)).mapDerivedCategory.commShiftIso (2 : ℤ)).hom.app M =
      diagonalExtOperator (conormalExtClass P ν')
        ((ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj M) :=
  map_diagonalExtOperator_conormalExtClass g ν' ν h M

/-- **Theorem 4.7**, by `exists_finset_span_ext_eq_top`. -/
theorem thm_finite_generation {k B : Type u} [Field k] [CommRing B] [Algebra k B]
    [Algebra.FiniteType k B] [IsRegularRing B] {fs : List B}
    (hfs : RingTheory.Sequence.IsWeaklyRegular B fs) {R : Type u} [CommRing R] [Algebra k R]
    (φ : B →ₐ[k] R) (hφ : Function.Surjective φ) (hker : RingHom.ker φ = Ideal.ofList fs) :
    ∃ χ : Fin fs.length → Abelian.Ext (diagonalModule k R) (diagonalModule k R) 2,
      ∀ M N : DerivedCategory (ModuleCat.{u} R),
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M →
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R ↦ Module.Finite R X) N →
        ∃ _ : Module (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)),
          IsScalarTower R (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) ∧
          (∀ (i : Fin fs.length) (n : ℤ) (u : M ⟶ N⟦n⟧),
            (MvPolynomial.X i : MvPolynomial (Fin fs.length) R) •
                DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) n u =
              DirectSum.of (fun n ↦ (M ⟶ N⟦n⟧)) (n + 2)
                (diagonalExtOperator (χ i) M ≫ u⟦(2 : ℤ)⟧' ≫
                  (shiftFunctorAdd' (DerivedCategory (ModuleCat.{u} R)) n 2 (n + 2) rfl).inv.app
                    N)) ∧
          SetLike.GradedSMul (fun e : ℤ ↦ MvPolynomial.weightedHomogeneousSubmodule R
              (fun _ : Fin fs.length ↦ (2 : ℤ)) e)
            (fun n ↦ LinearMap.range (DirectSum.lof R ℤ (fun n ↦ (M ⟶ N⟦n⟧)) n)) ∧
          Module.Finite (MvPolynomial (Fin fs.length) R) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) := by
  obtain ⟨χ, h⟩ := exists_finset_span_ext_eq_top hfs φ hφ hker
  refine ⟨χ, fun M N hM hN ↦ ?_⟩
  obtain ⟨h₁, h₂⟩ := h M N hM hN
  let := extModuleOfClasses χ M N
  obtain ⟨E, hE⟩ := h₂
  classical
  exact ⟨extModuleOfClasses χ M N, MvPolynomial.isScalarTower_moduleOfCommute _ _,
    fun i n u ↦ (MvPolynomial.moduleOfCommute_X_smul _ _ i _).trans (diagonalExtEnd_of M N _ n u),
    h₁, ⟨E.image _, by rw [Finset.coe_image, hE]⟩⟩

end

end Lan26l
