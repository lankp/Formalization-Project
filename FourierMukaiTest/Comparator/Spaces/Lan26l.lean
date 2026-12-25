/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CompleteIntersection.FiniteGeneration

/-!
# The solution of the second-tier comparator for [Lan26l]

Each statement of `Preprints/Spaces/Lan26l.lean`, proved from the library's tagged theorems: the
solution module of `comparator/Spaces/Lan26l.json`.
-/

namespace Lan26l

section

open CategoryTheory FourierMukai.CompleteIntersection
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
