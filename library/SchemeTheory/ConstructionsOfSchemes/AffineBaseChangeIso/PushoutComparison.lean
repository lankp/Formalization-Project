/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChangeIso/PushoutComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Preliminaries.CommutativeAlgebra.PushoutTensor
public import SchemeTheory.ConstructionsOfSchemes.AffineBaseChangeIso.Transpose

/-!
# Comparing two extensions of scalars across a pushout square of rings

Let

    A  ⟶  B
    |      |
    A' ⟶  B'

be a pushout square of commutative rings and let `M` be a `B`-module. The base change of `M` along
`A ⟶ A'` and that along `B ⟶ B'` agree: a map between two modules, each a base change of `M`, is
invertible if it is compatible with the maps from `M`.

## Main results

* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.bijective_of_isBaseChange`: A linear map between two
  base changes of a module along the same ring map is bijective if it is compatible with the maps
  from the module.
* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isBaseChange_restrictScalars`: A base change along `B
  ⟶ B'` is also a base change along `A ⟶ A'`, for a pushout square of commutative rings.
* `DCAG.AlgebraicGeometry.AffineBaseChangeIso.isIso_of_isPushout`: Let the square `pb`, `qa`, `qb`,
  `pb'` of commutative rings be a pushout and let `M` be a `B`-module.
-/

@[expose] public section

open CategoryTheory TensorProduct
open scoped ChangeOfRings

universe u

namespace DCAG.AlgebraicGeometry.AffineBaseChangeIso

/-- A linear map between two base changes of a module along the same ring map is bijective if it is
compatible with the maps from the module. -/
theorem bijective_of_isBaseChange {R S M N O : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N] [IsScalarTower R S N]
    [AddCommGroup O] [Module R O] [Module S O] [IsScalarTower R S O]
    {f : M →ₗ[R] N} (hf : IsBaseChange S f) {g : M →ₗ[R] O} (hg : IsBaseChange S g)
    (σ : N →ₗ[S] O) (h : ∀ x, σ (f x) = g x) : Function.Bijective σ := by
  have hσ : σ = (hf.equiv.symm.trans hg.equiv : N ≃ₗ[S] O) :=
    hf.algHom_ext _ _ fun x ↦ by simp [h, IsBaseChange.equiv_symm_apply, IsBaseChange.equiv_tmul]
  rw [hσ]
  exact LinearEquiv.bijective _

/-- A base change along `B ⟶ B'` is also a base change along `A ⟶ A'`, for a pushout square of
commutative rings. -/
theorem isBaseChange_restrictScalars {A B A' B' M N' : Type*}
    [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
    [Algebra A B] [Algebra A A'] [Algebra A B'] [Algebra B B'] [Algebra A' B']
    [IsScalarTower A B B'] [IsScalarTower A A' B'] [Algebra.IsPushout A B A' B']
    [AddCommGroup M] [Module A M] [Module B M] [IsScalarTower A B M]
    [AddCommGroup N'] [Module A N'] [Module B N'] [Module A' N'] [Module B' N']
    [IsScalarTower A B N'] [IsScalarTower A A' N'] [IsScalarTower B B' N']
    [IsScalarTower A' B' N']
    {v : M →ₗ[B] N'} (hv : IsBaseChange B' v) :
    IsBaseChange A' (v.restrictScalars A) := by
  have hT : IsBaseChange A' ((TensorProduct.mk B B' M (1 : B')).restrictScalars A) :=
    DCAG.Algebra.PushoutBaseChange.isBaseChange_mk_one
  refine IsBaseChange.of_equiv (hT.equiv.trans (hv.equiv.restrictScalars A')) fun m ↦ ?_
  simp [IsBaseChange.equiv_tmul]

variable {A B A' B' : CommRingCat.{u}}

/-- Let the square `pb`, `qa`, `qb`, `pb'` of commutative rings be a pushout and let `M` be a
`B`-module. Let `u` exhibit the `A'`-module `P` as the extension of scalars of `M` along `A ⟶ A'`,
and `v` the `B'`-module `N'` as that along `B ⟶ B'`. A map `σ` from `P` to a module identified with
`N'` is invertible if it is compatible with `u` and `v`. -/
theorem isIso_of_isPushout {pb : A ⟶ B} {qa : A ⟶ A'} {qb : B ⟶ B'} {pb' : A' ⟶ B'}
    (hsq : IsPushout pb qa qb pb')
    {M : ModuleCat.{u} B} {P Q : ModuleCat.{u} A'} {N' : ModuleCat.{u} B'}
    {u : (ModuleCat.restrictScalars pb.hom).obj M ⟶ (ModuleCat.restrictScalars qa.hom).obj P}
    (hu : IsIso (transposeExtend qa u))
    {v : M ⟶ (ModuleCat.restrictScalars qb.hom).obj N'} (hv : IsIso (transposeExtend qb v))
    (e : Q ≅ (ModuleCat.restrictScalars pb'.hom).obj N') (σ : P ⟶ Q)
    (htri : ∀ x : M, e.hom (σ (u x)) = v x) : IsIso σ := by
  algebraize [pb.hom, qa.hom, qb.hom, pb'.hom, qb.hom.comp pb.hom]
  have : IsScalarTower A A' B' := .of_algebraMap_eq' congr($(hsq.1.1).hom)
  have : Algebra.IsPushout A B A' B' := CommRingCat.isPushout_iff_isPushout.mp hsq
  let : Module A M := Module.compHom _ pb.hom
  let : Module A P := Module.compHom _ qa.hom
  let : Module B N' := Module.compHom _ qb.hom
  let : Module A' N' := Module.compHom _ pb'.hom
  let : Module A N' := Module.compHom _ (qb.hom.comp pb.hom)
  have : IsScalarTower A B M := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A A' P := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A B N' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower B B' N' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A' B' N' := .of_algebraMap_smul fun _ _ ↦ rfl
  have : IsScalarTower A A' N' :=
    .of_algebraMap_smul fun r x ↦ congrArg (· • x) (congr($(hsq.1.1).hom r)).symm
  let u' : M →ₗ[A] P := u.hom
  let v' : M →ₗ[B] N' := v.hom
  let σ' : P →ₗ[A'] N' := (σ ≫ e.hom).hom
  have hu' : IsBaseChange A' u' :=
    .of_equiv (asIso (transposeExtend qa u)).toLinearEquiv (transposeExtend_one_tmul qa u)
  have hv' : IsBaseChange B' v' :=
    .of_equiv (asIso (transposeExtend qb v)).toLinearEquiv (transposeExtend_one_tmul qb v)
  have : IsIso (σ ≫ e.hom) := (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_of_isBaseChange hu' (isBaseChange_restrictScalars hv') σ' htri)
  exact IsIso.of_isIso_comp_right σ e.hom

end DCAG.AlgebraicGeometry.AffineBaseChangeIso
