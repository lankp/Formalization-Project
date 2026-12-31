/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Discriminant/DualizingModuleChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale
public import Mathlib.LinearAlgebra.Span.TensorProduct
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.PiTensorProduct
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule
public import SchemeTheory.DiscriminantsAndDifferents.OpenImmersionOfAway

/-!
# Changing the intermediate algebra of a relative dualizing module

Let `A → F → B` be a finite-open factorization and `D` a finite `F`-algebra in `B`. The algebra `D`
gives the same relative dualizing module `Hom_A(F, A) ⊗_F B ≅ Hom_A(D, A) ⊗_D B`.

## Main definitions

* `DCAG.Discriminant.dualAdjunction`: for a tower `A → F → C`, the `A`-linear dual of `C` is the
  module of `F`-linear maps from `C` to the `A`-linear dual of `F`.
* `DCAG.Discriminant.dualizingModuleCommonChange`: base change of the dual along a pushout square:
  for a tower `A → F → C` with `C` finitely presented over `F`, `B` flat over `F`, and
  `B ⊗_F C ≅ B`, the dual of `C` and the dual of `F` induce the same `B`-module after scalar
  extension.
* `DCAG.Discriminant.finiteAlgebraChangeToF`: computing the relative dualizing module of `F` through
  a larger finite algebra `D` that embeds in the target gives the same `B`-module.
* `DCAG.Discriminant.finiteSubalgebraChangeToF`: the comparison of `finiteAlgebraChangeToF` for a
  finite subalgebra of the target.

## Main results

* `DCAG.Discriminant.finiteOpenFactorization_flat`: the target of a finite-open factorization is
  flat over the intermediate algebra: the induced morphism of spectra is an open immersion.
* `DCAG.Discriminant.isPushout_of_flat_epi_of_injective`: if `B` is flat over `F` and `F → B` is a
  ring epimorphism, then any intermediate algebra `C` with `C → B` injective makes `B ⊗_F C ≅ B`,
  that is, the square `F → B`, `F → C`, `C → B` is a pushout.

## References

* [Stacks Project, Tag 0BT1](https://stacks.math.columbia.edu/tag/0BT1)
-/

@[expose] public section

universe u v w x y

namespace DCAG.Discriminant

open scoped TensorProduct

/-- The module structure of a commutative algebra `C` on the `F`-linear maps out of `C`, given by
precomposition with multiplication. -/
@[instance_reducible]
def dualHomModule
    {F C M : Type*} [CommRing F] [CommRing C] [AddCommGroup M]
    [Algebra F C] [Module F M] : Module C (C →ₗ[F] M) where
  smul c f := f.comp (Algebra.lmul F C c)
  one_smul f := by ext c; change f (1 * c) = f c; rw [one_mul]
  mul_smul a b f := by
    ext c
    change f ((a * b) * c) = f (b * (a * c))
    congr 1; ac_rfl
  smul_zero c := by ext x; change (0 : M) = 0; rfl
  smul_add c f g := by ext x; rfl
  add_smul a b f := by
    ext x
    change f ((a + b) * x) = f (a * x) + f (b * x)
    rw [add_mul, map_add]
  zero_smul f := by ext x; change f (0 * x) = 0; rw [zero_mul, map_zero]

/-- Evaluation characterizes the action of `C` on the `F`-linear maps out of `C`. -/
theorem dualHomModule_smul_apply
    {F C M : Type*} [CommRing F] [CommRing C] [AddCommGroup M]
    [Algebra F C] [Module F M] (c : C) (f : C →ₗ[F] M) (x : C) :
    letI : Module C (C →ₗ[F] M) := dualHomModule
    (c • f) x = f (c * x) := rfl

/-- An `A`-linear form on `C` is linear in the second factor `x : F` of `c * algebraMap F C x`. -/
theorem dual_mul_algebraMap_smul
    {A F C : Type*} [CommRing A] [CommRing F] [CommRing C]
    [Algebra A F] [Algebra A C] [Algebra F C] [IsScalarTower A F C]
    (φ : Module.Dual A C) (c : C) (a : A) (x : F) :
    φ (c * algebraMap F C (a • x)) = a • φ (c * algebraMap F C x) := by
  exact (congrArg (fun y ↦ φ (c * y)) (map_smul (IsScalarTower.toAlgHom A F C) a x)).trans
    ((congrArg φ (mul_smul_comm a c _)).trans (φ.map_smul a _))

/-- Each `F`-linear map from `C` to the `A`-linear dual of `F` comes from a linear form on `C`. -/
theorem exists_dual_apply_mul_algebraMap
    {A F C : Type*} [CommRing A] [CommRing F] [CommRing C]
    [Algebra A F] [Algebra A C] [Algebra F C] [IsScalarTower A F C] :
    letI : Module F (Module.Dual A F) := algebraDualModule A F
    ∀ ψ : C →ₗ[F] Module.Dual A F, ∃ φ : Module.Dual A C,
      ∀ (c : C) (a : F), φ (c * algebraMap F C a) = ψ c a := by
  let : Module F (Module.Dual A F) := algebraDualModule A F
  intro ψ
  have h (c : C) (a x : F) : ψ (algebraMap F C a * c) x = ψ c (a * x) := by
    rw [← Algebra.smul_def, ψ.map_smul, algebraDualModule_smul_apply]
  refine ⟨{ toFun c := ψ c 1, map_add' c d := by rw [map_add, LinearMap.add_apply],
             map_smul' a c := ?_ }, fun c a ↦ ?_⟩
  · rw [← algebraMap_smul F a c, Algebra.smul_def, h, ← Algebra.smul_def, map_smul,
      RingHom.id_apply]
  · change ψ (c * algebraMap F C a) 1 = ψ c a
    rw [mul_comm c, h, mul_one]

/-- For a tower `A → F → C`, the `A`-linear dual of `C` is the module of `F`-linear maps from `C` to
the `A`-linear dual of `F`. -/
noncomputable def dualAdjunction
    {A F C : Type*} [CommRing A] [CommRing F] [CommRing C]
    [Algebra A F] [Algebra A C] [Algebra F C] [IsScalarTower A F C] :
    letI : Module C (Module.Dual A C) := algebraDualModule A C
    letI : Module F (Module.Dual A F) := algebraDualModule A F
    letI : Module C (C →ₗ[F] Module.Dual A F) := dualHomModule
    Module.Dual A C ≃ₗ[C] (C →ₗ[F] Module.Dual A F) := by
  let : Module C (Module.Dual A C) := algebraDualModule A C
  let : Module F (Module.Dual A F) := algebraDualModule A F
  let : Module C (C →ₗ[F] Module.Dual A F) := dualHomModule
  let adj : Module.Dual A C → C →ₗ[F] Module.Dual A F := fun φ ↦
    { toFun := fun c ↦
        { toFun := fun a ↦ φ (c * algebraMap F C a)
          map_add' := fun a b ↦ by rw [map_add, mul_add, map_add]
          map_smul' := dual_mul_algebraMap_smul φ c }
      map_add' := fun c d ↦ LinearMap.ext fun x ↦ by simp [add_mul]
      map_smul' := fun b c ↦ LinearMap.ext fun x ↦ congrArg φ (show
        b • c * algebraMap F C x = c * algebraMap F C (b * x) by
          rw [Algebra.smul_def, map_mul, mul_comm (algebraMap F C b), mul_assoc]) }
  let L : Module.Dual A C →ₗ[C] (C →ₗ[F] Module.Dual A F) :=
    { toFun := adj
      map_add' := fun φ ψ ↦ LinearMap.ext fun c ↦ LinearMap.ext fun a ↦ rfl
      map_smul' := fun d φ ↦ LinearMap.ext fun c ↦ LinearMap.ext fun a ↦
        congrArg φ (mul_assoc d c (algebraMap F C a)).symm }
  refine LinearEquiv.ofBijective L ⟨fun φ ψ h ↦ LinearMap.ext fun c ↦ ?_, fun ψ ↦ ?_⟩
  · simpa [L, adj] using LinearMap.congr_fun (LinearMap.congr_fun h c) 1
  · obtain ⟨φ, hφ⟩ := exists_dual_apply_mul_algebraMap ψ
    exact ⟨φ, LinearMap.ext fun c ↦ LinearMap.ext fun a ↦ hφ c a⟩

/-- The target of a finite-open factorization is flat over the intermediate algebra: the induced
morphism of spectra is an open immersion. -/
theorem finiteOpenFactorization_flat
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    (F : FiniteOpenFactorization.{u, v, w} A B) : Module.Flat F.middle B := by
  let f : F.middle →+* B := algebraMap F.middle B
  let fU : ULift.{max v w} F.middle →+* ULift.{max v w} B :=
    f.ulift.{max v w, max v w}
  have hOpen := specMap_ulift_isOpenImmersion f
    F.isOpenEmbedding_comap F.awayMap_bijective
  let schemeMap := AlgebraicGeometry.Spec.map (CommRingCat.ofHom fU)
  have hFlatScheme : AlgebraicGeometry.Flat schemeMap := inferInstance
  have hFlatRing : RingHom.Flat fU :=
    (AlgebraicGeometry.Flat.SpecMap_iff (f := CommRingCat.ofHom fU)).mp hFlatScheme
  have hf : RingHom.Flat f := (RingHom.Flat.ulift_iff (f := f)).mp hFlatRing
  exact (RingHom.flat_algebraMap_iff (R := F.middle) (S := B)).mp hf

/-- If `B` is flat over `F` and `F → B` is a ring epimorphism, then any intermediate algebra `C`
with `C → B` injective makes `B ⊗_F C ≅ B`, that is, the square `F → B`, `F → C`, `C → B` is a
pushout. -/
theorem isPushout_of_flat_epi_of_injective
    {F B C : Type*} [CommRing F] [CommRing B] [CommRing C]
    [Algebra F B] [Algebra F C] [Algebra C B] [IsScalarTower F C B]
    [Module.Flat F B] [Algebra.IsEpi F B]
    (hinj : Function.Injective (algebraMap C B)) :
    Algebra.IsPushout F B C B := by
  let i : C →ₐ[F] B := IsScalarTower.toAlgHom F C B
  let P : Submodule F B := i.toLinearMap.range
  let eP : C ≃ₗ[F] P :=
    LinearEquiv.ofBijective i.toLinearMap.rangeRestrict
      ⟨fun x y h ↦ hinj (Subtype.ext_iff.mp h), fun x ↦ by
        obtain ⟨c, hc⟩ := x.property
        exact ⟨c, Subtype.ext hc⟩⟩
  let eAdd := TensorProduct.congr (LinearEquiv.refl F B) eP
  let eTensor : B ⊗[F] C ≃ₗ[B] B ⊗[F] P :=
    eAdd.toAddEquiv.toLinearEquiv (by
      intro b z
      induction z using TensorProduct.inductionOn with
      | add x y hx hy => simp only [map_add, hx, hy, smul_add]
      | tmul x y => simp [eAdd, TensorProduct.smul_tmul'])
  let eSpan : B ⊗[F] P ≃ₗ[B] Submodule.span B (P : Set B) := P.tensorEquivSpan B
  have hspan : Submodule.span B (P : Set B) = ⊤ := by
    apply Submodule.eq_top_iff'.2
    intro b
    rw [← mul_one b]
    apply Submodule.smul_mem
    apply Submodule.subset_span
    exact ⟨1, by simp [i]⟩
  let e : B ⊗[F] C ≃ₗ[B] B :=
    eTensor.trans (eSpan.trans ((LinearEquiv.ofEq _ _ hspan).trans Submodule.topEquiv))
  have he (c : C) : e (1 ⊗ₜ[F] c) = algebraMap C B c := by
    simp [e, eTensor, eSpan, eAdd, P, i,
      Submodule.tensorEquivSpan_apply_tmul]
    rfl
  exact Algebra.IsPushout.mk (IsBaseChange.of_equiv e (fun c ↦ he c))

/-- The actions of `F` and `C` on the `F`-linear maps out of `C` form a scalar tower. -/
theorem isScalarTower_dualHomModule
    {F C M : Type*} [CommRing F] [CommRing C] [AddCommGroup M] [Algebra F C] [Module F M] :
    letI : Module C (C →ₗ[F] M) := dualHomModule
    IsScalarTower F C (C →ₗ[F] M) := by
  let : Module C (C →ₗ[F] M) := dualHomModule
  exact ⟨fun f c ψ ↦ LinearMap.ext fun z ↦
    (congrArg ψ (smul_mul_assoc f c z)).trans (ψ.map_smul f (c * z))⟩

/-- Base change of the dual along a pushout square: for a tower `A → F → C` with `C` finitely
presented over `F`, `B` flat over `F`, and `B ⊗_F C ≅ B`, the dual of `C` and the dual of `F` induce
the same `B`-module after scalar extension. -/
noncomputable def dualizingModuleCommonChange
    {A F C B : Type*} [CommRing A] [CommRing F] [CommRing C] [CommRing B]
    [Algebra A F] [Algebra A C] [Algebra F C] [Algebra F B] [Algebra C B]
    [IsScalarTower A F C] [IsScalarTower F C B]
    [Module.Flat F B] [Module.FinitePresentation F C]
    (hpush : Algebra.IsPushout F B C B) :
    letI : Module F (Module.Dual A F) := algebraDualModule A F
    letI : Module C (Module.Dual A C) := algebraDualModule A C
    letI : Module C (C →ₗ[F] Module.Dual A F) := dualHomModule
    letI : Module B (Module.Dual A C ⊗[C] B) :=
      (TensorProduct.comm C (Module.Dual A C) B).toAddEquiv.module B
    letI : Module B (Module.Dual A F ⊗[F] B) :=
      (TensorProduct.comm F (Module.Dual A F) B).toAddEquiv.module B
    (Module.Dual A C ⊗[C] B) ≃ₗ[B] (Module.Dual A F ⊗[F] B) := by
  let : Module F (Module.Dual A F) := algebraDualModule A F
  let : Module C (Module.Dual A C) := algebraDualModule A C
  let : Module C (C →ₗ[F] Module.Dual A F) := dualHomModule
  let : IsScalarTower F C (C →ₗ[F] Module.Dual A F) := isScalarTower_dualHomModule
  let : Module B (Module.Dual A C ⊗[C] B) :=
    (TensorProduct.comm C (Module.Dual A C) B).toAddEquiv.module B
  let : Module B (Module.Dual A F ⊗[F] B) :=
    (TensorProduct.comm F (Module.Dual A F) B).toAddEquiv.module B
  let eSwap₁ : Module.Dual A C ⊗[C] B ≃ₗ[B] B ⊗[C] Module.Dual A C :=
    (TensorProduct.comm C (Module.Dual A C) B).toAddEquiv.toLinearEquiv
      fun _ _ ↦ AddEquiv.apply_symm_apply _ _
  let eAdj : B ⊗[C] Module.Dual A C ≃ₗ[B] B ⊗[C] (C →ₗ[F] Module.Dual A F) :=
    TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl B B) dualAdjunction
  let : Algebra.IsPushout F B C B := hpush
  let eCancel : B ⊗[C] (C →ₗ[F] Module.Dual A F) ≃ₗ[B] B ⊗[F] (C →ₗ[F] Module.Dual A F) :=
    Algebra.IsPushout.cancelBaseChange F B C B (C →ₗ[F] Module.Dual A F)
  let eBase : B ⊗[F] (C →ₗ[F] Module.Dual A F) ≃ₗ[B]
      ((B ⊗[F] C) →ₗ[B] (B ⊗[F] Module.Dual A F)) :=
    (Module.FinitePresentation.isBaseChange_map F C (Module.Dual A F) B).equiv
  let eEval : ((B ⊗[F] C) →ₗ[B] (B ⊗[F] Module.Dual A F)) ≃ₗ[B] (B ⊗[F] Module.Dual A F) :=
    (LinearEquiv.arrowCongr (Algebra.IsPushout.equiv F B C B).toLinearEquiv
      (LinearEquiv.refl B _)).trans (LinearMap.ringLmapEquivSelf B B _)
  let eSwap₂ : Module.Dual A F ⊗[F] B ≃ₗ[B] B ⊗[F] Module.Dual A F :=
    (TensorProduct.comm F (Module.Dual A F) B).toAddEquiv.toLinearEquiv
      fun _ _ ↦ AddEquiv.apply_symm_apply _ _
  exact eSwap₁.trans (eAdj.trans (eCancel.trans (eBase.trans (eEval.trans eSwap₂.symm))))

/-- Computing the relative dualizing module of `F` through a larger finite algebra `D` that embeds
in the target gives the same `B`-module. -/
noncomputable def finiteAlgebraChangeToF
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A]
    (F : FiniteOpenFactorization.{u, v, w} A B)
    {D : Type*} [CommRing D] [Algebra A D] [Algebra D B]
    [IsScalarTower A D B]
    (hfin : Module.Finite A D) (r : F.middle →ₐ[A] D)
    (hcomp : (IsScalarTower.toAlgHom A D B).comp r =
      IsScalarTower.toAlgHom A F.middle B)
    (hinj : Function.Injective (algebraMap D B)) :
    letI : Algebra F.middle D := r.toAlgebra
    letI : IsScalarTower A F.middle D := IsScalarTower.of_algebraMap_eq' (by
      ext a
      change algebraMap A D a = r (algebraMap A F.middle a)
      exact (r.commutes a).symm)
    letI : IsScalarTower F.middle D B := IsScalarTower.of_algebraMap_eq (by
      intro a
      have hh := congrArg (fun f : F.middle →ₐ[A] B ↦ f a) hcomp
      change algebraMap F.middle B a = algebraMap D B (r a)
      exact hh.symm)
    letI : Module D (Module.Dual A D) := algebraDualModule A D
    letI : Module B (Module.Dual A D ⊗[D] B) :=
      (TensorProduct.comm D (Module.Dual A D) B).toAddEquiv.module B
    Module.Dual A D ⊗[D] B ≃ₗ[B] dualizingModule F := by
  let : Algebra F.middle D := r.toAlgebra
  let : IsScalarTower A F.middle D := IsScalarTower.of_algebraMap_eq' (by
    ext a
    change algebraMap A D a = r (algebraMap A F.middle a)
    exact (r.commutes a).symm)
  let : IsScalarTower F.middle D B := IsScalarTower.of_algebraMap_eq (by
    intro a
    have hh := congrArg (fun f : F.middle →ₐ[A] B ↦ f a) hcomp
    change algebraMap F.middle B a = algebraMap D B (r a)
    exact hh.symm)
  let : Module.Flat F.middle B := finiteOpenFactorization_flat F
  let : Algebra.IsEpi F.middle B := isEpi_of_finiteOpenFactorization F
  let : Module.Finite A D := hfin
  let : Module.Finite F.middle D :=
    Module.Finite.of_restrictScalars_finite A F.middle D
  let : IsNoetherianRing F.middle := IsNoetherianRing.of_finite A F.middle
  let : Module.FinitePresentation F.middle D :=
    Module.finitePresentation_of_finite F.middle D
  have hTower : IsScalarTower F.middle D B := inferInstance
  let : IsScalarTower F.middle D B := hTower
  have hpush : Algebra.IsPushout F.middle B D B := by
    let : IsScalarTower F.middle D B := hTower
    exact @isPushout_of_flat_epi_of_injective F.middle B D
      inferInstance inferInstance inferInstance inferInstance inferInstance inferInstance
      hTower inferInstance inferInstance hinj
  exact dualizingModuleCommonChange (A := A) hpush

/-- The comparison of `finiteAlgebraChangeToF` for a finite subalgebra of the target. -/
noncomputable def finiteSubalgebraChangeToF
    {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
    [IsNoetherianRing A]
    (F : FiniteOpenFactorization.{u, v, w} A B)
    (C : Subalgebra A B) (r : F.middle →ₐ[A] C)
    (hcomp : C.val.comp r = IsScalarTower.toAlgHom A F.middle B)
    (hfin : Module.Finite A C) :
    letI : Algebra F.middle C := r.toAlgebra
    letI : Algebra C B := C.val.toAlgebra
    letI : Module C (Module.Dual A C) := algebraDualModule A C
    letI : Module B (Module.Dual A C ⊗[C] B) :=
      (TensorProduct.comm C (Module.Dual A C) B).toAddEquiv.module B
    letI : IsScalarTower A F.middle C := IsScalarTower.of_algebraMap_eq' (by
      ext a
      rw [RingHom.algebraMap_toAlgebra]
      exact congrArg Subtype.val (r.commutes a).symm)
    letI : IsScalarTower F.middle C B := IsScalarTower.of_algebraMap_eq (by
      intro a
      rw [RingHom.algebraMap_toAlgebra, RingHom.algebraMap_toAlgebra]
      have hh := congrArg (fun f : F.middle →ₐ[A] B ↦ f a) hcomp
      simpa using hh.symm)
    Module.Dual A C ⊗[C] B ≃ₗ[B] dualizingModule F :=
  finiteAlgebraChangeToF F hfin r hcomp Subtype.val_injective

end DCAG.Discriminant
