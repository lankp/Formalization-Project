/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Tor.TensorShortComplex
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.ConormalCycle

/-!
# The low degree exact sequence of an extension

Let `A → R` be a surjection of commutative `k`-algebras with kernel `I`, given as an extension
`P : Algebra.Extension k R`, with `A` and `R` projective over `k`.  Tensoring the exact sequence
`0 → I → A → R → 0` over `A` with the bar resolution `Q` of `R` gives the exact sequence
$$0 \to \operatorname{Tor}^A_1(R, R) \to I \otimes_A R \to R \to R \otimes_A R \to 0$$
of [Lan26l, Remark 4.3], in which $I \otimes_A R \to R$ is zero; hence
$H_1(R \otimes_A Q) \cong I \otimes_A R \cong I / I^2$.

## Main definitions

* `DCAG.CompleteIntersection.kerShortComplex`: the sequence `0 → I → A → R → 0`.
* `DCAG.CompleteIntersection.kerTensorToCotangent`: the map `I ⊗[A] R → I / I ^ 2`.
* `DCAG.CompleteIntersection.homologyOneToCotangent`: the map
  $H_1(R \otimes_A Q) \to I / I^2$.

## Main results

* `DCAG.CompleteIntersection.kerShortComplex_f_whiskerRight_eq_zero`: `I ⊗[A] R → R` is
  zero.
* `DCAG.CompleteIntersection.homologyOneToCotangent_bijective`: this map is bijective.
* `DCAG.CompleteIntersection.homologyOneToCotangent_class`: the class of the cycle
  $1 \otimes (1 \otimes i \otimes 1)$ is sent to the class of `i`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat

variable {k R : Type u} [CommRing k] [CommRing R] [Algebra k R] (P : Algebra.Extension.{u} k R)

/-- The short exact sequence `0 → I → A → R → 0` of `A`-modules of an extension `A → R` with
kernel `I`. -/
def kerShortComplex : ShortComplex (ModuleCat.{u} P.Ring) where
  X₁ := ModuleCat.of P.Ring P.ker
  X₂ := ModuleCat.of P.Ring P.Ring
  X₃ := ModuleCat.of P.Ring R
  f := ModuleCat.ofHom P.ker.subtype
  g := ModuleCat.ofHom (Algebra.linearMap P.Ring R)
  zero := ModuleCat.hom_ext (LinearMap.ext fun x : P.ker ↦
    (RingHom.mem_ker (f := algebraMap P.Ring R)).1 x.2)

/-- The sequence `0 → I → A → R → 0` is short exact. -/
lemma kerShortComplex_shortExact : (kerShortComplex P).ShortExact where
  exact := (ShortComplex.moduleCat_exact_iff _).2 fun x hx ↦ ⟨⟨x, RingHom.mem_ker.2 hx⟩, rfl⟩
  mono_f := (ModuleCat.mono_iff_injective _).2 Subtype.coe_injective
  epi_g := (ModuleCat.epi_iff_surjective _).2 P.algebraMap_surjective

/-- The `A`-module `R` in the form in which the bar resolution resolves it: `R` over
`A ⊗[k] R`, restricted to `A` along the first inclusion.  It is an abbreviation so that it is
recognized as the module resolved by `extensionBarResolutionRestrict`. -/
abbrev extensionModuleRestrict : ModuleCat.{u} P.Ring :=
  (restrictScalars.{u, u, u}
    (Algebra.TensorProduct.includeLeftRingHom : P.Ring →+* P.Ring ⊗[k] R)).obj (extensionModule P)

/-- The kernel `I` of `A → R` annihilates the `A`-module `R`. -/
lemma ker_smul_extensionModuleRestrict (i : P.ker) (n : extensionModuleRestrict P) :
    (i : P.Ring) • n = 0 := by
  apply (extensionModuleEquiv P).injective
  exact (extensionModuleEquiv_includeLeft_smul P i n).trans
    ((by rw [Algebra.smul_def, RingHom.mem_ker.1 i.2, zero_mul] :
      (i : P.Ring) • extensionModuleEquiv P n = 0).trans (map_zero (extensionModuleEquiv P)).symm)

/-- The morphism `I ⊗[A] R → A ⊗[A] R` is zero: its image is the image of `I` in `R`. -/
lemma kerShortComplex_f_whiskerRight_eq_zero :
    (kerShortComplex P).f ▷ extensionModuleRestrict P = 0 := by
  refine ModuleCat.MonoidalCategory.tensor_ext fun (i : P.ker) n ↦ ?_
  have h : ((i : P.Ring) ⊗ₜ[P.Ring] n : P.Ring ⊗[P.Ring] extensionModuleRestrict P) = 0 := by
    rw [← mul_one (i : P.Ring), ← smul_eq_mul, TensorProduct.smul_tmul,
      ker_smul_extensionModuleRestrict, TensorProduct.tmul_zero]
  exact (ModuleCat.MonoidalCategory.whiskerRight_apply _ _ _ _).trans h

/-- The unit of `R` as an element of the `A`-module `R`. -/
def extensionModuleRestrictOne : extensionModuleRestrict P :=
  (extensionModuleEquiv P).symm 1

/-- The isomorphism between `R`, restricted from `A ⊗[k] R` to `A`, and the `A`-module `R` sends the
unit to `1`. -/
@[simp]
lemma extensionModuleRestrictIso_hom_extensionModuleRestrictOne :
    (extensionModuleRestrictIso P).hom (extensionModuleRestrictOne P) = (1 : R) :=
  (extensionModuleRestrictIso_hom_apply P ((extensionModuleEquiv P).symm 1)).trans
    ((extensionModuleEquiv P).apply_symm_apply 1)

/-- The `A`-linear map `I ⊗[A] R → I / I ^ 2`, `i ⊗ r ↦ r • [i]`: Mathlib's
`Algebra.Extension.cotangentEquiv` after exchanging the two factors. -/
def kerTensorToCotangent :
    P.ker ⊗[P.Ring] extensionModuleRestrict P →ₗ[P.Ring] P.Cotangent :=
  P.cotangentEquiv.toLinearMap.restrictScalars P.Ring ∘ₗ
    ((TensorProduct.congr (LinearEquiv.refl P.Ring P.ker)
      (extensionModuleRestrictIso P).toLinearEquiv).trans
        (TensorProduct.comm P.Ring P.ker R)).toLinearMap

/-- The map `I ⊗[A] R → I / I ^ 2` sends `i ⊗ r` to `r` times the class of `i`. -/
lemma kerTensorToCotangent_tmul (i : P.ker) (n : extensionModuleRestrict P) :
    kerTensorToCotangent P (i ⊗ₜ[P.Ring] n) =
      extensionModuleEquiv P n • Algebra.Extension.Cotangent.mk i :=
  congrArg (fun r : R ↦ r • Algebra.Extension.Cotangent.mk i)
    (extensionModuleRestrictIso_hom_apply P n)

/-- The map `I ⊗[A] R → I / I ^ 2` sends `i ⊗ 1` to the class of `i`. -/
lemma kerTensorToCotangent_tmul_one (i : P.ker) :
    kerTensorToCotangent P (i ⊗ₜ[P.Ring] extensionModuleRestrictOne P) =
      Algebra.Extension.Cotangent.mk i :=
  (kerTensorToCotangent_tmul P i _).trans (by
    rw [extensionModuleRestrictOne, AddEquiv.apply_symm_apply, one_smul])

/-- The map `I ⊗[A] R → I / I ^ 2` is bijective, by Mathlib's
`Algebra.Extension.cotangentEquiv`. -/
lemma kerTensorToCotangent_bijective : Function.Bijective (kerTensorToCotangent P) :=
  P.cotangentEquiv.bijective.comp
    ((TensorProduct.congr (LinearEquiv.refl P.Ring P.ker)
      (extensionModuleRestrictIso P).toLinearEquiv).trans
        (TensorProduct.comm P.Ring P.ker R)).bijective

variable [Module.Projective k P.Ring] [Module.Projective k R]

/-- The sequence `0 → I → A → R → 0` tensored over `A` with the bar resolution of `R`: a short
exact sequence of chain complexes of `A`-modules.  It is an abbreviation of
`ModuleCat.tensorShortComplex`. -/
abbrev kerTensorBarShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} P.Ring) ℕ) :=
  tensorShortComplex (kerShortComplex P) (extensionBarResolutionRestrict P).complex

/-- The sequence `0 → I → A → R → 0` tensored with the bar resolution of `R` is short exact. -/
lemma kerTensorBarShortComplex_shortExact : (kerTensorBarShortComplex P).ShortExact :=
  tensorShortComplex_shortExact (kerShortComplex_shortExact P) _

/-- The connecting homomorphism $H_1(R \otimes_A Q) \to H_0(I \otimes_A Q)$, for `Q` the bar
resolution of `R`, is an isomorphism. -/
instance instIsIsoδKerTensorBarShortComplex :
    IsIso ((kerTensorBarShortComplex_shortExact P).δ 1 0 rfl) :=
  have : Module.Flat P.Ring (kerShortComplex P).X₂ :=
    inferInstanceAs (Module.Flat P.Ring P.Ring)
  isIso_δ_tensorShortComplex (kerShortComplex_shortExact P) (extensionBarResolutionRestrict P)
    (kerShortComplex_f_whiskerRight_eq_zero P)

/-- The map $H_1(R \otimes_A Q) \to I / I ^ 2$, for `Q` the bar resolution of `R`: the connecting
homomorphism to $H_0(I \otimes_A Q) \cong I \otimes_A R$ followed by `i ⊗ r ↦ r • [i]`. -/
def homologyOneToCotangent :
    (kerTensorBarShortComplex P).X₃.homology 1 →ₗ[P.Ring] P.Cotangent :=
  kerTensorToCotangent P ∘ₗ
    ((kerTensorBarShortComplex_shortExact P).δ 1 0 rfl ≫
      (extensionBarResolutionRestrict P).homologyZeroToObj
        (tensorLeft (kerShortComplex P).X₁)).hom

/-- The map $H_1(R \otimes_A Q) \to I / I ^ 2$ is bijective. -/
lemma homologyOneToCotangent_bijective : Function.Bijective (homologyOneToCotangent P) := by
  have h2 : IsIso ((extensionBarResolutionRestrict P).homologyZeroToObj
      (tensorLeft (kerShortComplex P).X₁)) :=
    inferInstance
  exact (kerTensorToCotangent_bijective P).comp
    (((ConcreteCategory.isIso_iff_bijective _).1 h2).comp
      ((ConcreteCategory.isIso_iff_bijective _).1 (instIsIsoδKerTensorBarShortComplex P)))

/-! ### The class of the cycle `1 ⊗ i ⊗ 1` -/

/-- The element `1 ⊗ 1` of degree `0` of the bar resolution of `R` over `A ⊗[k] R`. -/
def extensionBarZero : (extendScalars.{u, u, u} (extensionTensorRight P)).obj
    (barResolutionObj (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
      (B := P.Ring)).toRingHom (diagonalModule k P.Ring) 1) :=
  ExtendScalars.mk (extensionTensorRight P) 1 (barZero k P.Ring 1)

/-- The element $1 \otimes a \otimes 1$ of degree `1` of the bar resolution of `R` over
`A ⊗[k] R`. -/
def extensionBarOne (a : P.Ring) : (extendScalars.{u, u, u} (extensionTensorRight P)).obj
    (barResolutionObj (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
      (B := P.Ring)).toRingHom (diagonalModule k P.Ring) 2) :=
  ExtendScalars.mk (extensionTensorRight P) 1 (barOne k P.Ring 1 (a ⊗ₜ[k] 1))

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- In the bar resolution of `R`, the differential of $1 \otimes i \otimes 1$ is $i \otimes 1$,
for `i` in the kernel of `A → R`. -/
lemma extendScalars_map_barD_one_extensionBarOne (i : P.ker) :
    (extendScalars.{u, u, u} (extensionTensorRight P)).map
        ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
          (A := P.Ring) (B := P.Ring)).toRingHom).barD (diagonalModule k P.Ring) 1)
        (extensionBarOne P i) =
      (Algebra.TensorProduct.includeLeftRingHom (i : P.Ring) : P.Ring ⊗[k] R) •
        extensionBarZero P := by
  have h₀ : extensionTensorRight P ((i : P.Ring) ⊗ₜ[k] 1) - extensionTensorRight P (1 ⊗ₜ[k] i) =
      Algebra.TensorProduct.includeLeftRingHom (i : P.Ring) * 1 := by
    rw [extensionTensorRight_tmul, extensionTensorRight_tmul, RingHom.mem_ker.1 i.2, map_one,
      TensorProduct.tmul_zero, sub_zero, mul_one, Algebra.TensorProduct.includeLeftRingHom_apply]
  rw [extensionBarOne, extendScalars_map_barD_one_mk_barOne, h₀, extensionBarZero,
    ExtendScalars.smul_mk]

/-- The differential of degree one of the bar resolution of `R`, as a resolution over `A`. -/
lemma extensionBarResolutionRestrict_d_one_zero_apply
    (t : (extensionBarResolutionRestrict P).complex.X 1) :
    (extensionBarResolutionRestrict P).complex.d 1 0 t =
      (extendScalars.{u, u, u} (extensionTensorRight P)).map
        ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
          (A := P.Ring) (B := P.Ring)).toRingHom).barD (diagonalModule k P.Ring) 1) t :=
  congrArg (fun ψ ↦ (extendScalars.{u, u, u} (extensionTensorRight P)).map ψ t)
    (barResolution_d (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring)
      (B := P.Ring)).toRingHom (diagonalModule k P.Ring) 0)

/-- In the bar resolution of `R` over `A`, the differential of $1 \otimes i \otimes 1$ is
`i • (1 ⊗ 1)`, for `i` in the kernel of `A → R`. -/
lemma extensionBarResolutionRestrict_d_extensionBarOne (i : P.ker) :
    (extensionBarResolutionRestrict P).complex.d 1 0 (extensionBarOne P i) =
      (i : P.Ring) • (show (extensionBarResolutionRestrict P).complex.X 0 from
        extensionBarZero P) :=
  (extensionBarResolutionRestrict_d_one_zero_apply P _).trans
    (extendScalars_map_barD_one_extensionBarOne P i)

/-- The cycle $1 \otimes (1 \otimes i \otimes 1)$ of degree `1` of `R ⊗[A] Q`, for `Q` the bar
resolution of `R` and `i` in the kernel of `A → R`. -/
def tensorExtensionBarOne (i : P.ker) : (kerTensorBarShortComplex P).X₃.X 1 :=
  (1 : R) ⊗ₜ[P.Ring] (show (extensionBarResolutionRestrict P).complex.X 1 from
    extensionBarOne P i)

/-- The element `i ⊗ (1 ⊗ 1)` of degree `0` of `I ⊗[A] Q`. -/
def kerTensorExtensionBarZero (i : P.ker) : (kerTensorBarShortComplex P).X₁.X 0 :=
  i ⊗ₜ[P.Ring] (show (extensionBarResolutionRestrict P).complex.X 0 from extensionBarZero P)

/-- The element $1 \otimes (1 \otimes i \otimes 1)$ of `R ⊗[A] Q` is a cycle. -/
lemma d_tensorExtensionBarOne (i : P.ker) :
    (kerTensorBarShortComplex P).X₃.d 1 0 (tensorExtensionBarOne P i) = 0 := by
  have h : ((i : P.Ring) • (1 : R)) ⊗ₜ[P.Ring]
      (show (extensionBarResolutionRestrict P).complex.X 0 from extensionBarZero P) =
        (0 : R ⊗[P.Ring] (extensionBarResolutionRestrict P).complex.X 0) := by
    rw [Algebra.smul_def, RingHom.mem_ker.1 i.2, zero_mul, TensorProduct.zero_tmul]
  exact ((congrArg (fun t ↦ (1 : R) ⊗ₜ[P.Ring] t)
    (extensionBarResolutionRestrict_d_extensionBarOne P i)).trans
      (TensorProduct.smul_tmul _ _ _).symm).trans h

/-- The connecting homomorphism sends the class of $1 \otimes (1 \otimes i \otimes 1)$ to the
class of `i ⊗ (1 ⊗ 1)`. -/
lemma δ_class_tensorExtensionBarOne (i : P.ker) :
    (kerTensorBarShortComplex_shortExact P).δ 1 0 rfl
        ((kerTensorBarShortComplex P).X₃.moduleCatHomologyClass 2 1 0 (by simp) (by simp)
          ⟨tensorExtensionBarOne P i, d_tensorExtensionBarOne P i⟩) =
      (kerTensorBarShortComplex P).X₁.moduleCatHomologyClass 1 0 0 (by simp) (by simp)
        ⟨kerTensorExtensionBarZero P i, LinearMap.mem_ker.2
          (congrArg (fun ψ : (kerTensorBarShortComplex P).X₁.X 0 ⟶ _ ↦
            ψ.hom (kerTensorExtensionBarZero P i))
              (HomologicalComplex.shape _ 0 0 (by simp)))⟩ := by
  refine (kerTensorBarShortComplex_shortExact P).δ_moduleCatHomologyClass 1 0 rfl 2 0 (by simp)
    (by simp) _ ((1 : P.Ring) ⊗ₜ[P.Ring]
      (show (extensionBarResolutionRestrict P).complex.X 1 from extensionBarOne P i)) ?_ _ ?_
  · exact congrArg (fun r : R ↦ r ⊗ₜ[P.Ring]
      (show (extensionBarResolutionRestrict P).complex.X 1 from extensionBarOne P i))
        (map_one (algebraMap P.Ring R))
  · have h : ((i : P.Ring) • (1 : P.Ring)) ⊗ₜ[P.Ring]
        (show (extensionBarResolutionRestrict P).complex.X 0 from extensionBarZero P) =
          ((i : P.Ring) ⊗ₜ[P.Ring] (show (extensionBarResolutionRestrict P).complex.X 0 from
            extensionBarZero P) :
              P.Ring ⊗[P.Ring] (extensionBarResolutionRestrict P).complex.X 0) := by
      rw [smul_eq_mul, mul_one]
    exact (((congrArg (fun t ↦ (1 : P.Ring) ⊗ₜ[P.Ring] t)
      (extensionBarResolutionRestrict_d_extensionBarOne P i)).trans
        (TensorProduct.smul_tmul _ _ _).symm).trans h).symm

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The augmentation of the bar resolution of `A`, after extension to `A ⊗[k] R`, sends `1 ⊗ 1`
to `1 ⊗ 1`. -/
lemma extendScalars_map_barD_zero_extensionBarZero :
    (extendScalars.{u, u, u} (extensionTensorRight P)).map
        ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
          (A := P.Ring) (B := P.Ring)).toRingHom).barD (diagonalModule k P.Ring) 0)
        (extensionBarZero P) =
      ExtendScalars.mk (extensionTensorRight P) 1 ((diagonalModuleEquiv k P.Ring).symm 1) :=
  (ExtendScalars.map_mk _ _ 1 _).trans (congrArg (ExtendScalars.mk (extensionTensorRight P) 1)
    ((barD_zero_barZero k P.Ring 1).trans
      (congrArg (diagonalModuleEquiv k P.Ring).symm (map_one _))))

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The isomorphism `(A ⊗[k] R) ⊗[A ⊗[k] A] A ≅ R` sends `x ⊗ a` to the product of the images of `x`
and `a` in `R`. -/
lemma extendScalarsDiagonalModuleToExtensionModule_mk (x : P.Ring ⊗[k] R)
    (a : diagonalModule k P.Ring) :
    extensionModuleEquiv P (extendScalarsDiagonalModuleToExtensionModule P
        (ExtendScalars.mk (extensionTensorRight P) x a)) =
      Algebra.TensorProduct.lmul' k (S := R) (extensionTensorLeft P x) *
        algebraMap P.Ring R (diagonalModuleEquiv k P.Ring a) := by
  rw [extendScalarsDiagonalModuleToExtensionModule, ExtendScalars.homEquiv_symm_mk]
  exact extensionModuleEquiv_smul P x _

omit [Module.Projective k P.Ring] [Module.Projective k R] in
/-- The isomorphism `(A ⊗[k] R) ⊗[A ⊗[k] A] A ≅ R` sends `1 ⊗ 1` to `1`. -/
lemma extendScalarsDiagonalModuleToExtensionModule_mk_one :
    extendScalarsDiagonalModuleToExtensionModule P
        (ExtendScalars.mk (extensionTensorRight P) 1 ((diagonalModuleEquiv k P.Ring).symm 1)) =
      (extensionModuleEquiv P).symm 1 := by
  apply (extensionModuleEquiv P).injective
  rw [extendScalarsDiagonalModuleToExtensionModule_mk, map_one, map_one, one_mul,
    AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, map_one]

/-- The augmentation of the bar resolution of `R` sends `1 ⊗ 1` to `1`. -/
lemma extensionBarResolutionRestrict_π_f_zero_extensionBarZero :
    (extensionBarResolutionRestrict P).π.f 0
        (show (extensionBarResolutionRestrict P).complex.X 0 from extensionBarZero P) =
      extensionModuleRestrictOne P :=
  (congrArg (extendScalarsDiagonalModuleToExtensionModule P)
    ((congrArg (fun ψ ↦ (extendScalars.{u, u, u} (extensionTensorRight P)).map ψ
      (extensionBarZero P)) (barResolutionAugmentation_f_zero
        (Algebra.TensorProduct.includeRight (R := k) (A := P.Ring) (B := P.Ring)).toRingHom
        (diagonalModule k P.Ring))).trans (extendScalars_map_barD_zero_extensionBarZero P))).trans
      (extendScalarsDiagonalModuleToExtensionModule_mk_one P)

/-- The map $H_1(R \otimes_A Q) \to I / I ^ 2$ unfolded. -/
lemma homologyOneToCotangent_apply (c : (kerTensorBarShortComplex P).X₃.homology 1) :
    homologyOneToCotangent P c = kerTensorToCotangent P
      ((extensionBarResolutionRestrict P).homologyZeroToObj (tensorLeft (kerShortComplex P).X₁)
        ((kerTensorBarShortComplex_shortExact P).δ 1 0 rfl c)) :=
  rfl

/-- The map $H_1(R \otimes_A Q) \to I / I ^ 2$ sends the class of the cycle
$1 \otimes (1 \otimes i \otimes 1)$ to the class of `i`. -/
theorem homologyOneToCotangent_class (i : P.ker) :
    homologyOneToCotangent P
        ((kerTensorBarShortComplex P).X₃.moduleCatHomologyClass 2 1 0 (by simp) (by simp)
          ⟨tensorExtensionBarOne P i, d_tensorExtensionBarOne P i⟩) =
      Algebra.Extension.Cotangent.mk i := by
  rw [homologyOneToCotangent_apply, δ_class_tensorExtensionBarOne]
  exact (congrArg (kerTensorToCotangent P)
    (((extensionBarResolutionRestrict P).homologyZeroToObj_moduleCatHomologyClass
      (tensorLeft (kerShortComplex P).X₁) ⟨kerTensorExtensionBarZero P i, _⟩).trans
        (congrArg (fun t ↦ i ⊗ₜ[P.Ring] t)
          (extensionBarResolutionRestrict_π_f_zero_extensionBarZero P)))).trans
            (kerTensorToCotangent_tmul_one P i)

end DCAG.CompleteIntersection
