/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Resolution.BarResolution
public import Preliminaries.Tags.Attribute
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBimodule

/-!
# The two-sided bar resolution of the diagonal bimodule

Let `k` be a commutative ring and `A` a commutative `k`-algebra that is projective as a
`k`-module (for instance `k` a field).  The two-sided bar resolution of `A`
([Wei94, §8.6.12]) is the bar resolution of the diagonal bimodule `A` relative to the second
inclusion `ι₂ : A → A ⊗[k] A`: a resolution of `A` by projective `A ⊗[k] A`-modules.  Its terms are
the iterated extensions of scalars `B₀ = (A ⊗[k] A) ⊗[A] A` and `Bₙ₊₁ = (A ⊗[k] A) ⊗[A] Bₙ` along
`ι₂`; the term `Bₙ` is the `(n + 2)`-fold tensor power of `A` over `k`
(`TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBarTerms`),
and `barZero`, `barOne` and `barTwo` give
its elements for `n ≤ 2`.

## Main definitions

* `DCAG.CompleteIntersection.diagonalBarResolution`: the two-sided bar resolution of
  `A`, as a projective resolution of the diagonal bimodule.

## Main results

* `DCAG.CompleteIntersection.barD_one_barOne`,
  `DCAG.CompleteIntersection.barD_two_barTwo`: the differentials in degrees one and two
  on elements.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Remark 4.3.
* [Wei94] C. A. Weibel, *An introduction to homological algebra*, §8.6.12.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

variable (k A : Type u) [CommRing k] [CommRing A] [Algebra k A]

set_option quotPrecheck false in
/-- The second inclusion `A → A ⊗[k] A`. -/
local notation "ι₂" =>
  (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom

/-- The exchange of the two factors of `A ⊗[k] A` turns the multiplication by `a` on the left factor
into the multiplication by `1 ⊗ a`. -/
lemma comm_smul_eq_one_tmul_mul (a : A) (x : A ⊗[k] A) :
    TensorProduct.comm k A A (a • x) = (1 ⊗ₜ[k] a) * TensorProduct.comm k A A x := by
  induction x using TensorProduct.inductionOn with
  | tmul b c => simp [TensorProduct.smul_tmul', mul_comm]
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, mul_add]

/-- The swap of the two factors, as an `A`-linear equivalence from `A ⊗[k] A` with `A` acting on
the first factor to `A ⊗[k] A` with `A` acting through the second inclusion. -/
def tensorCommRestrictIncludeRight :
    (A ⊗[k] A) ≃ₗ[A]
      (ModuleCat.restrictScalars.{u, u, u} ι₂).obj (ModuleCat.of (A ⊗[k] A) (A ⊗[k] A)) :=
  LinearEquiv.ofBijective
    (({ toFun := fun x ↦ TensorProduct.comm k A A x
        map_add' := map_add _
        map_smul' := comm_smul_eq_one_tmul_mul k A }) :
      (A ⊗[k] A) →ₗ[A]
        (ModuleCat.restrictScalars.{u, u, u} ι₂).obj (ModuleCat.of (A ⊗[k] A) (A ⊗[k] A)))
    (TensorProduct.comm k A A).bijective

/-- If `A` is projective over `k`, then `A ⊗[k] A` is projective over `A` acting through the
second inclusion. -/
instance instProjectiveRestrictScalarsIncludeRight [Module.Projective k A] :
    Projective ((ModuleCat.restrictScalars.{u, u, u} ι₂).obj
      (ModuleCat.of (A ⊗[k] A) (A ⊗[k] A))) :=
  have := Module.Projective.of_equiv (tensorCommRestrictIncludeRight k A)
  ModuleCat.projective_of_categoryTheory_projective _

/-- The diagonal bimodule `A`, over `A` acting through the second inclusion, is the module `A`. -/
def restrictIncludeRightDiagonalModuleIso :
    (ModuleCat.restrictScalars.{u, u, u} ι₂).obj (diagonalModule k A) ≅ ModuleCat.of A A :=
  ((ModuleCat.restrictScalarsId'App (RingHom.id A) rfl (ModuleCat.of A A)).symm ≪≫
    ModuleCat.restrictScalarsComp'App ι₂ (Algebra.TensorProduct.lmul' k (S := A)).toRingHom
      (RingHom.id A)
      (congrArg (fun φ : A →ₐ[k] A ↦ φ.toRingHom)
        Algebra.TensorProduct.lmul'_comp_includeRight).symm
      (ModuleCat.of A A)).symm

/-- The diagonal bimodule `A` is projective over `A` acting through the second inclusion. -/
instance instProjectiveRestrictScalarsIncludeRightDiagonalModule :
    Projective ((ModuleCat.restrictScalars.{u, u, u} ι₂).obj (diagonalModule k A)) :=
  Projective.of_iso (restrictIncludeRightDiagonalModuleIso k A).symm
    (ModuleCat.projective_of_free (Module.Free.chooseBasis A A))

/-- The two-sided bar resolution of a `k`-algebra `A` that is projective over `k`: the bar
resolution of the diagonal bimodule `A` relative to the second inclusion `A → A ⊗[k] A`, a
resolution of `A` by projective `A ⊗[k] A`-modules.  Its terms are `B₀ = (A ⊗[k] A) ⊗[A] A` and
`Bₙ₊₁ = (A ⊗[k] A) ⊗[A] Bₙ`. -/
def diagonalBarResolution [Module.Projective k A] : ProjectiveResolution (diagonalModule k A) :=
  ModuleCat.barProjectiveResolution ι₂ (diagonalModule k A)

/-- For `A` projective over `k`, the complex of the two-sided bar resolution of `A` is the bar
resolution of the diagonal bimodule relative to the second inclusion `A → A ⊗[k] A`. -/
lemma diagonalBarResolution_complex [Module.Projective k A] :
    (diagonalBarResolution k A).complex = ModuleCat.barResolution ι₂ (diagonalModule k A) :=
  ModuleCat.barProjectiveResolution_complex ι₂ (diagonalModule k A)

/-- For `A` projective over `k`, the augmentation of the two-sided bar resolution of `A` is the
augmentation of the bar resolution of the diagonal bimodule relative to the second inclusion
`A → A ⊗[k] A`. -/
lemma diagonalBarResolution_π [Module.Projective k A] :
    (diagonalBarResolution k A).π =
      ModuleCat.barResolutionAugmentation ι₂ (diagonalModule k A) :=
  ModuleCat.barProjectiveResolution_π ι₂ (diagonalModule k A)

/-- **Remark 4.3** (`rmk:bar_notation`), the terms of the bar resolution are free: the terms of the
two-sided bar resolution of `A` are free `A ⊗[k] A`-modules if `A` is free over `k`, for example if
`k` is a field.

Source statement: "Since $k$ is a field, the bar resolution has terms $A^{\otimes_k(n+2)}$ in
homological degree $n\geq0$, which are free $A\otimes_k A$-modules." -/
@[paper Lan26l "rmk:bar_notation" "(freeness of the bar resolution)"]
theorem free_diagonalBarResolution_X [Module.Free k A] (n : ℕ) :
    Module.Free (A ⊗[k] A) ((diagonalBarResolution k A).complex.X n) :=
  haveI : Module.Free A ((ModuleCat.restrictScalars.{u, u, u} ι₂).obj
      (ModuleCat.of (A ⊗[k] A) (A ⊗[k] A))) := .of_equiv (tensorCommRestrictIncludeRight k A)
  haveI : Module.Free A ((ModuleCat.restrictScalars.{u, u, u} ι₂).obj (diagonalModule k A)) :=
    .of_equiv (restrictIncludeRightDiagonalModuleIso k A).toLinearEquiv.symm
  diagonalBarResolution_complex k A ▸ ModuleCat.free_barResolution_X ι₂ (diagonalModule k A) n

/-! ### Elements in low degrees -/

open ModuleCat

/-- The element `x` of the term `A ⊗[k] A` of degree `0` of the two-sided bar resolution. -/
def barZero (x : A ⊗[k] A) : barResolutionObj ι₂ (diagonalModule k A) 1 :=
  ExtendScalars.mk ι₂ x
    (show (restrictScalars.{u, u, u} ι₂).obj (diagonalModule k A) from
      (diagonalModuleEquiv k A).symm 1)

/-- The element `x • (1 ⊗ y)` of the term of degree `1` of the two-sided bar resolution, for
`x, y : A ⊗[k] A`; for `x = a₀ ⊗ 1` and `y = a₁ ⊗ a₂` it is `a₀ ⊗ a₁ ⊗ a₂`. -/
def barOne (x y : A ⊗[k] A) : barResolutionObj ι₂ (diagonalModule k A) 2 :=
  ExtendScalars.mk ι₂ x
    (show (restrictScalars.{u, u, u} ι₂).obj (barResolutionObj ι₂ (diagonalModule k A) 1) from
      barZero k A y)

/-- The augmentation of the two-sided bar resolution is the multiplication `a ⊗ b ↦ a b`. -/
lemma barD_zero_barZero (x : A ⊗[k] A) :
    (extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k A) 0 (barZero k A x) =
      (diagonalModuleEquiv k A).symm (Algebra.TensorProduct.lmul' k (S := A) x) := by
  rw [barZero, extendRestrictScalarsAdj_barD_zero_mk]
  apply (diagonalModuleEquiv k A).injective
  simp

/-- The elements `barZero k A y` of degree zero of the two-sided bar resolution are linear in `y`
over `A ⊗[k] A`: `x • barZero k A y = barZero k A (x * y)`. -/
lemma smul_barZero (x y : A ⊗[k] A) : x • barZero k A y = barZero k A (x * y) :=
  ExtendScalars.smul_mk _ _ _ _

/-- The differential in degree one: `a₀ ⊗ a₁ ⊗ a₂ ↦ a₀ a₁ ⊗ a₂ - a₀ ⊗ a₁ a₂`, written for
`x • (1 ⊗ y)` with `x, y : A ⊗[k] A`. -/
lemma barD_one_barOne (x y : A ⊗[k] A) :
    (extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k A) 1 (barOne k A x y) =
      barZero k A (x * y) -
        barZero k A (x * (1 ⊗ₜ[k] Algebra.TensorProduct.lmul' k (S := A) y)) := by
  have h : (diagonalModuleEquiv k A).symm (Algebra.TensorProduct.lmul' k (S := A) y) =
      ((1 : A) ⊗ₜ[k] Algebra.TensorProduct.lmul' k (S := A) y) •
        (diagonalModuleEquiv k A).symm 1 :=
    (congrArg (diagonalModuleEquiv k A).symm (by simp)).trans
      (diagonalModuleEquiv_symm_mul (1 ⊗ₜ[k] Algebra.TensorProduct.lmul' k (S := A) y) 1)
  rw [barOne, extendRestrictScalarsAdj_barD_succ_mk]
  exact congrArg₂ (· - ·) (smul_barZero k A x y)
    ((congrArg (ExtendScalars.mk ι₂ x) ((barD_zero_barZero k A y).trans h)).trans
      (ExtendScalars.mk_mul_map ι₂ x (Algebra.TensorProduct.lmul' k (S := A) y) _).symm)

/-- The elements `barOne k A y z` of degree one of the two-sided bar resolution are linear in the
first entry over `A ⊗[k] A`: `x • barOne k A y z = barOne k A (x * y) z`. -/
lemma smul_barOne (x y z : A ⊗[k] A) : x • barOne k A y z = barOne k A (x * y) z :=
  ExtendScalars.smul_mk _ _ _ _

/-- The element `x • (1 ⊗ y • (1 ⊗ z))` of the term of degree `2` of the two-sided bar
resolution; for `x = a₀ ⊗ 1`, `y = a₁ ⊗ 1` and `z = a₂ ⊗ a₃` it is `a₀ ⊗ a₁ ⊗ a₂ ⊗ a₃`. -/
def barTwo (x y z : A ⊗[k] A) : barResolutionObj ι₂ (diagonalModule k A) 3 :=
  ExtendScalars.mk ι₂ x
    (show (restrictScalars.{u, u, u} ι₂).obj (barResolutionObj ι₂ (diagonalModule k A) 2) from
      barOne k A y z)

/-- The differential in degree two:
`a₀ ⊗ a₁ ⊗ a₂ ⊗ a₃ ↦ a₀ a₁ ⊗ a₂ ⊗ a₃ - a₀ ⊗ a₁ a₂ ⊗ a₃ + a₀ ⊗ a₁ ⊗ a₂ a₃`. -/
lemma barD_two_barTwo (x y z : A ⊗[k] A) :
    (extendRestrictScalarsAdj.{u, u, u} ι₂).barD (diagonalModule k A) 2 (barTwo k A x y z) =
      barOne k A (x * y) z - (barOne k A x (y * z) -
        barOne k A x (y * (1 ⊗ₜ[k] Algebra.TensorProduct.lmul' k (S := A) z))) := by
  rw [barTwo, extendRestrictScalarsAdj_barD_succ_mk]
  exact congrArg₂ (· - ·) (smul_barOne k A x y z)
    ((congrArg (ExtendScalars.mk ι₂ x) (barD_one_barOne k A y z)).trans (map_sub _ _ _))

/-- Moving a scalar of the right factor: `a₀ ⊗ a₁ ⊗ a₂ c = (a₀ ⊗ a₁ ⊗ a₂) c`. -/
lemma barOne_mul_includeRight (x y : A ⊗[k] A) (c : A) :
    barOne k A x (y * (1 ⊗ₜ[k] c)) = ((1 : A) ⊗ₜ[k] c) • barOne k A x y := by
  have h : barZero k A (y * (1 ⊗ₜ[k] c)) = ((1 : A) ⊗ₜ[k] c) • barZero k A y := by
    rw [smul_barZero, mul_comm]
  exact ((congrArg (ExtendScalars.mk ι₂ x) h).trans
    (ExtendScalars.mk_mul_map ι₂ x c (barZero k A y)).symm).trans
      ((congrArg (fun w ↦ barOne k A w y) (mul_comm x (1 ⊗ₜ[k] c))).trans
        (smul_barOne k A _ x y).symm)

/-- The elements `barOne k A x y` of degree one of the two-sided bar resolution are additive in the
second entry. -/
lemma barOne_add (x y y' : A ⊗[k] A) :
    barOne k A x (y + y') = barOne k A x y + barOne k A x y' := by
  have h : barZero k A (y + y') = barZero k A y + barZero k A y' := ExtendScalars.add_mk _ y y' _
  exact (congrArg (ExtendScalars.mk
    (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom x) h).trans
      (map_add (ExtendScalars.mk
        (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom x) _ _)

section ExtendScalars

variable {S : Type u} [CommRing S] (h : A ⊗[k] A →+* S)

/-- In an extension of scalars of the bar resolution, `w ⊗ x = w h(x) ⊗ 1` in degree `0`. -/
lemma mk_barZero_eq (w : S) (x : A ⊗[k] A) :
    ExtendScalars.mk h w (barZero k A x) = ExtendScalars.mk h (w * h x) (barZero k A 1) := by
  rw [ExtendScalars.mk_mul_map, smul_barZero, mul_one]

/-- The differential of $1 \otimes a \otimes 1$ in any extension of scalars `h` of the two-sided
bar resolution is `(h (a ⊗ 1) - h (1 ⊗ a)) ⊗ 1`. -/
lemma extendScalars_map_barD_one_mk_barOne (a : A) :
    (extendScalars.{u, u, u} h).map
        ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
          (A := A) (B := A)).toRingHom).barD (diagonalModule k A) 1)
        (ExtendScalars.mk h 1 (barOne k A 1 (a ⊗ₜ[k] 1))) =
      ExtendScalars.mk h (h (a ⊗ₜ[k] 1) - h (1 ⊗ₜ[k] a)) (barZero k A 1) := by
  have h1 := mk_barZero_eq k A h 1 (a ⊗ₜ[k] 1)
  have h2 := mk_barZero_eq k A h 1 (1 ⊗ₜ[k] a)
  rw [one_mul] at h1 h2
  rw [ExtendScalars.map_mk, barD_one_barOne, map_sub, ExtendScalars.sub_mk, one_mul, one_mul,
    Algebra.TensorProduct.lmul'_apply_tmul, mul_one, h1, h2]

end ExtendScalars

end DCAG.CompleteIntersection
