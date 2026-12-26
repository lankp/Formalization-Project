/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Linear.NatCastSMul
public import FourierMukai.ForMathlib.CategoryTheory.Triangulated.SplitTriangle
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.RingTheory.Regular.Category

/-!
# Triangulated functors on the quotient of a module by an integer

Let `M` be a module over a commutative ring `R` and `m` a natural number that is a
non-zero-divisor on `M`.  A triangulated functor `F` on the derived category of `R`-modules sends
`M ⧸ m M` to zero if `m` is invertible on `F(M)`, and to `F(M) ⊞ F(M)⟦1⟧` if `m` vanishes on
`F(M)`.  For `F` the derived extension of scalars to a field `k`, this is the computation of
`k ⊗ᴸ_ℤ ℤ ⧸ p`: zero if the characteristic of `k` is not `p`, and `k ⊞ k⟦1⟧` if it is `p`.

## Main results

* `ModuleCat.isZero_map_single_quotSMulTop_of_isIso_nsmul`: `F(M ⧸ m M)` is zero if `m` is
  invertible on `F(M)`.
* `ModuleCat.nonempty_map_single_quotSMulTop_iso_of_nsmul_eq_zero`:
  `F(M ⧸ m M) ≅ F(M) ⊞ F(M)⟦1⟧` if `m` vanishes on `F(M)`.
-/

public section

universe w v u

open CategoryTheory CategoryTheory.Limits DerivedCategory

namespace ModuleCat

variable {R : Type u} [CommRing R] (M : ModuleCat.{v} R) [HasDerivedCategory.{w} (ModuleCat.{v} R)]
  {D : Type*} [Category D] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  (F : DerivedCategory (ModuleCat.{v} R) ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (m : ℕ)

/-- A triangulated functor sends the first map of the short complex `M ⟶ M ⟶ M ⧸ m M`, in
degree `0` of the derived category, to multiplication by `m`. -/
theorem map_single_map_smulShortComplex_f :
    F.map ((singleFunctor (ModuleCat.{v} R) 0).map (M.smulShortComplex (m : R)).f) =
      m • 𝟙 (F.obj ((singleFunctor (ModuleCat.{v} R) 0).obj M)) :=
  (singleFunctor (ModuleCat.{v} R) 0 ⋙ F).map_natCast_smul_id R M m

variable {M m}

/-- If `m` is a non-zero-divisor on `M` and multiplication by `m` is invertible on `F(M)`, then
the triangulated functor `F` kills `M ⧸ m M`. -/
theorem isZero_map_single_quotSMulTop_of_isIso_nsmul (hm : IsSMulRegular M (m : R))
    (h : IsIso (m • 𝟙 (F.obj ((singleFunctor (ModuleCat.{v} R) 0).obj M)))) :
    IsZero (F.obj ((singleFunctor (ModuleCat.{v} R) 0).obj
      (ModuleCat.of R (QuotSMulTop (m : R) M)))) :=
  hm.smulShortComplex_shortExact.isZero_map_single_X₃_of_isIso F
    ((map_single_map_smulShortComplex_f M F m).symm ▸ h)

/-- If `m` is a non-zero-divisor on `M` and multiplication by `m` vanishes on `F(M)`, then the
triangulated functor `F` sends `M ⧸ m M` to `F(M) ⊞ F(M)⟦1⟧`. -/
theorem nonempty_map_single_quotSMulTop_iso_of_nsmul_eq_zero (hm : IsSMulRegular M (m : R))
    (h : m • 𝟙 (F.obj ((singleFunctor (ModuleCat.{v} R) 0).obj M)) = 0) :
    Nonempty (F.obj ((singleFunctor (ModuleCat.{v} R) 0).obj
        (ModuleCat.of R (QuotSMulTop (m : R) M))) ≅
      F.obj ((singleFunctor (ModuleCat.{v} R) 0).obj M) ⊞
        (F.obj ((singleFunctor (ModuleCat.{v} R) 0).obj M))⟦(1 : ℤ)⟧) :=
  hm.smulShortComplex_shortExact.nonempty_map_single_X₃_iso_of_eq_zero F
    ((map_single_map_smulShortComplex_f M F m).trans h)

end ModuleCat
