/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import Preliminaries.DerivedCategories.DerivedCategory.Products
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct

/-!
# A complex with zero differentials is the product of its terms

For a family of objects `F : ℤ → A`, AxiomMath's `CochainComplex.zeroDifferentialComplex F` is the
cochain complex with `F n` in degree `n` and zero differentials, and AxiomMath's
`CochainComplex.isColimitCofan` says that it is the coproduct of the complexes `F n` placed in
degree `n`.  This file gives the dual statement: it is also their product, in the category of
complexes and, when the localization functor preserves `ℤ`-indexed products, in the derived
category.

## Main definitions

* `CochainComplex.singleProj F n`: the projection onto the term of degree `n`.
* `CochainComplex.isLimitFan F`: the projections exhibit `zeroDifferentialComplex F` as a product
  in `CochainComplex A ℤ`.
* `CochainComplex.derivedIsLimitFan F`: the same statement in the derived category.
* `CochainComplex.nonnegConst M`: the complex `0 ⟶ M ⟶ M ⟶ ⋯` with a copy of `M` in every degree
  `≥ 0` and zero differentials.
* `CochainComplex.nonposConst M`: the complex `⋯ ⟶ M ⟶ M ⟶ 0` with a copy of `M` in every degree
  `≤ 0` and zero differentials.
* `CochainComplex.derivedIsLimitFanNonnegConst M`: `nonnegConst M` is the product of its terms in
  the derived category, if `DerivedCategory.Q` preserves `ℤ`-indexed products.

## Main results

* `CochainComplex.isZero_homology_nonnegConst`: the cohomology of `nonnegConst M` vanishes in
  negative degrees.
* `ModuleCat.preservesLimitsOfShape_int_Q`: `DerivedCategory.Q` preserves `ℤ`-indexed products for
  modules over a ring.

## References

* [Stacks Project, Tag 07KC](https://stacks.math.columbia.edu/tag/07KC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe w v u

namespace CochainComplex

section Preadditive

variable {A : Type u} [Category.{v} A] [Preadditive A]

/-- Two complexes with zero differentials are isomorphic if their terms are. -/
def isoOfDEqZero {K L : CochainComplex A ℤ} (hK : ∀ i j, K.d i j = 0) (hL : ∀ i j, L.d i j = 0)
    (e : ∀ n, K.X n ≅ L.X n) : K ≅ L :=
  HomologicalComplex.Hom.isoOfComponents e (fun i j _ ↦ by rw [hK, hL, comp_zero, zero_comp])

variable [HasZeroObject A]

/-- The projection of the zero-differential complex of `F` onto the complex carrying `F n` in
degree `n`: the identity of `F n` in degree `n` and zero elsewhere. -/
def singleProj (F : ℤ → A) (n : ℤ) :
    zeroDifferentialComplex F ⟶ (CochainComplex.singleFunctor A n).obj (F n) :=
  HomologicalComplex.mkHomToSingle (eqToHom (zeroDifferentialComplex_X F n)) (fun _ _ ↦ by simp)

/-- In degree `n`, `singleProj F n` is the identification of `F n` with the term of degree `n` of
the single complex. -/
@[simp]
theorem singleProj_f_self (F : ℤ → A) (n : ℤ) :
    (singleProj F n).f n = eqToHom (zeroDifferentialComplex_X F n) ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) n (F n)).inv := by
  rw [singleProj, HomologicalComplex.mkHomToSingle_f]

/-- **A complex with zero differentials is the product of its terms**: the projections
`singleProj F n` exhibit the zero-differential complex of `F` as the product in
`CochainComplex A ℤ` of the complexes carrying `F n` in degree `n`. -/
def isLimitFan (F : ℤ → A) :
    IsLimit (Fan.mk (zeroDifferentialComplex F) (singleProj F) :
      Fan fun n : ℤ ↦ (CochainComplex.singleFunctor A n).obj (F n)) :=
  Fan.IsLimit.mk _
    (fun t ↦
      { f := fun m ↦ (t.proj m).f m ≫
          (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) m (F m)).hom ≫
            eqToHom (zeroDifferentialComplex_X F m).symm
        comm' := fun i j _ ↦ by
          have h : t.pt.d i j ≫ (t.proj j).f j = 0 := by simp [← (t.proj j).comm i j]
          simp [reassoc_of% h] })
    (fun t j ↦ HomologicalComplex.to_single_hom_ext (by simp))
    (fun t m hm ↦ by
      ext k
      have h := HomologicalComplex.congr_hom (hm k) k
      simp only [fan_mk_proj, HomologicalComplex.comp_f, singleProj_f_self] at h
      dsimp only
      rw [← h]
      simp)

/-! ### The complexes with one object in every nonnegative or every nonpositive degree -/

open Classical in
/-- **The complex `0 ⟶ M ⟶ M ⟶ M ⟶ ⋯`** with a copy of `M` in every degree `≥ 0` and zero
differentials. -/
def nonnegConst (M : A) : CochainComplex A ℤ :=
  zeroDifferentialComplex fun n ↦ if 0 ≤ n then M else 0

/-- The differentials of `nonnegConst M` vanish. -/
@[simp]
theorem nonnegConst_d (M : A) (i j : ℤ) : (nonnegConst M).d i j = 0 := rfl

/-- The term of `nonnegConst M` in a degree `n ≥ 0` is `M`. -/
def nonnegConstXIso (M : A) {n : ℤ} (hn : 0 ≤ n) : (nonnegConst M).X n ≅ M :=
  eqToIso (ite_eq_left hn)

/-- The term of `nonnegConst M` in a degree `n < 0` is zero. -/
theorem isZero_nonnegConst_X (M : A) {n : ℤ} (hn : n < 0) : IsZero ((nonnegConst M).X n) :=
  (isZero_zero A).of_iso (eqToIso (ite_eq_right hn.not_ge))

open Classical in
/-- A complex with zero differentials, zero in negative degrees and with terms isomorphic to `M` in
degrees `≥ 0`, is `nonnegConst M`. -/
def isoNonnegConst {K : CochainComplex A ℤ} (hK : ∀ i j, K.d i j = 0) (M : A)
    (e : ∀ n, 0 ≤ n → (K.X n ≅ M)) (h : ∀ n < 0, IsZero (K.X n)) : K ≅ nonnegConst M :=
  isoOfDEqZero hK (nonnegConst_d M) fun n ↦
    if hn : 0 ≤ n then e n hn ≪≫ (nonnegConstXIso M hn).symm
    else (h n (not_le.1 hn)).iso (isZero_nonnegConst_X M (not_le.1 hn))

open Classical in
/-- **The complex `⋯ ⟶ M ⟶ M ⟶ M ⟶ 0`** with a copy of `M` in every degree `≤ 0` and zero
differentials. -/
def nonposConst (M : A) : CochainComplex A ℤ :=
  zeroDifferentialComplex fun n ↦ if n ≤ 0 then M else 0

/-- The differentials of `nonposConst M` vanish. -/
@[simp]
theorem nonposConst_d (M : A) (i j : ℤ) : (nonposConst M).d i j = 0 := rfl

/-- The term of `nonposConst M` in a degree `n ≤ 0` is `M`. -/
def nonposConstXIso (M : A) {n : ℤ} (hn : n ≤ 0) : (nonposConst M).X n ≅ M :=
  eqToIso (ite_eq_left hn)

/-- The term of `nonposConst M` in a degree `n > 0` is zero. -/
theorem isZero_nonposConst_X (M : A) {n : ℤ} (hn : 0 < n) : IsZero ((nonposConst M).X n) :=
  (isZero_zero A).of_iso (eqToIso (ite_eq_right hn.not_ge))

open Classical in
/-- A complex with zero differentials, zero in positive degrees and with terms isomorphic to `M` in
degrees `≤ 0`, is `nonposConst M`. -/
def isoNonposConst {K : CochainComplex A ℤ} (hK : ∀ i j, K.d i j = 0) (M : A)
    (e : ∀ n ≤ 0, (K.X n ≅ M)) (h : ∀ n, 0 < n → IsZero (K.X n)) : K ≅ nonposConst M :=
  isoOfDEqZero hK (nonposConst_d M) fun n ↦
    if hn : n ≤ 0 then e n hn ≪≫ (nonposConstXIso M hn).symm
    else (h n (not_le.1 hn)).iso (isZero_nonposConst_X M (not_le.1 hn))

end Preadditive

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]

/-- **A complex with zero differentials is the product of its terms in the derived category**, if
the localization functor `DerivedCategory.Q` preserves `ℤ`-indexed products. -/
def derivedIsLimitFan (F : ℤ → A)
    [PreservesLimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := A))] :
    IsLimit (Fan.mk (DerivedCategory.Q.obj (zeroDifferentialComplex F))
        (fun n ↦ DerivedCategory.Q.map (singleProj F n)) :
      Fan fun n : ℤ ↦ (DerivedCategory.singleFunctor A n).obj (F n)) :=
  isLimitFanMkObjOfIsLimit DerivedCategory.Q _ _ (isLimitFan F)

/-- The complex `0 ⟶ M ⟶ M ⟶ ⋯` with zero differentials is, in the derived category, the product
over `n` of its terms placed in degree `n`, if `DerivedCategory.Q` preserves `ℤ`-indexed
products. -/
def derivedIsLimitFanNonnegConst (M : A)
    [PreservesLimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := A))] :
    IsLimit (Fan.mk (DerivedCategory.Q.obj (nonnegConst M))
        (fun n ↦ DerivedCategory.Q.map (singleProj (nonnegConst M).X n)) :
      Fan fun n : ℤ ↦ (DerivedCategory.singleFunctor A n).obj ((nonnegConst M).X n)) :=
  derivedIsLimitFan (nonnegConst M).X

/-- The cohomology of `0 ⟶ M ⟶ M ⟶ ⋯` vanishes in negative degrees. -/
theorem isZero_homology_nonnegConst (M : A) {n : ℤ} (hn : n < 0) :
    IsZero ((DerivedCategory.homologyFunctor A n).obj (DerivedCategory.Q.obj (nonnegConst M))) :=
  (ShortComplex.isZero_homology_of_isZero_X₂ _ (isZero_nonnegConst_X M hn)).of_iso
    ((DerivedCategory.homologyFunctorFactors A n).app _)

/-- For a ring `R`, the localization functor from complexes of `R`-modules to `D(R)`
preserves `ℤ`-indexed products: AxiomMath's `DerivedCategory.preservesLimitsOfShape_discrete_Q`
(Stacks 07KC), as products of `R`-modules are exact. -/
theorem _root_.ModuleCat.preservesLimitsOfShape_int_Q (R : Type u) [Ring R]
    [HasDerivedCategory.{w} (ModuleCat.{u} R)] :
    PreservesLimitsOfShape (Discrete ℤ) (DerivedCategory.Q (C := ModuleCat.{u} R)) := by
  have : HasExactLimitsOfShape (Discrete ℤ) (ModuleCat.{u} R) :=
    HasExactLimitsOfShape.of_domain_equivalence _ (Discrete.equivalence Equiv.ulift.{u})
  exact DerivedCategory.preservesLimitsOfShape_discrete_Q

end CochainComplex
