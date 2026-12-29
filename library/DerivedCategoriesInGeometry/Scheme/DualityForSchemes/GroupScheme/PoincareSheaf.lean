/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GroupScheme.GenusOne
public import Mathlib.AlgebraicGeometry.Group.Abelian
public import Mathlib.AlgebraicGeometry.Group.Smooth
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.ConstructionsOfSchemes.FiniteLocallyFree.Rank
public import SchemeTheory.GroupoidSchemes.AbelianTorsion.Cube.AssemblyCubeRelation
public import SchemeTheory.GroupoidSchemes.AbelianVariety
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
public import SchemeTheory.GroupoidSchemes.PoincareSheaf.Defs
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget
public import SchemeTheory.PicardSchemesOfCurves.DiagonalFibreDivisor

/-!
# The Poincaré sheaf of a one-dimensional abelian variety

Let `A` be an abelian variety over a field `k`, with multiplication `m`, projections `p₁`, `p₂` of
`A × A` and unit `o`. For invertible modules `L`, `N` on `A` with `L ⊗ N ≅ 𝒪_A`, the module
`m^*L ⊗ p₁^*N ⊗ p₂^*N` on `A × A` is trivial on `{o} × A` and on `A × {o}`, and its restriction to
`{a} × A` is `t_a^*L ⊗ N`, for the translation `t_a`; it is the inverse image of the normalized
Poincaré sheaf of `A` under the morphism `1 × φ_L`, where `φ_L(a) = t_a^*L ⊗ L⁻¹`.

If `A` has dimension one, the unit is an effective Cartier divisor, and `φ_{𝒪(o)}` is the principal
polarization given by the origin. The module `𝒫 = m^*𝒪(o) ⊗ p₁^*𝒪(-o) ⊗ p₂^*𝒪(-o)` is then, over an
algebraically closed field, isomorphic to `𝓘_Δ ⊗ p₁^*𝒪(o) ⊗ p₂^*𝒪(o)`, where `𝓘_Δ` is the ideal
sheaf of the diagonal.

## Main definitions

In `library/SchemeTheory/GroupoidSchemes/PoincareSheaf/Defs.lean`:

* `DCAG.Groupoids.mumfordSheaf`: the module `m^*L ⊗ p₁^*N ⊗ p₂^*N`.
* `DCAG.Groupoids.unitIdeal`: the ideal of the unit of a group scheme.
* `DCAG.Groupoids.poincareSheaf`: the module `𝒫`.

## Main results

* `DCAG.Groupoids.isInvertible_poincareSheaf`: `𝒫` is invertible.
* `DCAG.Groupoids.isTrivial_pullbackOver_one_id_mumfordSheaf`,
  `DCAG.Groupoids.isTrivial_pullbackOver_id_one_mumfordSheaf`: triviality on the two axes.
* `DCAG.Groupoids.nonempty_pullbackOver_point_mumfordSheaf_iso`: the restriction to `{a} × A`.
* `DCAG.Groupoids.nonempty_poincareSheaf_iso`: `𝒫 ≅ 𝓘_Δ ⊗ p₁^*𝒪(o) ⊗ p₂^*𝒪(o)`.

## References

* [Stacks Project, Tag 0BFE](https://stacks.math.columbia.edu/tag/0BFE)
* [Stacks Project, Tag 01WX](https://stacks.math.columbia.edu/tag/01WX)

## Tags

abelian variety, elliptic curve, Poincaré bundle, polarization, theorem of the cube
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
  CartesianMonoidalCategory
open DCAG.SheafOfModules (schemeTensor picardClass pullbackPicardClass)
open scoped CategoryTheory.MonObj

universe u

namespace DCAG.Groupoids

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-! ### The module `m^*L ⊗ p₁^*N ⊗ p₂^*N` -/

section Mumford

variable (L N : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))

variable (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
  (hN : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf N)

include hL hN in
/-- The module `m^*L ⊗ p₁^*N ⊗ p₂^*N` is invertible if `L` and `N` are. -/
theorem isInvertible_mumfordSheaf :
    DCAG.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (mumfordSheaf A L N) :=
  DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _
    (DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _ (isInvertible_pullbackOver _ L hL)
      (isInvertible_pullbackOver _ N hN)) (isInvertible_pullbackOver _ N hN)

/-- The class of the inverse image of `m^*L ⊗ p₁^*N ⊗ p₂^*N` under `(f, g) : B ⟶ A × A` is the sum
of the classes of `(f + g)^*L`, `f^*N` and `g^*N`. -/
theorem pullbackPicardClass_mumfordSheaf {B : Over (Spec (.of k))} (f g : B ⟶ A) :
    pullbackPicardClass (lift f g).left (mumfordSheaf A L N)
        (isInvertible_mumfordSheaf A L N hL hN) =
      pullbackPicardClass (f * g).left L hL + pullbackPicardClass f.left N hN +
        pullbackPicardClass g.left N hN := by
  have hm := isInvertible_pullbackOver μ[A] L hL
  have h₁ := isInvertible_pullbackOver (fst A A) N hN
  have h₂ := isInvertible_pullbackOver (snd A A) N hN
  have h := DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _ hm h₁
  have e₁ : f = lift f g ≫ fst A A := (lift_fst f g).symm
  have e₂ : g = lift f g ≫ snd A A := (lift_snd f g).symm
  have em : f * g = lift f g ≫ μ[A] := rfl
  refine (DCAG.SheafOfModules.pullbackPicardClass_tensorSheaf _ _ _ h h₂ _).trans ?_
  rw [DCAG.SheafOfModules.pullbackPicardClass_tensorSheaf _ _ _ hm h₁,
    ← DCAG.SheafOfModules.pullbackPicardClass_comp _ _ L hL hm,
    ← DCAG.SheafOfModules.pullbackPicardClass_comp _ _ N hN h₁,
    ← DCAG.SheafOfModules.pullbackPicardClass_comp _ _ N hN h₂]
  simp only [← Over.comp_left, ← em, lift_fst, lift_snd]

variable (hLN : DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
  (schemeTensor A.left L N))

omit [GrpObj A] in
include hLN in
/-- The class of `f^*N` is the opposite of the class of `f^*L`, for `N` a tensor inverse of `L`. -/
theorem pullbackPicardClass_eq_neg_of_isTrivial {B : Over (Spec (.of k))} (f : B ⟶ A) :
    pullbackPicardClass f.left N hN = -pullbackPicardClass f.left L hL :=
  DCAG.SheafOfModules.pullbackPicardClass_eq_neg_of_isTrivial_tensorSheaf _ L N hL hN
    (DCAG.SheafOfModules.isInvertible_schemeTensor _ L N hL hN) hLN

include hL hN hLN in
/-- For `N` a tensor inverse of `L`, the module `m^*L ⊗ p₁^*N ⊗ p₂^*N` is trivial on
`{o} × A`. -/
theorem isTrivial_pullbackOver_one_id_mumfordSheaf :
    DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
      (pullbackOver (lift (1 : A ⟶ A) (𝟙 A)) (mumfordSheaf A L N)) := by
  rw [← DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _
      (isInvertible_mumfordSheaf A L N hL hN),
    pullbackPicardClass_mumfordSheaf A L N hL hN, one_mul,
    pullbackPicardClass_one N hN, pullbackPicardClass_eq_neg_of_isTrivial A L N hL hN hLN,
    add_zero, add_neg_cancel]

include hL hN hLN in
/-- For `N` a tensor inverse of `L`, the module `m^*L ⊗ p₁^*N ⊗ p₂^*N` is trivial on
`A × {o}`. -/
theorem isTrivial_pullbackOver_id_one_mumfordSheaf :
    DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
      (pullbackOver (lift (𝟙 A) (1 : A ⟶ A)) (mumfordSheaf A L N)) := by
  rw [← DCAG.SheafOfModules.pullbackPicardClass_eq_zero_iff _ _
      (isInvertible_mumfordSheaf A L N hL hN),
    pullbackPicardClass_mumfordSheaf A L N hL hN, mul_one,
    pullbackPicardClass_one N hN, pullbackPicardClass_eq_neg_of_isTrivial A L N hL hN hLN,
    add_neg_cancel, add_zero]

include hL hN in
/-- For a rational point `a` of `A`, the restriction of `m^*L ⊗ p₁^*N ⊗ p₂^*N` to `{a} × A` is
`t_a^*L ⊗ N`, where `t_a` is the translation by `a` (AxiomMath's `translate`). -/
theorem nonempty_pullbackOver_point_mumfordSheaf_iso [IsCommMonObj A]
    (a : 𝟙_ (Over (Spec (.of k))) ⟶ A) :
    Nonempty (pullbackOver (lift (toUnit A ≫ a) (𝟙 A)) (mumfordSheaf A L N) ≅
      schemeTensor A.left (pullbackOver (translate a) L) N) := by
  have hM := isInvertible_mumfordSheaf A L N hL hN
  have ht := isInvertible_pullbackOver (translate a) L hL
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ (isInvertible_pullbackOver _ _ hM)
    (DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _ ht hN)).1 ?_
  rw [← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hM,
    pullbackPicardClass_mumfordSheaf A L N hL hN,
    ← DCAG.SheafOfModules.picardClass_tensorSheaf _ _ _ _ ht hN,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hL,
    pullbackPicardClass_toUnit_comp N hN, translate, mul_comm, add_zero, Over.id_left,
    DCAG.SheafOfModules.pullbackPicardClass_id]

end Mumford

/-! ### The ideal of the unit -/

variable [AlgebraicGeometry.IsAbelianVariety k A]

variable (hA : topologicalKrullDim A.left = 1)

include hA in
/-- The structure morphism of a one-dimensional abelian variety is smooth of relative
dimension one. -/
theorem smoothOfRelativeDimension_one_of_isAbelianVariety : SmoothOfRelativeDimension 1 A.hom :=
  have := isCurve_of_isAbelianVariety A hA
  have := smooth_of_isAbelianVariety k A
  smoothOfRelativeDimension_one_of_isCurve k A.hom

include hA in
/-- The unit of a one-dimensional abelian variety is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_unitIdeal :
    DCAG.Divisors.IsEffectiveCartierDivisor (unitIdeal A) :=
  have := smoothOfRelativeDimension_one_of_isAbelianVariety A hA
  DCAG.Hilbert.isEffectiveCartierDivisor_ker_section (f := A.hom) (η[A]).left (Over.w η[A])

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- The ideal of the inverse image of the unit under `f : B ⟶ A`, given by a cartesian square. -/
theorem unitIdeal_comap {B C : Over (Spec (.of k))} {i : C ⟶ B} {f : B ⟶ A} {t : C ⟶ 𝟙_ _}
    (sq : IsPullback i t f η[A]) : (unitIdeal A).comap f.left = i.left.ker := by
  have h : IsPullback i.left t.left f.left (η[A]).left := sq.map (Over.forget _)
  rw [unitIdeal, ← Scheme.IdealSheafData.ker_fst_of_isClosedImmersion,
    ← Scheme.Hom.ker_comp_of_isIso h.isoPullback.hom, h.isoPullback_hom_fst]

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- The unit is the inverse image of the unit under the inversion. -/
theorem isPullback_one_inv : IsPullback η[A] (𝟙 _) ι[A] η[A] :=
  IsPullback.of_vert_isIso ⟨by simp⟩

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- The diagonal is the inverse image of the unit under `(x, y) ↦ x y⁻¹`. -/
theorem isPullback_diag_div :
    IsPullback (lift (𝟙 A) (𝟙 A)) (toUnit A) (fst A A / snd A A) η[A] := by
  refine ⟨⟨?_⟩, ⟨PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst A A) (fun s ↦ ?_)
    (fun s ↦ toUnit_unique _ _) (fun s m hm _ ↦ ?_)⟩⟩
  · rw [GrpObj.comp_div, lift_fst, lift_snd, div_self', Hom.one_def]
  · have h : s.fst ≫ fst A A = s.fst ≫ snd A A := by
      rw [← div_eq_one, ← GrpObj.comp_div, s.condition, Hom.one_def,
        toUnit_unique s.snd (toUnit _)]
    ext1
    · simp
    · simpa using h
  · rw [← hm, Category.assoc, lift_fst, Category.comp_id]

/-! ### The Poincaré sheaf -/

include hA in
/-- The module `𝒪(o)` is invertible. -/
theorem isInvertible_invertibleSheaf_unitIdeal :
    DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf
      (DCAG.Divisors.invertibleSheaf' (unitIdeal A)) :=
  have := isEffectiveCartierDivisor_unitIdeal A hA
  DCAG.Divisors.isInvertible_invertibleSheaf_picard _

include hA in
/-- The module `𝒪(-o)` is invertible. -/
theorem isInvertible_negativeTwist_unitIdeal :
    DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf
      (DCAG.Divisors.negativeTwist' (unitIdeal A)) :=
  DCAG.Hilbert.isInvertible_negativeTwist' _ (isEffectiveCartierDivisor_unitIdeal A hA)

include hA in
/-- The modules `𝒪(o)` and `𝒪(-o)` are tensor inverses of each other. -/
theorem isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal :
    DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
      (schemeTensor A.left (DCAG.Divisors.invertibleSheaf' (unitIdeal A))
        (DCAG.Divisors.negativeTwist' (unitIdeal A))) :=
  have := isEffectiveCartierDivisor_unitIdeal A hA
  have := DCAG.Divisors.isTensorInvertible_negativeTwist (unitIdeal A)
  ⟨DCAG.SheafOfModules.Scheme.evaluationIso A.left
    (DCAG.Divisors.negativeTwist' (unitIdeal A))⟩

include hA in
/-- The Poincaré sheaf is invertible. -/
theorem isInvertible_poincareSheaf :
    DCAG.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (poincareSheaf A) :=
  isInvertible_mumfordSheaf A _ _ (isInvertible_invertibleSheaf_unitIdeal A hA)
    (isInvertible_negativeTwist_unitIdeal A hA)

/-- The ideal of the diagonal of `A × A`: AxiomMath's `DCAG.Hilbert.diagonalIdeal A.hom`, on the
product of the monoidal structure. -/
def diagIdeal : (A ⊗ A).left.IdealSheafData := (lift (𝟙 A) (𝟙 A)).left.ker

include hA in
/-- The diagonal of a one-dimensional abelian variety is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_diagIdeal :
    DCAG.Divisors.IsEffectiveCartierDivisor (diagIdeal A) :=
  have := smoothOfRelativeDimension_one_of_isAbelianVariety A hA
  DCAG.Hilbert.isEffectiveCartierDivisor_diagonalIdeal A.hom

include hA in
/-- The class of `f^*𝒪(-o)` does not change when `f : B ⟶ A` is replaced by its inverse: the unit
is its own inverse image under the inversion. -/
theorem pullbackPicardClass_inv_negativeTwist_unitIdeal {B : Over (Spec (.of k))} (f : B ⟶ A) :
    pullbackPicardClass (f⁻¹).left (DCAG.Divisors.negativeTwist' (unitIdeal A))
        (isInvertible_negativeTwist_unitIdeal A hA) =
      pullbackPicardClass f.left (DCAG.Divisors.negativeTwist' (unitIdeal A))
        (isInvertible_negativeTwist_unitIdeal A hA) := by
  have hD := isEffectiveCartierDivisor_unitIdeal A hA
  set N := DCAG.Divisors.negativeTwist' (unitIdeal A)
  have hN := isInvertible_negativeTwist_unitIdeal A hA
  have hι : pullbackPicardClass (ι[A]).left N hN = pullbackPicardClass (𝟙 A : A ⟶ A).left N hN :=
    (DCAG.Hilbert.pullbackPicardClass_negativeTwist' _ _ _
      (unitIdeal_comap A (isPullback_one_inv A)) hD hD).trans
      (DCAG.SheafOfModules.pullbackPicardClass_id N hN).symm
  rw [Hom.inv_def, Over.comp_left, DCAG.SheafOfModules.pullbackPicardClass_comp _ _ N hN
    (isInvertible_pullbackOver _ N hN)]
  have hN' := isInvertible_pullbackOver ι[A] N hN
  obtain ⟨i⟩ := (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ hN' hN).1
    (hι.trans (DCAG.SheafOfModules.pullbackPicardClass_id N hN))
  exact DCAG.SheafOfModules.pullbackPicardClass_congr _ _ _ _ _ i

include hA in
/-- For `L = 𝒪(o)` and `f, g : B ⟶ A`, the class of `(f + g)^*L` is that of
`f^*L^{⊗2} ⊗ g^*L^{⊗2} ⊗ (f - g)^*L^{-1}`: the cube relation for `f`, `g`, `-g` and the symmetry of
the unit. -/
theorem pullbackPicardClass_mul_invertibleSheaf_unitIdeal [IsAlgClosed k]
    {B : Over (Spec (.of k))} (f g : B ⟶ A) :
    pullbackPicardClass (f * g).left (DCAG.Divisors.invertibleSheaf' (unitIdeal A))
        (isInvertible_invertibleSheaf_unitIdeal A hA) =
      pullbackPicardClass f.left (DCAG.Divisors.invertibleSheaf' (unitIdeal A))
          (isInvertible_invertibleSheaf_unitIdeal A hA) +
        pullbackPicardClass f.left (DCAG.Divisors.invertibleSheaf' (unitIdeal A))
          (isInvertible_invertibleSheaf_unitIdeal A hA) +
        pullbackPicardClass g.left (DCAG.Divisors.invertibleSheaf' (unitIdeal A))
          (isInvertible_invertibleSheaf_unitIdeal A hA) +
        pullbackPicardClass g.left (DCAG.Divisors.invertibleSheaf' (unitIdeal A))
          (isInvertible_invertibleSheaf_unitIdeal A hA) -
        pullbackPicardClass (f / g).left (DCAG.Divisors.invertibleSheaf' (unitIdeal A))
          (isInvertible_invertibleSheaf_unitIdeal A hA) := by
  set L := DCAG.Divisors.invertibleSheaf' (unitIdeal A)
  have hL := isInvertible_invertibleSheaf_unitIdeal A hA
  have hN := isInvertible_negativeTwist_unitIdeal A hA
  have hLN := isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal A hA
  have hinv := pullbackPicardClass_inv_negativeTwist_unitIdeal A hA g
  rw [pullbackPicardClass_eq_neg_of_isTrivial A L _ hL hN hLN,
    pullbackPicardClass_eq_neg_of_isTrivial A L _ hL hN hLN] at hinv
  have hcube := pullbackPicardClass_cubeRelation_of_hasCubeRelation
    (hasCubeRelation_of_isAlgClosed A) L hL f g g⁻¹
  rw [mul_inv_cancel_right, mul_inv_cancel, pullbackPicardClass_one L hL, ← div_eq_mul_inv,
    neg_injective hinv, add_zero] at hcube
  exact eq_sub_of_add_eq hcube.symm

include hA in
/-- **The Poincaré sheaf of a one-dimensional abelian variety over an algebraically closed field is
`𝓘_Δ ⊗ p₁^*𝒪(o) ⊗ p₂^*𝒪(o)`**. The cube relation (AxiomMath's `hasCubeRelation_of_isAlgClosed`,
Stacks, Tag 0BFE) for `p₁`, `p₂`, `-p₂` and the symmetry of `o` give
`m^*𝒪(o) ⊗ (p₁ - p₂)^*𝒪(o) ≅ p₁^*𝒪(2o) ⊗ p₂^*𝒪(2o)`, and `(p₁ - p₂)^*𝒪(-o) ≅ 𝓘_Δ`. -/
theorem nonempty_poincareSheaf_iso [IsAlgClosed k] :
    Nonempty (poincareSheaf A ≅ schemeTensor (A ⊗ A).left (schemeTensor (A ⊗ A).left
      (DCAG.Divisors.negativeTwist' (diagIdeal A))
      (pullbackOver (fst A A) (DCAG.Divisors.invertibleSheaf' (unitIdeal A))))
      (pullbackOver (snd A A) (DCAG.Divisors.invertibleSheaf' (unitIdeal A)))) := by
  have hD := isEffectiveCartierDivisor_unitIdeal A hA
  have hE := isEffectiveCartierDivisor_diagIdeal A hA
  set L := DCAG.Divisors.invertibleSheaf' (unitIdeal A)
  set N := DCAG.Divisors.negativeTwist' (unitIdeal A)
  have hL := isInvertible_invertibleSheaf_unitIdeal A hA
  have hN := isInvertible_negativeTwist_unitIdeal A hA
  have hLN := isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal A hA
  have hneg {B : Over (Spec (.of k))} (f : B ⟶ A) :
      pullbackPicardClass f.left N hN = -pullbackPicardClass f.left L hL :=
    pullbackPicardClass_eq_neg_of_isTrivial A L N hL hN hLN f
  have hI := DCAG.Hilbert.isInvertible_negativeTwist' (diagIdeal A) hE
  have h₁ := isInvertible_pullbackOver (fst A A) L hL
  have h₂ := isInvertible_pullbackOver (snd A A) L hL
  have h := DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _ hI h₁
  -- `𝓘_Δ` is the inverse image of `𝒪(-o)` under the difference
  have hdiag : pullbackPicardClass (fst A A / snd A A).left N hN =
      picardClass _ _ (DCAG.Divisors.negativeTwist' (diagIdeal A)) hI :=
    DCAG.Hilbert.pullbackPicardClass_negativeTwist' _ _ _
      (unitIdeal_comap A (isPullback_diag_div A)) hD hE
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ (isInvertible_poincareSheaf A hA)
    (DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _ h h₂)).1 ?_
  have hP := pullbackPicardClass_mumfordSheaf A L N hL hN (fst A A) (snd A A)
  have hid : lift (fst A A) (snd A A) = 𝟙 (A ⊗ A) := lift_fst_snd
  rw [hid, Over.id_left, DCAG.SheafOfModules.pullbackPicardClass_id] at hP
  rw [← DCAG.SheafOfModules.picardClass_tensorSheaf _ _ _ _ h h₂,
    ← DCAG.SheafOfModules.picardClass_tensorSheaf _ _ _ _ hI h₁, ← hdiag,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hL,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hL, hneg]
  refine hP.trans ?_
  rw [hneg, hneg, pullbackPicardClass_mul_invertibleSheaf_unitIdeal A hA]
  have hsum {G : Type _} [AddCommGroup G] (x y z : G) :
      x + x + y + y - z + -x + -y = -z + x + y := by abel
  exact hsum _ _ _

end DCAG.Groupoids
