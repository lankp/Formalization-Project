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
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.Section

/-!
# The Poincaré sheaf of a one-dimensional abelian variety

Let `A` be an abelian variety over a field `k`, with multiplication `m`, projections `p₁`, `p₂` of
`A × A` and unit `o`. For invertible modules `L`, `N` on `A` with `L ⊗ N ≅ 𝒪_A`, the module
`m^*L ⊗ p₁^*N ⊗ p₂^*N` on `A × A` is trivial on `{o} × A` and on `A × {o}`, and its restriction to
`{a} × A` is `t_a^*L ⊗ N`, for the translation `t_a`; it is the inverse image of the normalized
Poincaré sheaf of `A` under the morphism `1 × φ_L`, where `φ_L(a) = t_a^*L ⊗ L⁻¹`.

If `A` has dimension one, the unit is an effective Cartier divisor, and `φ_{𝒪(o)}` is the principal
polarization given by the origin. The corresponding module is
`𝒫 = m^*𝒪(o) ⊗ p₁^*𝒪(-o) ⊗ p₂^*𝒪(-o)`.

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
  AlgebraicGeometry.isEffectiveCartierDivisor_ker_section (f := A.hom) (η[A]).left (Over.w η[A])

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
  DCAG.Divisors.isInvertible_negativeTwist' _ (isEffectiveCartierDivisor_unitIdeal A hA)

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

omit [AlgebraicGeometry.IsAbelianVariety k A] in
/-- The Poincaré sheaf is `m^*L ⊗ p₁^*N ⊗ p₂^*N` for `L = 𝒪(o)` and `N = 𝒪(-o)`. -/
theorem poincareSheaf_eq :
    poincareSheaf A = mumfordSheaf A (DCAG.Divisors.invertibleSheaf' (unitIdeal A))
      (DCAG.Divisors.negativeTwist' (unitIdeal A)) :=
  rfl

include hA in
/-- The Poincaré sheaf is invertible. -/
theorem isInvertible_poincareSheaf :
    DCAG.SheafOfModules.IsInvertible (A ⊗ A).left.presheaf (A ⊗ A).left.ringCatIsSheaf
      (poincareSheaf A) :=
  isInvertible_mumfordSheaf A _ _ (isInvertible_invertibleSheaf_unitIdeal A hA)
    (isInvertible_negativeTwist_unitIdeal A hA)

end DCAG.Groupoids
