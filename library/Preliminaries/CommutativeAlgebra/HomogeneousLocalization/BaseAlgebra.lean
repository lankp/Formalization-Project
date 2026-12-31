/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HomogeneousLocalization/BaseAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.HomogeneousLocalization

/-!
# Homogeneous localizations as algebras over the base ring

Let `A` be a graded `R`-algebra and `x` a submonoid of `A`.

## Main definitions

* `HomogeneousLocalization.instAlgebra`: the `R`-algebra structure on `HomogeneousLocalization 𝒜 x`.

## Main results

* `HomogeneousLocalization.algebraMap_eq_fromZeroRingHom_comp`: the structure map is
  `R → 𝒜 0 → A_(x)`.
* `HomogeneousLocalization.val_algebraMap`, `HomogeneousLocalization.isScalarTower_localization`: it
  is compatible with the map to the localization.

## Implementation notes

The scalar action is Mathlib's `HomogeneousLocalization.instSMul`, and not that of
`RingHom.toAlgebra`, to which it is not equal by definition.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

namespace HomogeneousLocalization

universe u v w

variable {ι : Type u} {R : Type v} {A : Type w} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommMonoid ι] [DecidableEq ι] {𝒜 : ι → Submodule R A} [GradedRing 𝒜] (x : Submonoid A)

variable {x} in
/-- A degree-zero element is the fraction with that numerator and denominator `1`. -/
@[simp]
theorem val_fromZeroRingHom (f : 𝒜 0) :
    (fromZeroRingHom 𝒜 x f).val = Localization.mk (f : A) 1 := rfl

/-- The `R`-algebra structure on a homogeneous localization of a graded `R`-algebra, with structure
map `R → 𝒜 0 → HomogeneousLocalization 𝒜 x`. Its scalar action is
`HomogeneousLocalization.instSMul`. -/
instance instAlgebra : Algebra R (HomogeneousLocalization 𝒜 x) where
  toSMul := instSMul x
  algebraMap := (fromZeroRingHom 𝒜 x).comp (algebraMap R (𝒜 0))
  commutes' _ _ := mul_comm _ _
  smul_def' r z := val_injective x <| by
    have h : (((fromZeroRingHom 𝒜 x).comp (algebraMap R (𝒜 0))) r).val =
        algebraMap R (Localization x) r := by
      rw [RingHom.comp_apply, val_fromZeroRingHom, SetLike.GradeZero.coe_algebraMap,
        Localization.mk_one_eq_algebraMap, ← IsScalarTower.algebraMap_apply R A (Localization x)]
    rw [val_mul, h, ← Algebra.smul_def]
    exact val_smul x r z

/-- The structure map of the `R`-algebra `HomogeneousLocalization 𝒜 x` is the composite of `R → 𝒜 0`
and `g ↦ g / 1`. -/
theorem algebraMap_eq_fromZeroRingHom_comp :
    algebraMap R (HomogeneousLocalization 𝒜 x) =
      (fromZeroRingHom 𝒜 x).comp (algebraMap R (𝒜 0)) := rfl

/-- The structure map of a homogeneous localization is compatible with the embedding into the
ordinary localization. -/
@[simp]
theorem val_algebraMap (r : R) :
    (algebraMap R (HomogeneousLocalization 𝒜 x) r).val = algebraMap R (Localization x) r := by
  rw [algebraMap_eq_fromZeroRingHom_comp, RingHom.comp_apply, val_fromZeroRingHom,
    SetLike.GradeZero.coe_algebraMap, Localization.mk_one_eq_algebraMap,
    ← IsScalarTower.algebraMap_apply R A (Localization x)]

end HomogeneousLocalization
