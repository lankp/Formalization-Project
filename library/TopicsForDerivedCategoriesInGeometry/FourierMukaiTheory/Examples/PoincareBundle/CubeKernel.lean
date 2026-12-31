/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GroupScheme.PoincareSheaf

/-!
# The kernel of the square of the Poincaré transform

Let `A` be an abelian variety over an algebraically closed field `k` and `𝒫` a Mumford bundle on
`A ×_k A`. On `A ×_k A ×_k A`, with points `(a, b, c)`, there is an isomorphism
`p₁₂^*𝒫 ⊗ p₂₃^*𝒫 ≅ n^*𝒫`, where `n (a, b, c) = (a + c, b)`. This is the second step of the proof
of [Muk81, Theorem 2.2], the theorem of the cube for
`a`, `b`, `c`.

## Main results

* `DCAG.Examples.pullbackPicardClass_mumfordSheaf_add`: the identity of Picard classes.
* `DCAG.Examples.nonempty_mumfordSheaf_kernel_iso`: the isomorphism for `m^*L ⊗ p₁^*N ⊗ p₂^*N`,
  with `L ⊗ N` trivial.
* `DCAG.Examples.nonempty_poincareSheaf_kernel_iso`: the isomorphism for the Poincaré sheaf of a
  one-dimensional abelian variety.

## Tags

abelian variety, Poincaré bundle, theorem of the cube
-/

public section

open AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open DCAG.SheafOfModules (schemeTensor pullbackPicardClass)
open DCAG.Groupoids
open scoped CategoryTheory.MonObj

namespace DCAG.Examples

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] (A : Over (Spec (.of k))) [GrpObj A]
  [AlgebraicGeometry.IsAbelianVariety k A]

variable (L N : SheafOfModules.{u} (structureSheafRing A.left.toRingedSpace))
  (hL : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf L)
  (hN : DCAG.SheafOfModules.IsInvertible A.left.presheaf A.left.ringCatIsSheaf N)
  (hLN : DCAG.SheafOfModules.IsTrivial A.left.presheaf A.left.ringCatIsSheaf
    (schemeTensor A.left L N))

include hLN in
/-- For `M = m^*L ⊗ p₁^*N ⊗ p₂^*N` with `L ⊗ N` trivial and `a, b, c : B ⟶ A`, the classes of the
inverse images of `M` under `(a, b)` and `(b, c)` add up to that under `(a c, b)`: the theorem of
the cube for `a`, `b`, `c`. -/
theorem pullbackPicardClass_mumfordSheaf_add {B : Over (Spec (.of k))} (a b c : B ⟶ A) :
    pullbackPicardClass (lift a b).left (mumfordSheaf A L N)
        (isInvertible_mumfordSheaf A L N hL hN) +
      pullbackPicardClass (lift b c).left (mumfordSheaf A L N)
        (isInvertible_mumfordSheaf A L N hL hN) =
      pullbackPicardClass (lift (a * c) b).left (mumfordSheaf A L N)
        (isInvertible_mumfordSheaf A L N hL hN) := by
  have : IsCommMonObj A := isCommMonObj_of_isProper_of_geometricallyIntegral A
  simp only [pullbackPicardClass_mumfordSheaf A L N hL hN,
    pullbackPicardClass_eq_neg_of_isTrivial A L N hL hN hLN]
  have hcube := pullbackPicardClass_cubeRelation_of_hasCubeRelation
    (hasCubeRelation_of_isAlgClosed A) L hL a b c
  rw [mul_right_comm a c b]
  have key {G : Type _} [AddCommGroup G] (s x y z xy xz yz : G)
      (h : s + x + y + z = xy + xz + yz) :
      xy + -x + -y + (yz + -y + -z) = s + -xz + -y := by
    rw [eq_sub_of_add_eq (eq_sub_of_add_eq (eq_sub_of_add_eq h))]
    abel
  exact key _ _ _ _ _ _ _ hcube

include hL hN hLN in
/-- For invertible modules `L`, `N` on an abelian variety `A` with `L ⊗ N` trivial, and
`M = m^*L ⊗ p₁^*N ⊗ p₂^*N`, there is an isomorphism `p₁₂^*M ⊗ p₂₃^*M ≅ n^*M` on
`A × A × A`, where `n (a, b, c) = (a + c, b)`. -/
theorem nonempty_mumfordSheaf_kernel_iso :
    Nonempty (schemeTensor ((A ⊗ A) ⊗ A).left
        (pullbackOver (fst (A ⊗ A) A) (mumfordSheaf A L N))
        (pullbackOver (lift (fst (A ⊗ A) A ≫ snd A A) (snd (A ⊗ A) A)) (mumfordSheaf A L N)) ≅
      pullbackOver (lift ((fst (A ⊗ A) A ≫ fst A A) * snd (A ⊗ A) A)
        (fst (A ⊗ A) A ≫ snd A A)) (mumfordSheaf A L N)) := by
  have hM := isInvertible_mumfordSheaf A L N hL hN
  have h₁₂ : fst (A ⊗ A) A = lift (fst (A ⊗ A) A ≫ fst A A) (fst (A ⊗ A) A ≫ snd A A) := by
    rw [← comp_lift, lift_fst_snd, Category.comp_id]
  have h₁ := isInvertible_pullbackOver (fst (A ⊗ A) A) _ hM
  have h₂ := isInvertible_pullbackOver (lift (fst (A ⊗ A) A ≫ snd A A) (snd (A ⊗ A) A)) _ hM
  refine (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _
    (DCAG.SheafOfModules.isInvertible_schemeTensor _ _ _ h₁ h₂)
    (isInvertible_pullbackOver _ _ hM)).1 ?_
  rw [← DCAG.SheafOfModules.picardClass_tensorSheaf _ _ _ _ h₁ h₂,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hM,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hM,
    ← DCAG.SheafOfModules.pullbackPicardClass_eq_picardClass _ _ hM]
  conv_lhs => enter [1, 1, 1]; rw [h₁₂]
  exact pullbackPicardClass_mumfordSheaf_add A L N hL hN hLN _ _ _

/-- **`p₁₂^*𝒫 ⊗ p₂₃^*𝒫 ≅ n^*𝒫`** on `A × A × A`, for the Poincaré sheaf `𝒫` of an abelian variety
`A` of dimension one over an algebraically closed field, where `n (a, b, c) = (a + c, b)`. -/
theorem nonempty_poincareSheaf_kernel_iso (hA : topologicalKrullDim A.left = 1) :
    Nonempty (schemeTensor ((A ⊗ A) ⊗ A).left
        ((Scheme.Modules.pullback (fst (A ⊗ A) A).left).obj (poincareSheaf A))
        ((Scheme.Modules.pullback
          (lift (fst (A ⊗ A) A ≫ snd A A) (snd (A ⊗ A) A)).left).obj (poincareSheaf A)) ≅
      (Scheme.Modules.pullback (lift ((fst (A ⊗ A) A ≫ fst A A) * snd (A ⊗ A) A)
        (fst (A ⊗ A) A ≫ snd A A)).left).obj (poincareSheaf A)) :=
  nonempty_mumfordSheaf_kernel_iso A _ _ (isInvertible_invertibleSheaf_unitIdeal A hA)
    (isInvertible_negativeTwist_unitIdeal A hA)
    (isTrivial_invertibleSheaf_tensor_negativeTwist_unitIdeal A hA)

end DCAG.Examples
