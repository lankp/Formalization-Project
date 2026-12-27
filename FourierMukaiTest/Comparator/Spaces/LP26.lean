/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Defs
import StacksFrontier.CategoryTheory.Bicategory.Grpd
import FourierMukai.WeakApproximability.Gluing

/-!
# The solution of the second-tier comparator for [LP26]

Each statement of `Preprints/Spaces/LP26.lean`, proved by one application of the library's tagged
theorem: the solution module of `comparator/Spaces/LP26.json`.
-/

namespace LP26

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
attribute [local instance 10000] Pretriangulated.instHasBinaryBiproducts
universe v uZ uD uU
variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [IsTriangulated DZ] [IsTriangulated D] [IsTriangulated DU]
  [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]

/-- **Theorem 1.1**, by
`FourierMukai.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement`. -/
theorem thm_glueing_weak_approx (R : Recollement DZ D DU)
    (hZ : IsWeaklyApproximable.{v} DZ) (hU : IsWeaklyApproximable.{v} DU)
    (G' : D) (hG'c : IsCompactAb.{v} G') (hG'g : IsZeroDetecting G') :
    IsWeaklyApproximable.{v} D ↔ ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 :=
  FourierMukai.WeakApproximability.isWeaklyApproximable_iff_hom_shift_eq_zero_of_recollement R hZ hU
    G' hG'c
    hG'g

omit [HasCoproducts.{v} DZ] in
/-- **Lemma 4.3 (1)**, by
`FourierMukai.WeakApproximability.exists_nonneg_le_jStar_obj_of_isZeroDetecting`. -/
theorem lem_normalize1 (R : Recollement DZ D DU) (hU : IsWeaklyApproximable.{v} DU) (G' : D)
    (hG'c : IsCompactAb.{v} G') (hG'g : IsZeroDetecting G')
    (hG' : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0)
    (GU : DU) (hGUc : IsCompactAb.{v} GU) (hGUg : IsZeroDetecting GU)
    (tU : Triangulated.TStructure DU) (htU : tU.le 0 = Coprod.{v} (shiftTail GU 0)) :
    ∃ m : ℤ, 0 ≤ m ∧ tU.le m (R.jStar.obj G') :=
  FourierMukai.WeakApproximability.exists_nonneg_le_jStar_obj_of_isZeroDetecting R hU G' hG'c hG'g
    hG' GU
    hGUc hGUg tU htU

omit [HasCoproducts.{v} DZ] [HasCoproducts.{v} DU] in
/-- **Lemma 4.3 (4)**, by
`FourierMukai.WeakApproximability.eventually_hom_biprod_shift_jShriek_eq_zero`. -/
theorem lem_normalize4 (R : Recollement DZ D DU) (G' : D) (hG'c : IsCompactAb.{v} G')
    (hG'g : IsZeroDetecting G') (hG' : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0)
    (GU : DU) (hGUc : IsCompactAb.{v} GU) (m : ℤ) :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n →
      ∀ f : (G'⟦m⟧ ⊞ R.jShriek.obj GU) ⟶ (G'⟦m⟧ ⊞ R.jShriek.obj GU)⟦n⟧, f = 0 :=
  FourierMukai.WeakApproximability.eventually_hom_biprod_shift_jShriek_eq_zero R G' GU m hG'c hG'g
    hG' hGUc

/-- **Setup 4.4**, existence, by
`FourierMukai.WeakApproximability.exists_gluingSetup_of_le`. -/
theorem setup_standing (R : Recollement DZ D DU) (hZ : IsWeaklyApproximable.{v} DZ)
    (hU : IsWeaklyApproximable.{v} DU) (G' : D) (hG'c : IsCompactAb.{v} G')
    (hG'g : IsZeroDetecting G')
    (hG' : ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0)
    (GU : DU) (hGUc : IsCompactAb.{v} GU) (hGUg : IsZeroDetecting GU)
    (tU : Triangulated.TStructure DU) (htU : tU.le 0 = Coprod.{v} (shiftTail GU 0))
    (m : ℤ) (hm : tU.le m (R.jStar.obj G')) :
    ∃ S : GluingSetup DZ D DU,
      S.R = R ∧ S.G' = G' ∧ S.GU = GU ∧ S.tU = tU ∧ S.m = m :=
  FourierMukai.WeakApproximability.exists_gluingSetup_of_le R hZ hU G' hG'c hG'g hG' GU hGUc hGUg
    tU htU m hm

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  [HasCoproducts.{v} C]

/-- **Remark 5.1**, the "only if" direction, by
`FourierMukai.WeakApproximability.eventually_hom_shift_eq_zero_of_isWeaklyApproximable`. -/
theorem remark_5_1_only_if (h : IsWeaklyApproximable.{v} C) {G' : C} (hG'c : IsCompactAb.{v} G') :
    ∃ N : ℤ, ∀ n : ℤ, N ≤ n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 :=
  FourierMukai.WeakApproximability.eventually_hom_shift_eq_zero_of_isWeaklyApproximable h hG'c

end

end LP26
