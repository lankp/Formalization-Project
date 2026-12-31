/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE
public import TriangulatedCategories.PreferredEquivalence.CompactTStructure
public import TriangulatedCategories.PreferredEquivalence.Gluing
public import TriangulatedCategories.PreferredEquivalence.PreferredClass
import TriangulatedCategories.WeakApproximability.Characterizations

/-!
# The glued and the standard `t`-structure along a recollement

Let `D_Z → D → D_U` be a recollement (`DCAG.WeakApproximability.Recollement`) with `t`-structures
`sZ`, `sD`, `sU` (the standard ones in the application) and `tZ`, `tU` (the compactly generated
ones).  If `i^*` is right `t`-exact, `i_*` has finite amplitude, `j_!` preserves and reflects the
aisles, and `sZ`, `sU` are equivalent to `tZ`, `tU`, then `sD` is equivalent to the `t`-structure
glued from `tZ` and `tU`.  This is the categorical part of the proof that, for an elementary
distinguished square of algebraic spaces `U ⟶ X ⟵ Y`, the standard `t`-structures of `X` are in the
preferred equivalence class if those of `U` and `Y` are ([GL26, Lemma A.8]).

## Main results

* `DCAG.PreferredEquivalence.le_jStar_of_le`: the bound `j^* sD^{≤ n} ⊆ sU^{≤ n + a + 1}`, for the
  amplitude `a` of `i_*`.
* `DCAG.PreferredEquivalence.le_gluedLe_of_le`: some `sD^{≤ -N}` lies in the glued aisle.
* `DCAG.PreferredEquivalence.gluedLe_le_le`: the glued aisle lies in some `sD^{≤ N}`.
* `DCAG.PreferredEquivalence.tStructureEquivalent_of_gluedLe`: hence the standard
  `t`-structure is equivalent to every `t`-structure whose aisle is the glued aisle.
* `DCAG.PreferredEquivalence.inPreferredClass_of_recollement`: `sD` is in the preferred equivalence
  class, if `D` has a compact generator in `sD^{≤ 0}` and `sZ` and `sU` are equivalent to compactly
  generated `t`-structures.

## Implementation notes

In the application `j : U ⟶ X` is an open immersion with closed complement `Z`, and `W` a closed
subset of `|X|` ([GL26, Lemma A.4]).  The closed part `D_Z` of the recollement is
`D_{qc,|U| ∩ W}(U)`, with `i^* = Lj^*` and `i_* = Rj_*`, and its open part `D_U` is
`D_{qc,Z ∩ W}(X)`, with `j_!` the inclusion into `D_{qc,W}(X)` and `j^*` its right adjoint.
Compactness, generation and compactly generated aisles are those of
`library/TriangulatedCategories/PreferredEquivalence/Gluing.lean`, for a coproduct universe `w`.

## References

* [GL26, Lemma A.8]
* [Nee24, Definition 2.9]

## Tags

recollement, t-structure, gluing
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated
open CategoryTheory.Pretriangulated DCAG.WeakApproximability

namespace DCAG.PreferredEquivalence

universe w vZ vD vU uZ uD uU

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]
  (R : Recollement DZ D DU) (sZ : TStructure DZ) (sD : TStructure D) (sU : TStructure DU)

/-- The right amplitude of `j^*`, for a recollement `D_Z → D → D_U` with `t`-structures
`sZ`, `sD`, `sU`: if `i^*` is right `t`-exact (`hi`), `i_*` has amplitude `a ≥ 0` (`ha`) and `j_!`
reflects the aisles (`hj`), then `j^*` sends `sD^{≤ n}` into `sU^{≤ n + a + 1}`. -/
theorem le_jStar_of_le {a : ℤ} (ha0 : 0 ≤ a)
    (hi : ∀ (n : ℤ) (E : D), sD.le n E → sZ.le n (R.iStar.obj E))
    (ha : ∀ (n : ℤ) (F : DZ), sZ.le n F → sD.le (n + a) (R.iLower.obj F))
    (hj : ∀ (n : ℤ) (F : DU), sD.le n (R.jShriek.obj F) → sU.le n F)
    (n : ℤ) (E : D) (hE : sD.le n E) : sU.le (n + a + 1) (R.jStar.obj E) := by
  refine hj _ _ ?_
  have hT := inv_rot_of_distTriang _ (R.first_distinguished E)
  have h₁ : sD.IsLE (R.iLower.obj (R.iStar.obj E)) (n + a) := ⟨ha n _ (hi n E hE)⟩
  have h₁' : sD.IsLE ((R.iLower.obj (R.iStar.obj E))⟦(-1 : ℤ)⟧) (n + a + 1) :=
    sD.isLE_shift _ (n + a) (-1) (n + a + 1)
  have h₃ : sD.IsLE E (n + a + 1) := ⟨sD.le_monotone (by lia) _ hE⟩
  exact (sD.isLE₂ _ hT (n + a + 1) h₁' h₃).le

/-- A shift of the aisle of `sD` lies in the glued aisle: if `sZ^{≤ -c_U} ⊆ tZ^{≤ 0}` and
`sU^{≤ -c_Z} ⊆ tU^{≤ 0}`, and `N ≥ max {c_U, a + 1 + c_Z}`, then `sD^{≤ -N}` lies in the glued aisle
of `tZ` and `tU`. -/
theorem le_gluedLe_of_le {a cU cZ N : ℤ} (tZ : TStructure DZ) (tU : TStructure DU)
    (hi : ∀ (n : ℤ) (E : D), sD.le n E → sZ.le n (R.iStar.obj E))
    (hjs : ∀ (n : ℤ) (E : D), sD.le n E → sU.le (n + a + 1) (R.jStar.obj E))
    (hZ : sZ.le (-cU) ≤ tZ.le 0) (hU : sU.le (-cZ) ≤ tU.le 0)
    (hN₁ : cU ≤ N) (hN₂ : a + 1 + cZ ≤ N) :
    sD.le (-N) ≤ gluedLe R.iStar R.jStar tZ tU 0 := fun E hE ↦
  gluedLe_iff.2 ⟨hZ _ (sZ.le_monotone (by lia) _ (hi _ E hE)),
    hU _ (sU.le_monotone (by lia) _ (hjs _ E hE))⟩

/-- The glued aisle lies in a shift of the aisle of `sD`: if `tZ^{≤ 0} ⊆ sZ^{≤ c_U}` and
`tU^{≤ 0} ⊆ sU^{≤ c_Z}`, then the glued aisle of `tZ` and `tU` lies in `sD^{≤ max {a + c_U, c_Z}}`,
by the gluing triangle `j_! j^* E → E → i_* i^* E →`. -/
theorem gluedLe_le_le {a cU cZ : ℤ} (tZ : TStructure DZ) (tU : TStructure DU)
    (ha : ∀ (n : ℤ) (F : DZ), sZ.le n F → sD.le (n + a) (R.iLower.obj F))
    (hj : ∀ (n : ℤ) (F : DU), sU.le n F → sD.le n (R.jShriek.obj F))
    (hZ : tZ.le 0 ≤ sZ.le cU) (hU : tU.le 0 ≤ sU.le cZ) :
    gluedLe R.iStar R.jStar tZ tU 0 ≤ sD.le (max (a + cU) cZ) := fun E hE ↦ by
  have h₁ : sD.IsLE (R.jShriek.obj (R.jStar.obj E)) (max (a + cU) cZ) :=
    ⟨sD.le_monotone (le_max_right _ _) _ (hj _ _ (hU _ (gluedLe_iff.1 hE).2))⟩
  have h₃ : sD.IsLE (R.iLower.obj (R.iStar.obj E)) (max (a + cU) cZ) :=
    ⟨sD.le_monotone (by have := le_max_left (a + cU) cZ; lia) _
      (ha _ _ (hZ _ (gluedLe_iff.1 hE).1))⟩
  exact (sD.isLE₂ _ (R.first_distinguished E) _ h₁ h₃).le

/-- The `t`-structure `sD` is equivalent ([Nee24, Definition 2.9]) to every `t`-structure `tD` whose
aisle is the glued aisle of `tZ` and `tU`: this aisle lies between `sD^{≤ -N}` and `sD^{≤ N}` for
some `N` (`le_gluedLe_of_le`, `gluedLe_le_le`). -/
theorem tStructureEquivalent_of_gluedLe {a cU cZ : ℤ} (ha0 : 0 ≤ a)
    (tZ : TStructure DZ) (tU : TStructure DU) (tD : TStructure D)
    (htD : tD.le 0 = gluedLe R.iStar R.jStar tZ tU 0)
    (hi : ∀ (n : ℤ) (E : D), sD.le n E → sZ.le n (R.iStar.obj E))
    (ha : ∀ (n : ℤ) (F : DZ), sZ.le n F → sD.le (n + a) (R.iLower.obj F))
    (hj : ∀ (n : ℤ) (F : DU), sD.le n (R.jShriek.obj F) ↔ sU.le n F)
    (hZ₁ : sZ.le (-cU) ≤ tZ.le 0) (hZ₂ : tZ.le 0 ≤ sZ.le cU)
    (hU₁ : sU.le (-cZ) ≤ tU.le 0) (hU₂ : tU.le 0 ≤ sU.le cZ) :
    DCAG.WeakApproximability.TStructureEquivalent sD tD := by
  have hjs := le_jStar_of_le R sZ sD sU ha0 hi ha (fun n F ↦ (hj n F).1)
  refine tStructureEquivalent_iff.2
    ⟨max (max (max cU (a + 1 + cZ)) (max (a + cU) cZ)) 1, by lia, ?_, ?_⟩
  · rw [htD]
    refine le_trans (sD.le_monotone (by lia)) (le_gluedLe_of_le R sZ sD sU
      (N := max cU (a + 1 + cZ)) tZ tU hi hjs hZ₁ hU₁ (le_max_left _ _) (le_max_right _ _))
  · rw [htD]
    exact le_trans (gluedLe_le_le R sZ sD sU tZ tU ha (fun n F ↦ (hj n F).2) hZ₂ hU₂)
      (sD.le_monotone (by lia))

/-! ### The preferred equivalence class along a recollement -/

section Shift

variable {C : Type uD} [Category.{vD} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

omit [Preadditive C] [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- The class `{G[n] : n ≥ n₀}` only depends on the isomorphism class of `G`. -/
lemma shiftTail_eq_of_iso {G G' : C} (e : G ≅ G') (n₀ : ℤ) : shiftTail G n₀ = shiftTail G' n₀ := by
  funext X
  rw [shiftTail_iff, shiftTail_iff]
  exact propext ⟨fun ⟨n, hn, ⟨i⟩⟩ ↦ ⟨n, hn, ⟨i ≪≫ (shiftFunctor C n).mapIso e⟩⟩,
    fun ⟨n, hn, ⟨i⟩⟩ ↦ ⟨n, hn, ⟨i ≪≫ (shiftFunctor C n).mapIso e.symm⟩⟩⟩

end Shift

/-- `i^*(G'[m] ⊕ j_! G_U) ≅ (i^* G')[m]`, since `i^* j_! = 0`: the generator `i^* G` of `D_Z` in
`glued_tStructure_of_recollement` is `(i^* G')[m]`. -/
noncomputable def iStarBiprodShiftIso (G' : D) (GU : DU) (m : ℤ) :
    R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU) ≅ (R.iStar.obj G')⟦m⟧ :=
  haveI := preservesBinaryBiproducts_of_preservesBiproducts R.iStar
  R.iStar.mapBiprod _ _ ≪≫
    (isoBiprodZero (IsZero.of_iso (Functor.zero_obj GU) (R.jShriekCompIStarIso.app GU))).symm ≪≫
    (R.iStar.commShiftIso m).app G'

/-- **The preferred equivalence class along a recollement** (the categorical part of
[GL26, Lemma A.8]).  Let `D_Z → D → D_U` be a recollement with `t`-structures `sZ`, `sD`, `sU` (in
the application `D_{qc,|U| ∩ W}(U) → D_{qc,W}(X) → D_{qc,Z ∩ W}(X)` with the standard
`t`-structures).  Assume

* `i^*` is right `t`-exact (`hi`), `i_*` has amplitude `a ≥ 0` (`ha`), `j_!` preserves and
  reflects the aisles (`hj`);
* `P` is a compact generator of `D` with `P ∈ sD^{≤ 0}`, and `i^* P` is a compact generator of
  `D_Z`;
* `P_Z` is a compact object of `D_U` and `sU` is equivalent to the `t`-structure `tU` compactly
  generated by `P_Z`;
* `sZ` is equivalent to the `t`-structure compactly generated by any compact generator of `D_Z`.

Then `sD` is in the preferred equivalence class: the bound `le_jStar_of_le` for `j^*` gives `m > 0`
with `j^* P ∈ tU^{≤ m}`; by `glued_tStructure_of_recollement`, `P[m] ⊕ j_! P_Z` is a compact
generator of `D` whose compactly generated `t`-structure is the gluing of the `t`-structure
compactly generated by `i^* P[m]` and `tU`; this one is equivalent to `sD` by
`tStructureEquivalent_of_gluedLe`. -/
theorem inPreferredClass_of_recollement [LocallySmall.{w} DZ] [HasCoproducts.{w} DZ]
    [LocallySmall.{w} D] [HasCoproducts.{w} D] {a : ℤ} (ha0 : 0 ≤ a)
    (hi : ∀ (n : ℤ) (E : D), sD.le n E → sZ.le n (R.iStar.obj E))
    (ha : ∀ (n : ℤ) (F : DZ), sZ.le n F → sD.le (n + a) (R.iLower.obj F))
    (hj : ∀ (n : ℤ) (F : DU), sD.le n (R.jShriek.obj F) ↔ sU.le n F)
    (P : D) (hPc : IsCompactAb.{w} P) (hPg : IsZeroDetecting P) (hP0 : sD.le 0 P)
    (hiPc : IsCompactAb.{w} (R.iStar.obj P)) (hiPg : IsZeroDetecting (R.iStar.obj P))
    (PZ : DU) (hPZc : IsCompactAb.{w} PZ)
    (tU : TStructure DU) (htU : tU.le 0 = Coprod.{w} (shiftTail PZ 0))
    (hU : DCAG.WeakApproximability.TStructureEquivalent sU tU)
    (hZ : ∀ GZ : DZ, IsCompactAb.{w} GZ → IsZeroDetecting GZ →
      ∀ tZ : TStructure DZ, tZ.le 0 = Coprod.{w} (shiftTail GZ 0) →
        DCAG.WeakApproximability.TStructureEquivalent sZ tZ) :
    InPreferredClass.{w} sD := by
  -- the right amplitude of `j^*`
  have hjs := le_jStar_of_le R sZ sD sU ha0 hi ha (fun n F ↦ (hj n F).1)
  -- the constant `c_Z`, and `m = a + 1 + c_Z > 0` with `j^* P ∈ tU^{≤ m}`
  obtain ⟨cZ, hcZ, hU₁, hU₂⟩ := tStructureEquivalent_iff.1 hU
  have hjP : tU.le (a + 1 + cZ) (R.jStar.obj P) := by
    have h := DCAG.PreferredEquivalence.shift_aisle_inclusion hU₁ (-(a + 1 + cZ))
    rw [show -cZ - -(a + 1 + cZ) = 0 + a + 1 by lia,
      show (0 : ℤ) - -(a + 1 + cZ) = a + 1 + cZ by lia] at h
    exact h _ (hjs 0 P hP0)
  -- the gluing of compactly generated `t`-structures along the recollement
  obtain ⟨hGc, hGg, -, -, hA1⟩ :=
    glued_tStructure_of_recollement R PZ hPZc P hPc hPg tU htU (a + 1 + cZ) hjP
  -- the `t`-structure on `D_Z` compactly generated by `i^* P[m]`, and the constant `c_U`
  obtain ⟨tZ, htZ⟩ := exists_tStructure_le_zero_eq_coprod.{w} ((R.iStar.obj P)⟦a + 1 + cZ⟧)
    (isCompactAb_shift _ _ hiPc)
  obtain ⟨cU, -, hZ₁, hZ₂⟩ := tStructureEquivalent_iff.1 <| hZ _ (isCompactAb_shift _ _ hiPc)
    (WeakApproximability.isZeroDetecting_shift _ _ hiPg) tZ htZ
  have htZ' : tZ.le 0 = Coprod.{w}
      (shiftTail (R.iStar.obj (P⟦a + 1 + cZ⟧ ⊞ R.jShriek.obj PZ)) 0) := by
    rw [htZ, shiftTail_eq_of_iso (iStarBiprodShiftIso R P PZ (a + 1 + cZ)) 0]
  -- the `t`-structure compactly generated by `P[m] ⊕ j_! P_Z` is the glued one
  obtain ⟨tD, htD⟩ := exists_tStructure_le_zero_eq_coprod.{w} (P⟦a + 1 + cZ⟧ ⊞ R.jShriek.obj PZ)
    hGc
  exact inPreferredClass_iff.2 ⟨_, tD, hGc, hGg, htD,
    tStructureEquivalent_of_gluedLe R sZ sD sU ha0 tZ tU tD
    (htD.trans (hA1 tZ htZ').1) hi ha hj hZ₁ hZ₂ hU₁ hU₂⟩

end DCAG.PreferredEquivalence
