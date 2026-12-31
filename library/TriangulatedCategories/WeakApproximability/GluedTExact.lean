/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.FullyFaithful
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.Tactic
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.Aisle
import TriangulatedCategories.WeakApproximability.Characterizations

/-!
# Lemma 4.2: degrees and right `t`-exactness for a glued `t`-structure

This file formalizes Lemma 4.2 of P. Lank and B. Pauwels,
*Gluing weak approximability along recollements*.

The degree-zero aisle of the glued `t`-structure is specified by the two
conditions involving `i^*` and `j^*`.  The results hold for every
`tD : TStructure D` with `tD.le 0 = gluedLe ... 0`; such a `t`-structure is
constructed in `library/TriangulatedCategories/WeakApproximability/GluedTStructure.lean`
(`gluedTStructure`).  Commutation of `i^*` and `j^*` with integer shifts is
supplied by `Functor.CommShift` instances, and the recollement enters through
its functors, adjunctions, full faithfulness and vanishing composites.

## Main definitions

The definitions of this subject that the statements of [LP26] use are in
`library/TriangulatedCategories/WeakApproximability/Defs.lean`.

## Main results

* `DCAG.WeakApproximability.le_eq_gluedLe`: Lemma 4.2, shifted description of the glued
  aisle: if `tD^{≤0} = {E : i^*E ∈ D_Z^{≤0}, j^*E ∈ D_U^{≤0}}`, then
  `tD^{≤n} = {E : i^*E ∈ D_Z^{≤n}, j^*E ∈ D_U^{≤n}}` for every `n`.
* `DCAG.WeakApproximability.le_iStar_obj_of_le`: Lemma 4.2, first containment:
  `i^* D^{≤n} ⊆ D_Z^{≤n}`.
* `DCAG.WeakApproximability.le_jStar_obj_of_le`: Lemma 4.2, second containment:
  `j^* D^{≤n} ⊆ D_U^{≤n}`.
* `DCAG.WeakApproximability.le_iLower_obj_of_le`: Lemma 4.2, third containment:
  `i_* D_Z^{≤n} ⊆ D^{≤n}`.
* `DCAG.WeakApproximability.le_jShriek_obj_of_le`: Lemma 4.2, fourth containment:
  `j_! D_U^{≤n} ⊆ D^{≤n}`.

## References

* [LP26, Lemma 4.2]
-/

public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject

universe vD uD vZ uZ vU uU

variable {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
variable {DZ : Type uZ} [Category.{vZ} DZ] [Preadditive DZ] [HasZeroObject DZ]
  [HasShift DZ ℤ] [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [Pretriangulated DZ]
variable {DU : Type uU} [Category.{vU} DU] [Preadditive DU] [HasZeroObject DU]
  [HasShift DU ℤ] [∀ (n : ℤ), (shiftFunctor DU n).Additive] [Pretriangulated DU]

/-- Membership in degree `n` is equivalent to membership of the `n`-fold shift
in degree zero.  This is the elementwise version of `TStructure.shift_le`. -/
lemma le_iff_shift_zero {C : Type uD} [Category.{vD} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
    (t : TStructure C) (n : ℤ) (X : C) :
    t.le n X ↔ t.le 0 (X⟦n⟧) := by
  constructor
  · intro hX
    exact t.le_shift n n 0 (by lia) X hX
  · intro hX
    have h := t.le_shift 0 (-n) n (by lia) (X⟦n⟧) hX
    exact (t.le n).prop_of_iso (shiftShiftNeg X n) h

/-- A functor that commutes with shifts and is right `t`-exact in degree `0` is so in every
degree. -/
lemma le_obj_of_le_zero_obj (F : D ⥤ DZ) [F.CommShift ℤ] (t : TStructure D) (t' : TStructure DZ)
    (h : ∀ X, t.le 0 X → t'.le 0 (F.obj X)) (n : ℤ) {X : D} (hX : t.le n X) :
    t'.le n (F.obj X) := by
  rw [le_iff_shift_zero] at hX ⊢
  exact (t'.le 0).prop_of_iso ((F.commShiftIso n).app X) (h _ hX)

omit [Preadditive D] [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated D] in
/-- The two gluing conditions commute with the degree shift. -/
lemma gluedLe_zero_shift_iff (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tZ : TStructure DZ) (tU : TStructure DU) (n : ℤ) (E : D) :
    gluedLe iStar jStar tZ tU 0 (E⟦n⟧) ↔ gluedLe iStar jStar tZ tU n E := by
  constructor
  · rintro ⟨hi, hj⟩
    constructor
    · rw [le_iff_shift_zero]
      exact (tZ.le 0).prop_of_iso ((iStar.commShiftIso n).app E) hi
    · rw [le_iff_shift_zero]
      exact (tU.le 0).prop_of_iso ((jStar.commShiftIso n).app E) hj
  · rintro ⟨hi, hj⟩
    rw [le_iff_shift_zero] at hi hj
    exact ⟨(tZ.le 0).prop_of_iso ((iStar.commShiftIso n).app E).symm hi,
      (tU.le 0).prop_of_iso ((jStar.commShiftIso n).app E).symm hj⟩

/-- **Lemma 4.2** (`lem:glued`), shifted description of the glued aisle.  If `tD` is the
glued `t`-structure, in the sense that its degree-zero aisle is
`gluedLe iStar jStar tZ tU 0`, then for every integer `n` its degree-`n` aisle is detected by
`i^*` and `j^*` in degree `n`.

The existence of `tD` is assumed; only its degree-zero gluing identity is
needed.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, $\mathcal{D}^{\leq n} = \{E\in \mathcal{D} :\
i^\ast E\in \mathcal{D}_Z^{\leq n}\ \textrm{and}\ j^\ast E\in \mathcal{D}_U^{\leq n}\}.$

In place of the recollement, `iStar` and `jStar` are arbitrary functors commuting with shifts. -/
@[paper LP26 "lem:glued" "(aisles)"]
theorem le_eq_gluedLe (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ) :
    tD.le n = gluedLe iStar jStar tZ tU n := by
  ext E
  rw [le_iff_shift_zero tD n E, hzero]
  exact gluedLe_zero_shift_iff iStar jStar tZ tU n E

/-- **Lemma 4.2** (`lem:glued`), first containment: `i^* D^{≤n} ⊆ D_Z^{≤n}`.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, […] In particular, $i^\ast \mathcal{D}^{\leq
n}\subseteq \mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq
n}, \qquad i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_!
\mathcal{D}_U^{\leq n}\subseteq \mathcal{D}^{\leq n}.$

In place of the recollement, `iStar` and `jStar` are arbitrary functors, and `iStar` commutes with
shifts. -/
@[paper LP26 "lem:glued" "(i^*)"]
theorem le_iStar_obj_of_le (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ)
    {E : D} (hE : tD.le n E) : tZ.le n (iStar.obj E) :=
  le_obj_of_le_zero_obj iStar tD tZ (fun X hX ↦ by rw [hzero, gluedLe_iff] at hX; exact hX.1) n hE

/-- **Lemma 4.2** (`lem:glued`), second containment: `j^* D^{≤n} ⊆ D_U^{≤n}`.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, […] In particular, $i^\ast \mathcal{D}^{\leq
n}\subseteq \mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq
n}, \qquad i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_!
\mathcal{D}_U^{\leq n}\subseteq \mathcal{D}^{\leq n}.$

In place of the recollement, `iStar` and `jStar` are arbitrary functors, and `jStar` commutes with
shifts. -/
@[paper LP26 "lem:glued" "(j^*)"]
theorem le_jStar_obj_of_le (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ)
    {E : D} (hE : tD.le n E) : tU.le n (jStar.obj E) :=
  le_obj_of_le_zero_obj jStar tD tU (fun X hX ↦ by rw [hzero, gluedLe_iff] at hX; exact hX.2) n hE

/-- **Lemma 4.2** (`lem:glued`), third containment: `i_* D_Z^{≤n} ⊆ D^{≤n}`.
The counit of `i^* ⊣ i_*` is an isomorphism because `i_*` is fully faithful,
and `j^*i_*` vanishes.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, […] In particular, $i^\ast \mathcal{D}^{\leq
n}\subseteq \mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq
n}, \qquad i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_!
\mathcal{D}_U^{\leq n}\subseteq \mathcal{D}^{\leq n}.$

In place of the recollement, the statement takes functors `iStar` and `jStar` with `iStar`
commuting with shifts, a fully faithful right adjoint `iLower` of `iStar`, and
`iLower ⋙ jStar ≅ 0`. -/
@[paper LP26 "lem:glued" "(i_*)"]
theorem le_iLower_obj_of_le (iStar : D ⥤ DZ) (iLower : DZ ⥤ D) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0)
    (adj : iStar ⊣ iLower) [iLower.Full] [iLower.Faithful]
    (hvanish : iLower ⋙ jStar ≅ 0) (n : ℤ)
    {Y : DZ} (hY : tZ.le n Y) : tD.le n (iLower.obj Y) := by
  let := adj.rightAdjointCommShift ℤ
  refine le_obj_of_le_zero_obj iLower tZ tD (fun X hX ↦ ?_) n hY
  rw [hzero, gluedLe_iff]
  exact ⟨(tZ.le 0).prop_of_iso (asIso (adj.counit.app X)).symm hX,
    (tU.isLE_of_isZero (IsZero.of_iso (Functor.zero_obj X) (hvanish.app X)) 0).le⟩

/-- **Lemma 4.2** (`lem:glued`), fourth containment: `j_! D_U^{≤n} ⊆ D^{≤n}`.
The unit of `j_! ⊣ j^*` is an isomorphism because `j_!` is fully faithful,
and `i^*j_!` vanishes.

Source statement: Assume \Cref{setup:recollement}. Consider $t$-structures $(\mathcal{D}_Z^{\leq
0},\mathcal{D}_Z^{\geq 0})$ and $(\mathcal{D}_U^{\leq 0},\mathcal{D}_U^{\geq 0})$ respectively on
$\mathcal{D}_Z$ and $\mathcal{D}_U$. Denote by $(\mathcal{D}^{\leq 0},\mathcal{D}^{\geq 0})$ the
glued $t$-structure. For every $n\in \mathbb{Z}$, […] In particular, $i^\ast \mathcal{D}^{\leq
n}\subseteq \mathcal{D}_Z^{\leq n}, \qquad j^\ast \mathcal{D}^{\leq n}\subseteq \mathcal{D}_U^{\leq
n}, \qquad i_\ast \mathcal{D}_Z^{\leq n}\subseteq \mathcal{D}^{\leq n}, \qquad j_!
\mathcal{D}_U^{\leq n}\subseteq \mathcal{D}^{\leq n}.$

In place of the recollement, the statement takes functors `iStar` and `jStar` with `jStar`
commuting with shifts, a fully faithful left adjoint `jShriek` of `jStar`, and
`jShriek ⋙ iStar ≅ 0`. -/
@[paper LP26 "lem:glued" "(j_!)"]
theorem le_jShriek_obj_of_le (iStar : D ⥤ DZ) (jShriek : DU ⥤ D) (jStar : D ⥤ DU)
    [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0)
    (adj : jShriek ⊣ jStar) [jShriek.Full] [jShriek.Faithful]
    (hvanish : jShriek ⋙ iStar ≅ 0) (n : ℤ)
    {Y : DU} (hY : tU.le n Y) : tD.le n (jShriek.obj Y) := by
  let := adj.leftAdjointCommShift ℤ
  refine le_obj_of_le_zero_obj jShriek tU tD (fun X hX ↦ ?_) n hY
  rw [hzero, gluedLe_iff]
  exact ⟨(tZ.isLE_of_isZero (IsZero.of_iso (Functor.zero_obj X) (hvanish.app X)) 0).le,
    (tU.le 0).prop_of_iso (asIso (adj.unit.app X)) hX⟩

end DCAG.WeakApproximability
