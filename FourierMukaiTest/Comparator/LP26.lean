/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Defs
import FourierMukai.PreferredEquivalence.PreferredClass
import FourierMukai.WeakApproximability.Aisle
import FourierMukai.WeakApproximability.AisleVanishing
import FourierMukai.WeakApproximability.Closure
import FourierMukai.WeakApproximability.Functoriality
import FourierMukai.WeakApproximability.GluedAisle
import FourierMukai.WeakApproximability.GluedTExact
import FourierMukai.WeakApproximability.GluingConverse
import FourierMukai.WeakApproximability.HomVanishing
import FourierMukai.WeakApproximability.IteratedApproximation
import FourierMukai.WeakApproximability.LiftableClosure
import FourierMukai.WeakApproximability.Octahedron
import FourierMukai.WeakApproximability.Shift

/-!
# The solution of the comparator for [LP26]

The statements of `Preprints/LP26.lean`, with the same names, each proved by one application of
the library's tagged theorem.  Lake's comparator (`comparator/LP26.json`) checks that the two
agree and that the proofs use the three standard axioms only.
-/

namespace LP26

section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe w v u
variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T]

/-- **Lemma 3.3**, by `FourierMukai.WeakApproximability.mem_le_zero_of_distinguished_triangle`. -/
theorem lem_aisle
    (t : TStructure T) {E F D : T} (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang T) {m : ℤ} (hm : 1 ≤ m)
    (hF : t.le 0 F) (hD : t.le (-m) D) : t.le 0 E :=
  FourierMukai.WeakApproximability.mem_le_zero_of_distinguished_triangle
    (T := T) (t := t) (E := E) (F := F) (D := D) (f := f) (g := g) (h := h) (hT := hT) (m := m)
    (hm := hm) (hF := hF) (hD := hD)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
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

/-- **Lemma 4.6**, by `FourierMukai.WeakApproximability.GluingSetup.nonempty_pLift_shift_iStar_obj`.
-/
theorem lem_onecell (S : GluingSetup DZ D DU) [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {Y : D} (hY : S.tD.le (S.A + 1) Y) {n : ℤ} (hn₁ : -S.A - 1 ≤ n) (hn₂ : n ≤ S.A)
    (f' : (S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU))⟦n⟧ ⟶ S.R.iStar.obj Y) :
    Nonempty (PLift S.R.iStar
      (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓ S.tD.le (S.A + 1))
      f') :=
  S.nonempty_pLift_shift_iStar_obj hY hn₁ hn₂ f'

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.5**, by `FourierMukai.WeakApproximability.eq_zero_of_le_neg_of_le_zero_eq_coprod`. -/
theorem lem_hom_vanishing (t : TStructure C) (H : C) [IsCompactAb.{v} H] (n₀ : ℤ)
    (hgen : t.le 0 = Coprod.{v} (shiftTail H 0))
    (h : ∀ n : ℤ, n₀ ≤ n → ∀ f : H ⟶ H⟦n⟧, f = 0)
    {Y : C} (hY : t.le (-n₀) Y) : ∀ f : H ⟶ Y, f = 0 :=
  FourierMukai.WeakApproximability.eq_zero_of_le_neg_of_le_zero_eq_coprod
    (C := C) (t := t) (H := H) (n₀ := n₀) (hgen := hgen) (h := h) (Y := Y) (hY := hY)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by
`FourierMukai.WeakApproximability.envelope_isClosedUnderColimitsOfShape_discrete`. -/
theorem lem_closures1_coproducts [HasCoproducts.{v} C] (J : Type v) :
    (envelope.{v} H a b).IsClosedUnderColimitsOfShape (Discrete J) :=
  FourierMukai.WeakApproximability.envelope_isClosedUnderColimitsOfShape_discrete
    (C := C) (H := H) (a := a) (b := b) (J := J)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `FourierMukai.WeakApproximability.envelope_isTriangulatedClosed₂`. -/
theorem lem_closures1_extensions : (envelope.{v} H a b).IsTriangulatedClosed₂ :=
  FourierMukai.WeakApproximability.envelope_isTriangulatedClosed₂
    (C := C) (H := H) (a := a) (b := b)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `FourierMukai.WeakApproximability.envelope_isStableUnderRetracts`. -/
theorem lem_closures1_direct_summands : (envelope.{v} H a b).IsStableUnderRetracts :=
  FourierMukai.WeakApproximability.envelope_isStableUnderRetracts
    (C := C) (H := H) (a := a) (b := b)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `FourierMukai.WeakApproximability.envelope_isClosedUnderIsomorphisms`. -/
theorem lem_closures1_strictly_full : (envelope.{v} H a b).IsClosedUnderIsomorphisms :=
  FourierMukai.WeakApproximability.envelope_isClosedUnderIsomorphisms
    (C := C) (H := H) (a := a) (b := b)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `FourierMukai.WeakApproximability.shiftInterval_le_envelope`. -/
theorem lem_closures1_contains_shiftInterval : shiftInterval H a b ≤ envelope.{v} H a b :=
  FourierMukai.WeakApproximability.shiftInterval_le_envelope
    (C := C) (H := H) (a := a) (b := b)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `FourierMukai.WeakApproximability.envelope_le_of_shiftInterval_le`. -/
theorem lem_closures1_smallest {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [∀ (J : Type v), Q.IsClosedUnderColimitsOfShape (Discrete J)]
    [Q.IsTriangulatedClosed₂] [Q.IsStableUnderRetracts]
    (hQ : shiftInterval H a b ≤ Q) : envelope.{v} H a b ≤ Q :=
  FourierMukai.WeakApproximability.envelope_le_of_shiftInterval_le
    (C := C) (H := H) (a := a) (b := b) (Q := Q) (hQ := hQ)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(2)**, by `FourierMukai.WeakApproximability.shiftImage_envelope`. -/
theorem lem_closures2_shift (H : C) (a b s : ℤ) :
    shiftImage (envelope.{v} H a b) s = envelope.{v} H (a - s) (b - s) :=
  FourierMukai.WeakApproximability.shiftImage_envelope
    (C := C) (H := H) (a := a) (b := b) (s := s)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(2)**, by `FourierMukai.WeakApproximability.envelope_mono`. -/
theorem lem_closures2_enlargement (H : C) {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    envelope.{v} H a b ≤ envelope.{v} H a' b' :=
  FourierMukai.WeakApproximability.envelope_mono
    (C := C) (H := H) (a := a) (b := b) (a' := a') (b' := b') (ha := ha) (hb := hb)

end

section

open FourierMukai.WeakApproximability
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Pretriangulated _root_.CategoryTheory.Triangulated
universe v v2 u u2
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u2} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Lemma 3.1(3)**, by `FourierMukai.WeakApproximability.envelope_add_map_obj`. -/
theorem lem_closures3 [HasCoproducts.{v} C] [HasCoproducts.{v} D] (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated]
    [∀ (ι : Type v), PreservesColimitsOfShape (Discrete ι) G]
    (H : C) (H' : D) (a b c d : ℤ) (hF : envelope.{v} H' c d (G.obj H)) {X : C}
    (hX : envelope.{v} H a b X) : envelope.{v} H' (a + c) (b + d) (G.obj X) :=
  FourierMukai.WeakApproximability.envelope_add_map_obj
    (C := C) (D := D) (G := G) (H := H) (H' := H') (a := a) (b := b) (c := c) (d := d) (hF :=
    hF) (X := X) (hX := hX)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(4)**, by `FourierMukai.WeakApproximability.hom_zero_of_mem_envelope`. -/
theorem lem_closures4_first_claim {H X Y : C} {a b : ℤ}
    (h : ∀ k : ℤ, a ≤ k → k ≤ b → ∀ f : H⟦-k⟧ ⟶ Y, f = 0)
    (hX : envelope.{v} H a b X) : ∀ f : X ⟶ Y, f = 0 :=
  FourierMukai.WeakApproximability.hom_zero_of_mem_envelope
    (C := C) (H := H) (X := X) (Y := Y) (a := a) (b := b) (h := h) (hX := hX)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(4)**, by `FourierMukai.WeakApproximability.homZeroRight_closed`. -/
theorem lem_closures4_second_claim (H : C) [IsCompactAb.{v} H] :
    (∀ J : Type v, (homZeroRight H).IsClosedUnderColimitsOfShape (Discrete J)) ∧
      (homZeroRight H).IsTriangulatedClosed₂ ∧
      (homZeroRight H).IsStableUnderRetracts :=
  FourierMukai.WeakApproximability.homZeroRight_closed
    (C := C) (H := H)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe w vZ uZ vD uD
variable {C : Type uD} [Category.{vD} C]
variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(5)**, by `FourierMukai.WeakApproximability.envelope_le_coprod_shiftInterval_succ`.
-/
theorem lem_closures5 [HasCoproducts.{vD} C] (H : C) (a b : ℤ) :
    envelope.{vD} H a b ≤ Coprod.{vD} (shiftInterval H a (b + 1)) :=
  FourierMukai.WeakApproximability.envelope_le_coprod_shiftInterval_succ
    (C := C) (H := H) (a := a) (b := b)

end

section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]
variable {X Y Z C_f C_g C_gf : C}
variable (f : X ⟶ Y) (g : Y ⟶ Z)
variable (u : Y ⟶ C_f) (v : C_f ⟶ X⟦(1 : ℤ)⟧)
variable (p_g : Z ⟶ C_g) (w : C_g ⟶ Y⟦(1 : ℤ)⟧)
variable (p_gf : Z ⟶ C_gf) (x : C_gf ⟶ X⟦(1 : ℤ)⟧)
variable (hf : Triangle.mk f u v ∈ distTriang C)
variable (hg : Triangle.mk g p_g w ∈ distTriang C)
variable (hgf : Triangle.mk (f ≫ g) p_gf x ∈ distTriang C)

include hf hg hgf in
/-- **Remark 3.2(1)**, by `FourierMukai.WeakApproximability.exists_distTriang_cones_comp`. -/
theorem rmk_octahedraloc :
    ∃ (m : C_f ⟶ C_gf) (h : C_gf ⟶ C_g),
      Triangle.mk m h (w ≫ u⟦(1 : ℤ)⟧') ∈ distTriang C ∧ p_gf ≫ h = p_g :=
  FourierMukai.WeakApproximability.exists_distTriang_cones_comp (f := f) (g := g) (u := u) (v := v)
    (p_g := p_g) (w := w) (p_gf := p_gf) (x := x) hf hg hgf

end

section

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  [IsTriangulated C]
variable {X Y Z F_f F_g F_gf : C}
variable (f : X ⟶ Y) (g : Y ⟶ Z)
variable (a : F_f ⟶ X) (b : Y ⟶ F_f⟦(1 : ℤ)⟧)
variable (c : F_g ⟶ Y) (d : Z ⟶ F_g⟦(1 : ℤ)⟧)
variable (e : F_gf ⟶ X) (k : Z ⟶ F_gf⟦(1 : ℤ)⟧)
variable (hf : Triangle.mk a f b ∈ distTriang C)
variable (hg : Triangle.mk c g d ∈ distTriang C)
variable (hgf : Triangle.mk e (f ≫ g) k ∈ distTriang C)

include f g a b c d e k hf hg hgf in
/-- **Remark 3.2(2)**, by `FourierMukai.WeakApproximability.exists_distTriang_cocones_comp`. -/
theorem rmk_octahedralof :
    ∃ (p : F_f ⟶ F_gf) (q : F_gf ⟶ F_g),
      Triangle.mk p q (c ≫ b) ∈ distTriang C :=
  FourierMukai.WeakApproximability.exists_distTriang_cocones_comp
    (C := C) (X := X) (Y := Y) (Z := Z) (F_f := F_f) (F_g := F_g) (F_gf := F_gf) (f := f) (g :=
    g) (a := a) (b := b) (c := c) (d := d) (e := e) (k := k) (hf := hf) (hg := hg) (hgf := hgf)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.4**, by `FourierMukai.WeakApproximability.exists_distTriang_envelope_le_of_le_zero`.
-/
theorem lem_iterate (W : WeakApproximationData.{v} C)
    [IsTriangulated C]
    {F : C} (hF : W.t.le 0 F) {m : ℤ} (hm : 1 ≤ m) :
    ∃ (E D : C) (a : E ⟶ F) (f : F ⟶ D) (b : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk a f b ∈ distTriang C ∧
      envelope.{v} W.G (1 - m - W.A) W.A E ∧ W.t.le 0 E ∧ W.t.le (-m) D :=
  FourierMukai.WeakApproximability.exists_distTriang_envelope_le_of_le_zero
    (C := C) (W := W) (F := F) (hF := hF) (m := m) (hm := hm)

end

section

open FourierMukai.WeakApproximability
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

/-- **Lemma 4.2**, by `FourierMukai.WeakApproximability.le_eq_gluedLe`. -/
theorem lem_glued_aisles (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ) :
    tD.le n = gluedLe iStar jStar tZ tU n :=
  FourierMukai.WeakApproximability.le_eq_gluedLe
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (jStar := jStar) (tD := tD) (tZ := tZ) (tU
    := tU) (hzero := hzero) (n := n)

end

section

open FourierMukai.WeakApproximability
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

/-- **Lemma 4.2**, by `FourierMukai.WeakApproximability.le_iStar_obj_of_le`. -/
theorem lem_glued_i_upper_star (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ)
    {E : D} (hE : tD.le n E) : tZ.le n (iStar.obj E) :=
  FourierMukai.WeakApproximability.le_iStar_obj_of_le
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (jStar := jStar) (tD := tD) (tZ := tZ) (tU
    := tU) (hzero := hzero) (n := n) (E := E) (hE := hE)

end

section

open FourierMukai.WeakApproximability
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

/-- **Lemma 4.2**, by `FourierMukai.WeakApproximability.le_jStar_obj_of_le`. -/
theorem lem_glued_j_upper_star (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ)
    {E : D} (hE : tD.le n E) : tU.le n (jStar.obj E) :=
  FourierMukai.WeakApproximability.le_jStar_obj_of_le
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (jStar := jStar) (tD := tD) (tZ := tZ) (tU
    := tU) (hzero := hzero) (n := n) (E := E) (hE := hE)

end

section

open FourierMukai.WeakApproximability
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

/-- **Lemma 4.2**, by `FourierMukai.WeakApproximability.le_iLower_obj_of_le`. -/
theorem lem_glued_i_lower_star (iStar : D ⥤ DZ) (iLower : DZ ⥤ D) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0)
    (adj : iStar ⊣ iLower) [iLower.Full] [iLower.Faithful]
    (hvanish : iLower ⋙ jStar ≅ 0) (n : ℤ)
    {Y : DZ} (hY : tZ.le n Y) : tD.le n (iLower.obj Y) :=
  FourierMukai.WeakApproximability.le_iLower_obj_of_le
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (iLower := iLower) (jStar := jStar) (tD :=
    tD) (tZ := tZ) (tU := tU) (hzero := hzero) (adj := adj) (hvanish := hvanish) (n := n) (Y :=
    Y) (hY := hY)

end

section

open FourierMukai.WeakApproximability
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

/-- **Lemma 4.2**, by `FourierMukai.WeakApproximability.le_jShriek_obj_of_le`. -/
theorem lem_glued_j_lower_shriek (iStar : D ⥤ DZ) (jShriek : DU ⥤ D) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0)
    (adj : jShriek ⊣ jStar) [jShriek.Full] [jShriek.Faithful]
    (hvanish : jShriek ⋙ iStar ≅ 0) (n : ℤ)
    {Y : DU} (hY : tU.le n Y) : tD.le n (jShriek.obj Y) :=
  FourierMukai.WeakApproximability.le_jShriek_obj_of_le
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (jShriek := jShriek) (jStar := jStar) (tD :=
    tD) (tZ := tZ) (tU := tU) (hzero := hzero) (adj := adj) (hvanish := hvanish) (n := n) (Y :=
    Y) (hY := hY)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open scoped ZeroObject
universe w v u u' u''
universe uZ uD uU
variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{v} DZ] [Category.{v} D] [Category.{v} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]
variable (R : Recollement DZ D DU)

/-- **Lemma 4.3(2)**, by
`FourierMukai.WeakApproximability.isCompactAb_and_isZeroDetecting_biprod_shift_jShriek`. -/
theorem lem_normalize2 (G' : D) (GU : DU) (m : ℤ) (hG'c : IsCompactAb.{v} G')
    (hG'g : IsZeroDetecting G') (hGUc : IsCompactAb.{v} GU) :
    (IsCompactAb.{v} (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧ IsZeroDetecting (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
      (IsCompactAb.{v} (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
        IsZeroDetecting (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU))) :=
  FourierMukai.WeakApproximability.isCompactAb_and_isZeroDetecting_biprod_shift_jShriek
    (DZ := DZ) (D := D) (DU := DU) (R := R) (G' := G') (GU := GU) (m := m) (hG'c := hG'c)
    (hG'g := hG'g) (hGUc := hGUc)

/-- **Lemma 4.3(3)**, by `FourierMukai.WeakApproximability.le_zero_eq_gluedLe_of_le_zero_eq_coprod`.
-/
theorem lem_normalize3 (tD : TStructure D) (tZ : TStructure DZ)
    (tU : TStructure DU)
    (G' : D) (GU : DU) (m : ℤ)
    (hjG' : tU.le m (R.jStar.obj G'))
    (hgenD : tD.le 0 = Coprod.{v} (shiftTail (G'⟦m⟧ ⊞ R.jShriek.obj GU) 0))
    (hgenZ : tZ.le 0 = Coprod.{v}
      (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0))
    (hgenU : tU.le 0 = Coprod.{v} (shiftTail GU 0)) :
    tD.le 0 = gluedLe R.iStar R.jStar tZ tU 0 :=
  FourierMukai.WeakApproximability.le_zero_eq_gluedLe_of_le_zero_eq_coprod
    (DZ := DZ) (D := D) (DU := DU) (R := R) (tD := tD) (tZ := tZ) (tU := tU) (G' := G') (GU :=
    GU) (m := m) (hjG' := hjG') (hgenD := hgenD) (hgenZ := hgenZ) (hgenU := hgenU)

end

section

open FourierMukai.WeakApproximability
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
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

/-- **Setup 4.4**, what it asserts, by
`FourierMukai.WeakApproximability.GluingSetup.tD_le_zero_eq_coprod`, `G_mem_le_zero`,
`P_coproducts`, `P_extensions` and `jShriek_GU_mem_envelope_zero`, and
`FourierMukai.PreferredEquivalence.inPreferredClass_of_compactlyGenerated`. -/
theorem setup_standing_assertions (S : GluingSetup DZ D DU) [HasCoproducts.{v} D] :
    S.tD.le 0 = Coprod.{v} (shiftTail (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) 0) ∧
    S.tD.le 0 (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) ∧
    InPreferredClass.{v} S.tU ∧ InPreferredClass.{v} S.tZ ∧
    (∀ J : Type v,
      (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓
        S.tD.le (S.A + 1)).IsClosedUnderColimitsOfShape (Discrete J)) ∧
    (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓
      S.tD.le (S.A + 1)).IsTriangulatedClosed₂ ∧
    envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) 0 0 (S.R.jShriek.obj S.GU) :=
  ⟨S.tD_le_zero_eq_coprod, S.G_mem_le_zero,
    FourierMukai.PreferredEquivalence.inPreferredClass_of_compactlyGenerated S.tU S.GU
      S.GU_compact S.GU_isZeroDetecting S.tU_compactlyGenerated,
    FourierMukai.PreferredEquivalence.inPreferredClass_of_compactlyGenerated S.tZ
      (S.R.iStar.obj S.G) S.iStar_G_compact S.iStar_G_isZeroDetecting S.tZ_le_zero_eq_coprod,
    S.P_coproducts, S.P_extensions, S.jShriek_GU_mem_envelope_zero⟩

/-- **Proposition 4.8**, by
`FourierMukai.WeakApproximability.GluingSetup.liftableClass_closure`. -/
theorem prop_closure (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU] :
    (liftableClass S.R.iStar
      (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓
        S.tD.le (S.A + 1)) (S.tD.le (S.A + 1))).IsClosedUnderIsomorphisms ∧
    (∀ J : Type v,
      (liftableClass S.R.iStar
        (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓
          S.tD.le (S.A + 1)) (S.tD.le (S.A + 1))).IsClosedUnderColimitsOfShape
          (Discrete J)) ∧
    (liftableClass S.R.iStar
      (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓
        S.tD.le (S.A + 1)) (S.tD.le (S.A + 1))).IsTriangulatedClosed₂ ∧
    (∀ n : ℤ, -S.A - 1 ≤ n → n ≤ S.A →
      liftableClass S.R.iStar
        (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓
          S.tD.le (S.A + 1)) (S.tD.le (S.A + 1))
        ((S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU))⟦n⟧)) ∧
    envelope.{v} (S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU)) (-S.A) S.A ≤
      Coprod.{v} (shiftInterval (S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU))
          (-S.A) (S.A + 1)) ∧
    Coprod.{v} (shiftInterval (S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU)) (-S.A) (S.A + 1)) ≤
      liftableClass S.R.iStar
        (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓
          S.tD.le (S.A + 1)) (S.tD.le (S.A + 1)) :=
  S.liftableClass_closure

/-- **Remark 4.9**, by `FourierMukai.WeakApproximability.GluingSetup.nonempty_pLift_of_envelope`. -/
theorem remark_4_9 (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {E' : DZ} (hE' : envelope.{v} (S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU)) (-S.A) S.A E')
    {Y : D} (hY : S.tD.le (S.A + 1) Y) (f' : E' ⟶ S.R.iStar.obj Y) :
    Nonempty (PLift S.R.iStar
      (envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓ S.tD.le (S.A + 1))
      f') :=
  S.nonempty_pLift_of_envelope hE' hY f'

/-- **Remark 5.1**, on `D_Z`, by
`FourierMukai.WeakApproximability.GluingSetup.exists_firstApproximation`. -/
theorem remark_5_1_on_D_Z (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {F : D} (hF : S.tD.le 0 F) :
    ∃ (E N : D) (q : E ⟶ F) (r : F ⟶ N) (s : N ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk q r s ∈ distTriang D ∧
      envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E ∧
      S.tD.le (S.A + 1) E ∧ S.tZ.le (-1) (S.R.iStar.obj N) :=
  S.exists_firstApproximation hF

/-- **Remark 5.1**, on `D_U`, by
`FourierMukai.WeakApproximability.exists_distTriang_envelope_le_neg_one_of_le`. -/
theorem remark_5_1_on_D_U (W : WeakApproximationData.{v} DU) {M : DU}
    (hM : W.t.le (W.A + 1) M) :
    ∃ (V R : DU) (c : V ⟶ M) (r : M ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧),
      Triangle.mk c r d ∈ distTriang DU ∧ envelope.{v} W.G (-W.A) (2 * W.A + 1) V ∧
        W.t.le (-1) R :=
  exists_distTriang_envelope_le_neg_one_of_le W hM

/-- **Remark 5.1**, the octahedra, by
`FourierMukai.WeakApproximability.GluingSetup.exists_distTriang_of_stages`. -/
theorem remark_5_1_octahedra (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {E₁ F N : D} (q : E₁ ⟶ F) (r : F ⟶ N) (s : N ⟶ E₁⟦(1 : ℤ)⟧)
    (hT : Triangle.mk q r s ∈ distTriang D)
    (hE₁ : envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E₁)
    (hiN : S.tZ.le (-1) (S.R.iStar.obj N))
    {V R : DU} (c : V ⟶ S.R.jStar.obj N) (c' : S.R.jStar.obj N ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧)
    (hVR : Triangle.mk c c' d ∈ distTriang DU) (hV : envelope.{v} S.GU (-(3 * S.A)) (3 * S.A) V)
    (hR : S.tU.le (-1) R) :
    ∃ (D'' E : D) (ρ : N ⟶ D'') (δ : D'' ⟶ (S.R.jShriek.obj V)⟦(1 : ℤ)⟧) (f : E ⟶ F)
      (h : D'' ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((S.R.jShriekAdj.homEquiv V N).symm c) ρ δ ∈ distTriang D ∧
      Triangle.mk f (r ≫ ρ) h ∈ distTriang D ∧
      envelope.{v} (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E ∧
      S.tD.le (-1) D'' :=
  S.exists_distTriang_of_stages q r s hT hE₁ hiN c c' d hVR le_rfl le_rfl hV hR

end

end LP26
