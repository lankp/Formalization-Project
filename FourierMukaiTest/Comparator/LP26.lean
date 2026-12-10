/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Aisle
import FourierMukai.WeakApproximability.AisleLift
import FourierMukai.WeakApproximability.AisleVanishing
import FourierMukai.WeakApproximability.Closure
import FourierMukai.WeakApproximability.Functoriality
import FourierMukai.WeakApproximability.GluedAisle
import FourierMukai.WeakApproximability.GluedTExact
import FourierMukai.WeakApproximability.GluingConverse
import FourierMukai.WeakApproximability.GluingZeroDetecting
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

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe w v u
variable {T : Type u} [Category.{v} T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T]

/-- **Lemma 3.3**, by `RelativeWeakApprox.mem_le_zero_of_distinguished_triangle`. -/
theorem lem_aisle
    (t : TStructure T) {E F D : T} (f : E ⟶ F) (g : F ⟶ D) (h : D ⟶ E⟦(1 : ℤ)⟧)
    (hT : Triangle.mk f g h ∈ distTriang T) {m : ℤ} (hm : 1 ≤ m)
    (hF : t.le 0 F) (hD : t.le (-m) D) : t.le 0 E :=
  RelativeWeakApprox.mem_le_zero_of_distinguished_triangle
    (T := T) (t := t) (E := E) (F := F) (D := D) (f := f) (g := g) (h := h) (hT := hT) (m := m)
    (hm := hm) (hF := hF) (hD := hD)

end

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
open RelativeWeakApprox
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

/-- **Lemma 4.6**, by `RelativeWeakApprox.PaperM2.nonempty_pLift_shift_iStar_obj`. -/
theorem lem_onecell [HasCoproducts.{v} DU] [HasCoproducts.{v} D]
    (R : Recollement DZ D DU) (WU : PaperWeakApproximationData DU)
    (tD : TStructure D) (tZ : TStructure DZ)
    (hglue : tD.le 0 = gluedLe R.iStar R.jStar tZ WU.t 0)
    (G : D) (hG_le : tD.le 0 G)
    (hGU : envelope G 0 0 (R.jShriek.obj WU.G))
    (hvan : ∀ {Z : D}, tD.le (-WU.A) Z → ∀ f : G ⟶ Z, f = 0)
    {Y : D} (hY : tD.le (WU.A + 1) Y) {n : ℤ}
    (hn₁ : -WU.A - 1 ≤ n) (hn₂ : n ≤ WU.A)
    (f' : (R.iStar.obj G)⟦n⟧ ⟶ R.iStar.obj Y) :
    Nonempty (PLift R.iStar (envelopeAndLe G tD WU.A) f') :=
  RelativeWeakApprox.PaperM2.nonempty_pLift_shift_iStar_obj
    (DZ := DZ) (D := D) (DU := DU) (R := R) (WU := WU) (tD := tD) (tZ := tZ) (hglue := hglue) (G
    := G) (hG_le := hG_le) (hGU := hGU) (hvan := hvan) (Y := Y) (hY := hY) (n := n) (hn₁ := hn₁)
    (hn₂ := hn₂) (f' := f')

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.5**, by `RelativeWeakApprox.eq_zero_of_le_neg_of_le_zero_eq_coprod`. -/
theorem lem_hom_vanishing (t : TStructure C) (H : C) [IsCompactAb H] (n₀ : ℤ)
    (hgen : t.le 0 = Coprod (shiftTail H 0))
    (h : ∀ n : ℤ, n₀ ≤ n → ∀ f : H ⟶ H⟦n⟧, f = 0)
    {Y : C} (hY : t.le (-n₀) Y) : ∀ f : H ⟶ Y, f = 0 :=
  RelativeWeakApprox.eq_zero_of_le_neg_of_le_zero_eq_coprod
    (C := C) (t := t) (H := H) (n₀ := n₀) (hgen := hgen) (h := h) (Y := Y) (hY := hY)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `RelativeWeakApprox.envelope_isClosedUnderColimitsOfShape_discrete`. -/
theorem lem_closures1_coproducts [HasCoproducts.{v} C] (J : Type v) :
    (envelope H a b).IsClosedUnderColimitsOfShape (Discrete J) :=
  RelativeWeakApprox.envelope_isClosedUnderColimitsOfShape_discrete
    (C := C) (H := H) (a := a) (b := b) (J := J)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `RelativeWeakApprox.envelope_isTriangulatedClosed₂`. -/
theorem lem_closures1_extensions : (envelope H a b).IsTriangulatedClosed₂ :=
  RelativeWeakApprox.envelope_isTriangulatedClosed₂
    (C := C) (H := H) (a := a) (b := b)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `RelativeWeakApprox.envelope_isStableUnderRetracts`. -/
theorem lem_closures1_direct_summands : (envelope H a b).IsStableUnderRetracts :=
  RelativeWeakApprox.envelope_isStableUnderRetracts
    (C := C) (H := H) (a := a) (b := b)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `RelativeWeakApprox.envelope_isClosedUnderIsomorphisms`. -/
theorem lem_closures1_strictly_full : (envelope H a b).IsClosedUnderIsomorphisms :=
  RelativeWeakApprox.envelope_isClosedUnderIsomorphisms
    (C := C) (H := H) (a := a) (b := b)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `RelativeWeakApprox.shiftInterval_le_envelope`. -/
theorem lem_closures1_contains_shiftInterval : shiftInterval H a b ≤ envelope H a b :=
  RelativeWeakApprox.shiftInterval_le_envelope
    (C := C) (H := H) (a := a) (b := b)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
universe w v u
variable {C : Type u} [Category.{v} C]
variable [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable (H : C) (a b : ℤ)

/-- **Lemma 3.1(1)**, by `RelativeWeakApprox.envelope_le_of_shiftInterval_le`. -/
theorem lem_closures1_smallest {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [∀ (J : Type v), Q.IsClosedUnderColimitsOfShape (Discrete J)]
    [Q.IsTriangulatedClosed₂] [Q.IsStableUnderRetracts]
    (hQ : shiftInterval H a b ≤ Q) : envelope H a b ≤ Q :=
  RelativeWeakApprox.envelope_le_of_shiftInterval_le
    (C := C) (H := H) (a := a) (b := b) (Q := Q) (hQ := hQ)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(2)**, by `RelativeWeakApprox.shiftImage_envelope`. -/
theorem lem_closures2_shift (H : C) (a b s : ℤ) :
    shiftImage (envelope H a b) s = envelope H (a - s) (b - s) :=
  RelativeWeakApprox.shiftImage_envelope
    (C := C) (H := H) (a := a) (b := b) (s := s)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(2)**, by `RelativeWeakApprox.envelope_mono`. -/
theorem lem_closures2_enlargement (H : C) {a b a' b' : ℤ} (ha : a' ≤ a) (hb : b ≤ b') :
    envelope H a b ≤ envelope H a' b' :=
  RelativeWeakApprox.envelope_mono
    (C := C) (H := H) (a := a) (b := b) (a' := a') (b' := b') (ha := ha) (hb := hb)

end

section

open RelativeWeakApprox
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open _root_.CategoryTheory.Pretriangulated _root_.CategoryTheory.Triangulated
universe v v2 u u2
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
variable {D : Type u2} [Category.{v} D] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]

/-- **Lemma 3.1(3)**, by `RelativeWeakApprox.envelope_add_map_obj`. -/
theorem lem_closures3 [HasCoproducts.{v} C] [HasCoproducts.{v} D] (G : C ⥤ D) [G.CommShift ℤ]
    [G.IsTriangulated]
    [∀ (ι : Type v), PreservesColimitsOfShape (Discrete ι) G]
    (H : C) (H' : D) (a b c d : ℤ) (hF : envelope H' c d (G.obj H)) {X : C}
    (hX : envelope H a b X) : envelope H' (a + c) (b + d) (G.obj X) :=
  RelativeWeakApprox.envelope_add_map_obj
    (C := C) (D := D) (G := G) (H := H) (H' := H') (a := a) (b := b) (c := c) (d := d) (hF :=
    hF) (X := X) (hX := hX)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(4)**, by `RelativeWeakApprox.hom_zero_of_mem_envelope`. -/
theorem lem_closures4_first_claim {H X Y : C} {a b : ℤ}
    (h : ∀ k : ℤ, a ≤ k → k ≤ b → ∀ f : H⟦-k⟧ ⟶ Y, f = 0)
    (hX : envelope H a b X) : ∀ f : X ⟶ Y, f = 0 :=
  RelativeWeakApprox.hom_zero_of_mem_envelope
    (C := C) (H := H) (X := X) (Y := Y) (a := a) (b := b) (h := h) (hX := hX)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(4)**, by `RelativeWeakApprox.homZeroRight_closed`. -/
theorem lem_closures4_second_claim (H : C) [IsCompactAb H] :
    (∀ J : Type v, (homZeroRight H).IsClosedUnderColimitsOfShape (Discrete J)) ∧
      (homZeroRight H).IsTriangulatedClosed₂ ∧
      (homZeroRight H).IsStableUnderRetracts :=
  RelativeWeakApprox.homZeroRight_closed
    (C := C) (H := H)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe w vZ uZ vD uD
variable {C : Type uD} [Category.{vD} C]
variable [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.1(5)**, by `RelativeWeakApprox.envelope_le_coprod_shiftInterval_succ`. -/
theorem lem_closures5 [HasCoproducts.{vD} C] (H : C) (a b : ℤ) :
    envelope H a b ≤ Coprod (shiftInterval H a (b + 1)) :=
  RelativeWeakApprox.envelope_le_coprod_shiftInterval_succ
    (C := C) (H := H) (a := a) (b := b)

end

section

open RelativeWeakApprox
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
/-- **Remark 3.2(1)**, by `RelativeWeakApprox.exists_distTriang_cones_comp`. -/
theorem rmk_octahedraloc :
    ∃ (m : C_f ⟶ C_gf) (h : C_gf ⟶ C_g),
      Triangle.mk m h (w ≫ u⟦(1 : ℤ)⟧') ∈ distTriang C ∧ p_gf ≫ h = p_g :=
  RelativeWeakApprox.exists_distTriang_cones_comp (f := f) (g := g) (u := u) (v := v)
    (p_g := p_g) (w := w) (p_gf := p_gf) (x := x) hf hg hgf

end

section

open RelativeWeakApprox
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
/-- **Remark 3.2(2)**, by `RelativeWeakApprox.exists_distTriang_cocones_comp`. -/
theorem rmk_octahedralof :
    ∃ (p : F_f ⟶ F_gf) (q : F_gf ⟶ F_g),
      Triangle.mk p q (c ≫ b) ∈ distTriang C :=
  RelativeWeakApprox.exists_distTriang_cocones_comp
    (C := C) (X := X) (Y := Y) (Z := Z) (F_f := F_f) (F_g := F_g) (F_gf := F_gf) (f := f) (g :=
    g) (a := a) (b := b) (c := c) (d := d) (e := e) (k := k) (hf := hf) (hg := hg) (hgf := hgf)

end

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe v u
variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- **Lemma 3.4**, by `RelativeWeakApprox.PaperM2.exists_distTriang_envelope_le_of_le_zero`. -/
theorem lem_iterate (W : PaperWeakApproximationData C)
    [IsTriangulated C]
    {F : C} (hF : W.t.le 0 F) {m : ℤ} (hm : 1 ≤ m) :
    ∃ (E D : C) (a : E ⟶ F) (f : F ⟶ D) (b : D ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk a f b ∈ distTriang C ∧
      envelope W.G (1 - m - W.A) W.A E ∧ W.t.le 0 E ∧ W.t.le (-m) D :=
  RelativeWeakApprox.PaperM2.exists_distTriang_envelope_le_of_le_zero
    (C := C) (W := W) (F := F) (hF := hF) (m := m) (hm := hm)

end

section

open RelativeWeakApprox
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

/-- **Lemma 4.2**, by `RelativeWeakApprox.le_eq_gluedLe`. -/
theorem lem_glued_aisles (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ) :
    tD.le n = gluedLe iStar jStar tZ tU n :=
  RelativeWeakApprox.le_eq_gluedLe
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (jStar := jStar) (tD := tD) (tZ := tZ) (tU
    := tU) (hzero := hzero) (n := n)

end

section

open RelativeWeakApprox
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

/-- **Lemma 4.2**, by `RelativeWeakApprox.le_iStar_obj_of_le`. -/
theorem lem_glued_i_upper_star (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ)
    {E : D} (hE : tD.le n E) : tZ.le n (iStar.obj E) :=
  RelativeWeakApprox.le_iStar_obj_of_le
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (jStar := jStar) (tD := tD) (tZ := tZ) (tU
    := tU) (hzero := hzero) (n := n) (E := E) (hE := hE)

end

section

open RelativeWeakApprox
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

/-- **Lemma 4.2**, by `RelativeWeakApprox.le_jStar_obj_of_le`. -/
theorem lem_glued_j_upper_star (iStar : D ⥤ DZ) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0) (n : ℤ)
    {E : D} (hE : tD.le n E) : tU.le n (jStar.obj E) :=
  RelativeWeakApprox.le_jStar_obj_of_le
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (jStar := jStar) (tD := tD) (tZ := tZ) (tU
    := tU) (hzero := hzero) (n := n) (E := E) (hE := hE)

end

section

open RelativeWeakApprox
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

/-- **Lemma 4.2**, by `RelativeWeakApprox.le_iLower_obj_of_le`. -/
theorem lem_glued_i_lower_star (iStar : D ⥤ DZ) (iLower : DZ ⥤ D) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0)
    (adj : iStar ⊣ iLower) [iLower.Full] [iLower.Faithful]
    (hvanish : iLower ⋙ jStar ≅ 0) (n : ℤ)
    {Y : DZ} (hY : tZ.le n Y) : tD.le n (iLower.obj Y) :=
  RelativeWeakApprox.le_iLower_obj_of_le
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (iLower := iLower) (jStar := jStar) (tD :=
    tD) (tZ := tZ) (tU := tU) (hzero := hzero) (adj := adj) (hvanish := hvanish) (n := n) (Y :=
    Y) (hY := hY)

end

section

open RelativeWeakApprox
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

/-- **Lemma 4.2**, by `RelativeWeakApprox.le_jShriek_obj_of_le`. -/
theorem lem_glued_j_lower_shriek (iStar : D ⥤ DZ) (jShriek : DU ⥤ D) (jStar : D ⥤ DU)
    [iStar.CommShift ℤ] [jStar.CommShift ℤ]
    (tD : TStructure D) (tZ : TStructure DZ) (tU : TStructure DU)
    (hzero : tD.le 0 = gluedLe iStar jStar tZ tU 0)
    (adj : jShriek ⊣ jStar) [jShriek.Full] [jShriek.Faithful]
    (hvanish : jShriek ⋙ iStar ≅ 0) (n : ℤ)
    {Y : DU} (hY : tU.le n Y) : tD.le n (jShriek.obj Y) :=
  RelativeWeakApprox.le_jShriek_obj_of_le
    (D := D) (DZ := DZ) (DU := DU) (iStar := iStar) (jShriek := jShriek) (jStar := jStar) (tD :=
    tD) (tZ := tZ) (tU := tU) (hzero := hzero) (adj := adj) (hvanish := hvanish) (n := n) (Y :=
    Y) (hY := hY)

end

section

open RelativeWeakApprox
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
`RelativeWeakApprox.PaperM2.isCompactAb_and_isPaperGenerator_biprod_shift_jShriek`. -/
theorem lem_normalize2 (G' : D) (GU : DU) (m : ℤ) (hG'c : IsCompactAb G')
    (hG'g : IsPaperGenerator G') (hGUc : IsCompactAb GU) :
    (IsCompactAb (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧ IsPaperGenerator (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
      (IsCompactAb (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) ∧
        IsPaperGenerator (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU))) :=
  RelativeWeakApprox.PaperM2.isCompactAb_and_isPaperGenerator_biprod_shift_jShriek
    (DZ := DZ) (D := D) (DU := DU) (R := R) (G' := G') (GU := GU) (m := m) (hG'c := hG'c)
    (hG'g := hG'g) (hGUc := hGUc)

/-- **Lemma 4.3(3)**, by `RelativeWeakApprox.le_zero_eq_gluedLe_of_le_zero_eq_coprod`. -/
theorem lem_normalize3 (tD : TStructure D) (tZ : TStructure DZ)
    (tU : TStructure DU)
    (G' : D) (GU : DU) (m : ℤ)
    (hjG' : tU.le m (R.jStar.obj G'))
    (hgenD : tD.le 0 = Coprod (shiftTail (G'⟦m⟧ ⊞ R.jShriek.obj GU) 0))
    (hgenZ : tZ.le 0 = Coprod
      (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0))
    (hgenU : tU.le 0 = Coprod (shiftTail GU 0)) :
    tD.le 0 = gluedLe R.iStar R.jStar tZ tU 0 :=
  RelativeWeakApprox.le_zero_eq_gluedLe_of_le_zero_eq_coprod
    (DZ := DZ) (D := D) (DU := DU) (R := R) (tD := tD) (tZ := tZ) (tU := tU) (G' := G') (GU :=
    GU) (m := m) (hjG' := hjG') (hgenD := hgenD) (hgenZ := hgenZ) (hgenU := hgenU)

end

section

open RelativeWeakApprox
open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
universe w vZ uZ vD uD
variable {DZ : Type uZ} {D : Type uD} [Category.{vZ} DZ] [Category.{vD} D]
  [HasZeroObject DZ] [HasZeroObject D] [HasShift DZ ℤ] [HasShift D ℤ]
  [Preadditive DZ] [Preadditive D]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive] [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [IsTriangulated DZ] [IsTriangulated D]
  (iStar : D ⥤ DZ) [iStar.CommShift ℤ] [iStar.IsTriangulated]
  (P K : ObjectProperty D) [P.IsClosedUnderIsomorphisms]
  [K.IsClosedUnderIsomorphisms] [P.IsTriangulatedClosed₂]
  [K.IsTriangulatedClosed₂]
  [HasCoproducts.{vZ} DZ] [HasCoproducts.{vZ} D]
  [∀ (J : Type vZ), PreservesColimitsOfShape (Discrete J) iStar]
  [∀ (J : Type vZ), P.IsClosedUnderColimitsOfShape (Discrete J)]

/-- **Proposition 4.8**, by `RelativeWeakApprox.liftableClass_closure`. -/
theorem prop_closure (G : D) (A : ℤ)
    (hPK : P ≤ K) (hKshift : ∀ {X : D}, K X → K (X⟦(1 : ℤ)⟧))
    (hlemma46 : ∀ n : ℤ, -A - 1 ≤ n → n ≤ A →
      liftableClass iStar P K ((iStar.obj G)⟦n⟧)) :
    (liftableClass iStar P K).IsClosedUnderIsomorphisms ∧
    (∀ J : Type vZ, (liftableClass iStar P K).IsClosedUnderColimitsOfShape (Discrete J)) ∧
    (liftableClass iStar P K).IsTriangulatedClosed₂ ∧
    (∀ n : ℤ, -A - 1 ≤ n → n ≤ A → liftableClass iStar P K ((iStar.obj G)⟦n⟧)) ∧
    envelope (iStar.obj G) (-A) A ≤ Coprod (shiftInterval (iStar.obj G) (-A) (A + 1)) ∧
    Coprod (shiftInterval (iStar.obj G) (-A) (A + 1)) ≤ liftableClass iStar P K :=
  RelativeWeakApprox.liftableClass_closure
    (DZ := DZ) (D := D) (iStar := iStar) (P := P) (K := K) (G := G) (A := A) (hPK := hPK)
    (hKshift := hKshift) (hlemma46 := hlemma46)

end

section

open RelativeWeakApprox RelativeWeakApprox.PaperM2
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

/-- **Remark 4.9**, by `RelativeWeakApprox.PaperM2.GluingSetup.nonempty_pLift_of_envelope`. -/
theorem remark_4_9 (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {E' : DZ} (hE' : envelope (S.R.iStar.obj (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU)) (-S.A) S.A E')
    {Y : D} (hY : S.tD.le (S.A + 1) Y) (f' : E' ⟶ S.R.iStar.obj Y) :
    Nonempty (PLift S.R.iStar
      (envelope (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) ⊓ S.tD.le (S.A + 1))
      f') :=
  S.nonempty_pLift_of_envelope hE' hY f'

/-- **Remark 5.1**, on `D_Z`, by
`RelativeWeakApprox.PaperM2.GluingSetup.exists_firstApproximation`. -/
theorem remark_5_1_on_D_Z (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} DZ] [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {F : D} (hF : S.tD.le 0 F) :
    ∃ (E N : D) (q : E ⟶ F) (r : F ⟶ N) (s : N ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk q r s ∈ distTriang D ∧
      envelope (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E ∧
      S.tD.le (S.A + 1) E ∧ S.tZ.le (-1) (S.R.iStar.obj N) :=
  S.exists_firstApproximation hF

/-- **Remark 5.1**, on `D_U`, by
`RelativeWeakApprox.PaperM2.exists_distTriang_envelope_le_neg_one_of_le`. -/
theorem remark_5_1_on_D_U (W : PaperWeakApproximationData DU) {M : DU}
    (hM : W.t.le (W.A + 1) M) :
    ∃ (V R : DU) (c : V ⟶ M) (r : M ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧),
      Triangle.mk c r d ∈ distTriang DU ∧ envelope W.G (-W.A) (2 * W.A + 1) V ∧
        W.t.le (-1) R :=
  exists_distTriang_envelope_le_neg_one_of_le W hM

/-- **Remark 5.1**, the octahedra, by
`RelativeWeakApprox.PaperM2.GluingSetup.exists_distTriang_of_stages`. -/
theorem remark_5_1_octahedra (S : GluingSetup DZ D DU)
    [HasCoproducts.{v} D] [HasCoproducts.{v} DU]
    {E₁ F N : D} (q : E₁ ⟶ F) (r : F ⟶ N) (s : N ⟶ E₁⟦(1 : ℤ)⟧)
    (hT : Triangle.mk q r s ∈ distTriang D)
    (hE₁ : envelope (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E₁)
    (hiN : S.tZ.le (-1) (S.R.iStar.obj N))
    {V R : DU} (c : V ⟶ S.R.jStar.obj N) (c' : S.R.jStar.obj N ⟶ R) (d : R ⟶ V⟦(1 : ℤ)⟧)
    (hVR : Triangle.mk c c' d ∈ distTriang DU) (hV : envelope S.GU (-(3 * S.A)) (3 * S.A) V)
    (hR : S.tU.le (-1) R) :
    ∃ (D'' E : D) (ρ : N ⟶ D'') (δ : D'' ⟶ (S.R.jShriek.obj V)⟦(1 : ℤ)⟧) (f : E ⟶ F)
      (h : D'' ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((S.R.jShriekAdj.homEquiv V N).symm c) ρ δ ∈ distTriang D ∧
      Triangle.mk f (r ≫ ρ) h ∈ distTriang D ∧
      envelope (S.G'⟦S.m⟧ ⊞ S.R.jShriek.obj S.GU) (-(3 * S.A)) (3 * S.A) E ∧
      S.tD.le (-1) D'' :=
  S.exists_distTriang_of_stages q r s hT hE₁ hiN c c' d hVR hV hR

end

end LP26
