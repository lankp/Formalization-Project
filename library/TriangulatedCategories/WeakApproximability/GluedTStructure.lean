/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.WeakApproximability.Characterizations
public import TriangulatedCategories.WeakApproximability.GluedTExact
public import TriangulatedCategories.WeakApproximability.Recollement

/-!
# The glued `t`-structure

For a recollement `D_Z → D → D_U` and `t`-structures on `D_Z` and `D_U`, the subcategories
`D^{≤n} = {E : i^*E ∈ D_Z^{≤n}, j^*E ∈ D_U^{≤n}}` and
`D^{≥n} = {E : i^!E ∈ D_Z^{≥n}, j^*E ∈ D_U^{≥n}}` form a `t`-structure on `D`, the glued one
[Beilinson/Bernstein/Deligne/Gabber:2018, Théorème 1.4.10], [LP26, §2.1.4].

## Main definitions

* `DCAG.WeakApproximability.Recollement.gluedTStructure`: the glued `t`-structure.

## Main results

* `DCAG.WeakApproximability.Recollement.gluedTStructure_le`: its aisles are `gluedLe`.

## References

* [Beilinson/Bernstein/Deligne/Gabber:2018] A. Beilinson, J. Bernstein, P. Deligne, O. Gabber,
  *Faisceaux pervers*, Théorème 1.4.10.
* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

@[expose] public section

namespace DCAG.WeakApproximability.Recollement

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe vZ uZ vD uD vU uU

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

variable (R : Recollement DZ D DU) (tZ : TStructure DZ) (tU : TStructure DU)

/-- Morphisms from the glued aisle in degree `0` to an object `Y` with `i^!Y ∈ D_Z^{≥1}` and
`j^*Y ∈ D_U^{≥1}` vanish. -/
lemma eq_zero_of_gluedLe {X Y : D} (f : X ⟶ Y) (hX : gluedLe R.iStar R.jStar tZ tU 0 X)
    (hZ : tZ.ge 1 (R.iShriek.obj Y)) (hU : tU.ge 1 (R.jStar.obj Y)) : f = 0 := by
  rw [gluedLe_iff] at hX
  have h₁ : R.jShriekAdj.counit.app X ≫ f = 0 := by
    apply (R.jShriekAdj.homEquiv _ _).injective
    rw [tU.zero' (R.jShriekAdj.homEquiv _ _ (R.jShriekAdj.counit.app X ≫ f)) hX.2 hU,
      tU.zero' (R.jShriekAdj.homEquiv _ _ 0) hX.2 hU]
  obtain ⟨g, hg⟩ := Triangle.yoneda_exact₂ _ (R.first_distinguished X) f h₁
  have h₂ : g = 0 := by
    apply (R.iLowerAdj.homEquiv _ _).injective
    rw [tZ.zero' (R.iLowerAdj.homEquiv _ _ g) hX.1 hZ,
      tZ.zero' (R.iLowerAdj.homEquiv _ _ 0) hX.1 hZ]
  rw [hg, h₂, comp_zero]

/-- For `F ⊣ G` with `F` triangulated and `G` fully faithful, let `P → F A → Q → P[1]` be a
distinguished triangle and `B → A → G Q → B[1]` the one on the adjunct of `F A → Q`.  Then
`F B ≅ P`. -/
lemma nonempty_obj_iso_of_adjunct {C E : Type*} [Category* C] [Category* E] [Preadditive C]
    [Preadditive E] [HasZeroObject C] [HasZeroObject E] [HasShift C ℤ] [HasShift E ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor E n).Additive]
    [Pretriangulated C] [Pretriangulated E] {F : C ⥤ E} {G : E ⥤ C} (adj : F ⊣ G)
    [F.CommShift ℤ] [F.IsTriangulated] [G.Full] [G.Faithful] {A B : C} {P Q : E}
    {p : P ⟶ F.obj A} {q : F.obj A ⟶ Q} {r : Q ⟶ P⟦(1 : ℤ)⟧} (hT : Triangle.mk p q r ∈ distTriang E)
    {b : B ⟶ A} {c : G.obj Q ⟶ B⟦(1 : ℤ)⟧}
    (hT' : Triangle.mk b (adj.homEquiv _ _ q) c ∈ distTriang C) : Nonempty (F.obj B ≅ P) := by
  have h := F.map_distinguished _ hT'
  have comm : F.map (adj.homEquiv _ _ q) ≫ adj.counit.app Q = q := by
    simp [Adjunction.homEquiv_unit]
  obtain ⟨a, ha₁, ha₂⟩ := complete_distinguished_triangle_morphism₁ _ _ h hT (𝟙 _)
    (adj.counit.app Q) (by simpa using comm)
  let φ : F.mapTriangle.obj (Triangle.mk b (adj.homEquiv _ _ q) c) ⟶ Triangle.mk p q r :=
    { hom₁ := a
      hom₂ := 𝟙 _
      hom₃ := adj.counit.app Q
      comm₁ := ha₁
      comm₂ := by simpa using comm
      comm₃ := ha₂ }
  have : IsIso φ.hom₁ := isIso₁_of_isIso₂₃ φ h hT inferInstance inferInstance
  exact ⟨asIso φ.hom₁⟩

/-- The truncation triangle of the glued `t`-structure: `A` is truncated first along `j_*`, then
along `i_*`. -/
lemma exists_glued_triangle (A : D) :
    ∃ (X Y : D) (_ : gluedLe R.iStar R.jStar tZ tU 0 X)
      (_ : tZ.ge 1 (R.iShriek.obj Y) ∧ tU.ge 1 (R.jStar.obj Y))
      (f : X ⟶ A) (g : A ⟶ Y) (h : Y ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang D := by
  -- `Y → A → j_* τ^{≥1} j^*A`
  obtain ⟨U₀, U₁, hU₀, hU₁, _, q, _, hTU⟩ := tU.exists_triangle_zero_one (R.jStar.obj A)
  obtain ⟨Y, y, _, hY⟩ := distinguished_cocone_triangle₁ (R.jStarAdj.homEquiv _ _ q)
  obtain ⟨eY⟩ := nonempty_obj_iso_of_adjunct R.jStarAdj hTU hY
  -- `X → Y → i_* τ^{≥1} i^*Y`
  obtain ⟨Z₀, Z₁, hZ₀, hZ₁, _, q', _, hTZ⟩ := tZ.exists_triangle_zero_one (R.iStar.obj Y)
  obtain ⟨X, x, _, hX⟩ := distinguished_cocone_triangle₁ (R.iStarAdj.homEquiv _ _ q')
  obtain ⟨eX⟩ := nonempty_obj_iso_of_adjunct R.iStarAdj hTZ hX
  have hjX : IsIso (R.jStar.map x) :=
    (Triangle.isZero₃_iff_isIso₁ _ (R.jStar.map_distinguished _ hX)).1 (R.jStar_iLower_isZero Z₁)
  -- `X → A → B`, and the octahedron `i_* τ^{≥1} i^*Y → B → j_* τ^{≥1} j^*A`
  obtain ⟨B, _, _, hB⟩ := distinguished_cocone_triangle (x ≫ y)
  let O := someOctahedron rfl hX hY hB
  have hjB : IsIso (R.jStar.map O.m₃) :=
    (Triangle.isZero₁_iff_isIso₂ _ (R.jStar.map_distinguished _ O.mem)).1 (R.jStar_iLower_isZero Z₁)
  have hiB : IsIso (R.iShriek.map O.m₁) :=
    (Triangle.isZero₃_iff_isIso₁ _ (R.iShriek.map_distinguished _ O.mem)).1
      (R.iShriek_jUpper_isZero U₁)
  exact ⟨X, B, gluedLe_iff.mpr ⟨(tZ.le 0).prop_of_iso eX.symm hZ₀,
      (tU.le 0).prop_of_iso (eY.symm ≪≫ (asIso (R.jStar.map x)).symm) hU₀⟩,
    ⟨(tZ.ge 1).prop_of_iso (asIso (R.iLowerAdj.unit.app Z₁) ≪≫ asIso (R.iShriek.map O.m₁)) hZ₁,
      (tU.ge 1).prop_of_iso
        (asIso (R.jStar.map O.m₃) ≪≫ asIso (R.jStarAdj.counit.app U₁)).symm hU₁⟩,
    _, _, _, hB⟩

/-- **The glued `t`-structure** [Beilinson/Bernstein/Deligne/Gabber:2018, Théorème 1.4.10]: for a
recollement `D_Z → D → D_U` and `t`-structures on `D_Z` and `D_U`, the `t`-structure on `D` with
`D^{≤n} = {E : i^*E ∈ D_Z^{≤n}, j^*E ∈ D_U^{≤n}}` and
`D^{≥n} = {E : i^!E ∈ D_Z^{≥n}, j^*E ∈ D_U^{≥n}}`. -/
def gluedTStructure : TStructure D where
  le n := gluedLe R.iStar R.jStar tZ tU n
  ge n := fun E ↦ tZ.ge n (R.iShriek.obj E) ∧ tU.ge n (R.jStar.obj E)
  le_isClosedUnderIsomorphisms n :=
    ⟨fun e h ↦ gluedLe_iff.mpr ⟨(tZ.le n).prop_of_iso (R.iStar.mapIso e) (gluedLe_iff.mp h).1,
      (tU.le n).prop_of_iso (R.jStar.mapIso e) (gluedLe_iff.mp h).2⟩⟩
  ge_isClosedUnderIsomorphisms n :=
    ⟨fun e h ↦ ⟨(tZ.ge n).prop_of_iso (R.iShriek.mapIso e) h.1,
      (tU.ge n).prop_of_iso (R.jStar.mapIso e) h.2⟩⟩
  le_shift n a n' h X hX := gluedLe_iff.mpr
    ⟨(tZ.le n').prop_of_iso ((R.iStar.commShiftIso a).app X).symm
        (tZ.le_shift n a n' h _ (gluedLe_iff.mp hX).1),
      (tU.le n').prop_of_iso ((R.jStar.commShiftIso a).app X).symm
        (tU.le_shift n a n' h _ (gluedLe_iff.mp hX).2)⟩
  ge_shift n a n' h X hX :=
    ⟨(tZ.ge n').prop_of_iso ((R.iShriek.commShiftIso a).app X).symm (tZ.ge_shift n a n' h _ hX.1),
      (tU.ge n').prop_of_iso ((R.jStar.commShiftIso a).app X).symm (tU.ge_shift n a n' h _ hX.2)⟩
  zero' _ _ f hX hY := R.eq_zero_of_gluedLe tZ tU f hX hY.1 hY.2
  le_zero_le _ h := gluedLe_iff.mpr
    ⟨tZ.le_zero_le _ (gluedLe_iff.mp h).1, tU.le_zero_le _ (gluedLe_iff.mp h).2⟩
  ge_one_le _ h := ⟨tZ.ge_one_le _ h.1, tU.ge_one_le _ h.2⟩
  exists_triangle_zero_one := R.exists_glued_triangle tZ tU

/-- The aisles of the glued `t`-structure. -/
lemma gluedTStructure_le (n : ℤ) :
    (R.gluedTStructure tZ tU).le n = gluedLe R.iStar R.jStar tZ tU n := rfl

/-- The coaisles of the glued `t`-structure. -/
lemma gluedTStructure_ge_iff (n : ℤ) (E : D) :
    (R.gluedTStructure tZ tU).ge n E ↔ tZ.ge n (R.iShriek.obj E) ∧ tU.ge n (R.jStar.obj E) :=
  Iff.rfl

end DCAG.WeakApproximability.Recollement
