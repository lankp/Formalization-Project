/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.WeakApproximability.Defs

/-!
# Characterizing lemmas for weak approximability

Lemmas on the definitions of `library/TriangulatedCategories/WeakApproximability/Defs.lean`: the
conditions that
define `H[n₀, ∞)`, zero detecting objects, equivalent t-structures, the preferred equivalence class,
`𝒯^-_c`, `𝒯^b_c` and weak approximability, and the value of `envelope`.
-/

@[expose] public section

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

section

universe w v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects of `envelope H a b` are the retracts of those of `Coprod (H[a,b])`. -/
theorem envelope_eq_retractClosure (H : C) (a b : ℤ) :
    envelope.{w} H a b = ObjectProperty.retractClosure (Coprod.{w} (shiftInterval H a b)) :=
  rfl

/-- An object is in `envelope H a b` if and only if it is a retract of an object of
`Coprod (H[a,b])`. -/
theorem envelope_iff {H : C} {a b : ℤ} {X : C} :
    envelope.{w} H a b X ↔ ∃ Y : C, Coprod.{w} (shiftInterval H a b) Y ∧ Nonempty (Retract X Y) :=
  ⟨fun ⟨Y, hY, r⟩ ↦ ⟨Y, hY, r⟩, fun ⟨Y, hY, r⟩ ↦ ⟨Y, hY, r⟩⟩

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- An object is in `H[a,b]` if and only if it is isomorphic to `H⟦-k⟧` for some `k` with
`a ≤ k ≤ b`. -/
theorem shiftInterval_iff {H : C} {a b : ℤ} {X : C} :
    shiftInterval H a b X ↔ ∃ k : ℤ, a ≤ k ∧ k ≤ b ∧ Nonempty (X ≅ H⟦-k⟧) :=
  .rfl

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- An object is in `P⟦s⟧` if and only if it is isomorphic to `Y⟦s⟧` for some `Y` in `P`. -/
theorem shiftImage_iff {P : ObjectProperty C} {s : ℤ} {X : C} :
    shiftImage P s X ↔ ∃ Y : C, P Y ∧ Nonempty (X ≅ Y⟦s⟧) :=
  .rfl

omit [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- `Y` is in `homZeroRight H` if and only if every morphism `H ⟶ Y` is zero. -/
theorem homZeroRight_iff {H Y : C} : homZeroRight H Y ↔ ∀ f : H ⟶ Y, f = 0 :=
  .rfl

omit [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- An object is in `H[n₀, ∞)` if and only if it is isomorphic to `H⟦n⟧` for some `n ≥ n₀`. -/
theorem shiftTail_iff {H : C} {n₀ : ℤ} {X : C} :
    shiftTail H n₀ X ↔ ∃ n : ℤ, n₀ ≤ n ∧ Nonempty (X ≅ H⟦n⟧) :=
  .rfl

omit [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] in
/-- `G` detects the zero objects if and only if every object that receives only zero maps from the
shifts of `G` is zero. -/
theorem isZeroDetecting_iff {G : C} :
    IsZeroDetecting G ↔ ∀ {E : C}, (∀ n : ℤ, ∀ f : G⟦n⟧ ⟶ E, f = 0) → IsZero E :=
  .rfl

end

section

variable {DZ D DU : Type*} [Category* DZ] [Category* D] [Category* DU]

/-- `E'` is in the liftable class if and only if every morphism from `E'` to `i^*` of an object of
`K` has a `P`-lift. -/
theorem liftableClass_iff {iStar : D ⥤ DZ} {P K : ObjectProperty D} {E' : DZ} :
    liftableClass iStar P K E' ↔
      ∀ {Y : D}, K Y → ∀ f' : E' ⟶ iStar.obj Y, Nonempty (PLift iStar P f') :=
  .rfl

end

end DCAG.WeakApproximability

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

section

universe w v u u'

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- A triangulated category is weakly approximable if and only if it has weak approximation
data. -/
theorem isWeaklyApproximable_iff (C : Type u) [Category.{v} C] [Preadditive C]
    [HasZeroObject C] [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive]
    [Pretriangulated C] :
    IsWeaklyApproximable.{w} C ↔ Nonempty (WeakApproximationData.{w} C) :=
  .rfl

end

end DCAG.WeakApproximability

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  [HasShift C ℤ] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]

omit [Preadditive C] [HasZeroObject C] [HasShift C ℤ] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] in
/-- An object lies in the glued aisle of degree `n` if and only if its images under `i^*` and `j^*`
lie in the aisles of degree `n`. -/
theorem gluedLe_iff {DZ DU : Type*} [Category* DZ] [Category* DU] [Preadditive DZ]
    [Preadditive DU] [HasZeroObject DZ] [HasZeroObject DU] [HasShift DZ ℤ] [HasShift DU ℤ]
    [∀ n : ℤ, (shiftFunctor DZ n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
    [Pretriangulated DZ] [Pretriangulated DU] {iStar : C ⥤ DZ} {jStar : C ⥤ DU}
    {tZ : TStructure DZ} {tU : TStructure DU} {n : ℤ} {E : C} :
    gluedLe iStar jStar tZ tU n E ↔ tZ.le n (iStar.obj E) ∧ tU.le n (jStar.obj E) :=
  .rfl

/-- Two t-structures are equivalent if and only if each aisle lies between two shifts of the
other. -/
theorem tStructureEquivalent_iff {t₁ t₂ : TStructure C} :
    TStructureEquivalent t₁ t₂ ↔ ∃ n : ℤ, 0 < n ∧ t₁.le (-n) ≤ t₂.le 0 ∧ t₂.le 0 ≤ t₁.le n :=
  .rfl

/-- A t-structure is in the preferred equivalence class if and only if it is equivalent to the one
generated by a compact generator. -/
theorem inPreferredClass_iff {t : TStructure C} :
    InPreferredClass.{w} t ↔ ∃ (G : C) (tG : TStructure C), IsCompactAb.{w} G ∧ IsZeroDetecting G ∧
      tG.le 0 = Coprod.{w} (shiftTail G 0) ∧ TStructureEquivalent t tG :=
  .rfl

end DCAG.WeakApproximability

namespace DCAG.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- `E ∈ 𝒯^-_c` if and only if for every `n > 0` there is a distinguished triangle
`D ⟶ E ⟶ F ⟶ D⟦1⟧` with `D` in `P` and `F ∈ 𝒯^{≤ -n}`. -/
theorem minusC_iff {t : TStructure C} {P : ObjectProperty C} {E : C} :
    minusC t P E ↔ ∀ n : ℤ, 0 < n → ∃ (D F : C) (f : D ⟶ E) (g : E ⟶ F) (h : F ⟶ D⟦(1 : ℤ)⟧),
      Triangle.mk f g h ∈ distTriang C ∧ P D ∧ t.le (-n) F :=
  .rfl

/-- `E ∈ 𝒯^b_c` if and only if `E` is bounded and in `𝒯^-_c`. -/
theorem boundedC_iff {t : TStructure C} {P : ObjectProperty C} {E : C} :
    boundedC t P E ↔ t.bounded E ∧ minusC t P E :=
  .rfl

end DCAG.WeakApproximability
