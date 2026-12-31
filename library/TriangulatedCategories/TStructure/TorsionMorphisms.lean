/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Triangulated.Generators
public import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

/-!
# Morphisms from a finitely built object to a torsion module

Let `Q` be a full functor from the modules over a ring `R` to the heart of a t-structure, such that
short exact sequences give distinguished triangles and `Q(R)` has no morphisms to the positive
shifts of the heart, for instance the inclusion of the `R`-modules in the derived category of `R`.
Let `P` be a multiplicative subset of `R` and let `M` be finitely built from `Q(R)`.  If every
element of the module `C` is killed by an element of `P`, then so is every morphism from `M` to a
shift of `Q(C)`.  Hence a morphism `M ⟶ Q(N)` that vanishes in a localization of `N` at `P` is
killed by an element of `P`.

## Main definitions

* `CategoryTheory.Triangulated.killedBy`: the objects whose morphisms to the shifts of `Q(C)` are
  killed by elements of `P`.

## Main results

* `CategoryTheory.Triangulated.triangEnvelope_le_killedBy`: the thick envelope of `Q(R)` consists of
  such objects, if every element of `C` is killed by an element of `P`.
* `CategoryTheory.Triangulated.exists_comp_map_smul_eq_zero`: morphisms that vanish in a
  localization are killed by a denominator.
-/

@[expose] public section

universe u

namespace CategoryTheory.Triangulated

open Limits Pretriangulated ZeroObject

variable {R : Type u} [CommRing R] {T : Type*} [Category* T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (Q : ModuleCat.{u} R ⥤ T) (P : Submonoid R)

/-- The objects `M` such that every morphism from `M` to a shift of `Q(C)` is killed by an element
of the multiplicative set `P`. -/
def killedBy (C : ModuleCat.{u} R) : ObjectProperty T :=
  fun M ↦ ∀ (i : ℤ) (x : M ⟶ (Q.obj C)⟦i⟧), ∃ s ∈ P, x ≫ (Q.map (s • 𝟙 C))⟦i⟧' = 0

variable {Q P}

omit [HasZeroObject T] [Pretriangulated T] in
/-- The objects of `killedBy Q P C` are closed under shifts. -/
theorem killedBy_shift {C : ModuleCat.{u} R} {M : T} (hM : killedBy Q P C M) (a : ℤ) :
    killedBy Q P C (M⟦a⟧) := by
  intro i x
  obtain ⟨s, hs, hs0⟩ := hM (i + -a) ((shiftShiftNeg M a).inv ≫ x⟦-a⟧' ≫
    (shiftFunctorAdd T i (-a)).inv.app (Q.obj C))
  refine ⟨s, hs, (shiftFunctor T (-a)).map_injective ?_⟩
  rw [Category.assoc, Category.assoc, ← (shiftFunctorAdd T i (-a)).inv.naturality,
    ← Category.assoc, ← Category.assoc, Preadditive.IsIso.comp_right_eq_zero, Category.assoc,
    Preadditive.IsIso.comp_left_eq_zero] at hs0
  rw [Functor.map_comp, Functor.map_zero]
  exact hs0

/-- The objects of `killedBy Q P C` are closed under extensions. -/
theorem killedBy_ext₂ {C : ModuleCat.{u} R} (A : Triangle T) (hA : A ∈ distTriang T)
    (h₁ : killedBy Q P C A.obj₁) (h₃ : killedBy Q P C A.obj₃) : killedBy Q P C A.obj₂ := by
  intro i x
  obtain ⟨s, hs, hs0⟩ := h₁ i (A.mor₁ ≫ x)
  obtain ⟨y, hy⟩ := Triangle.yoneda_exact₂ A hA (x ≫ (Q.map (s • 𝟙 C))⟦i⟧')
    (by rw [← Category.assoc, hs0])
  obtain ⟨s', hs', hs0'⟩ := h₃ i y
  refine ⟨s * s', P.mul_mem hs hs', ?_⟩
  have : (s * s') • 𝟙 C = (s • 𝟙 C) ≫ (s' • 𝟙 C) := by
    rw [Linear.smul_comp, Category.id_comp, smul_smul]
  rw [this, Q.map_comp, Functor.map_comp, ← Category.assoc, hy, Category.assoc, hs0', comp_zero]

instance instIsStableUnderRetractsKilledBy {C : ModuleCat.{u} R} :
    (killedBy Q P C).IsStableUnderRetracts where
  of_retract r hY i x := by
    obtain ⟨s, hs, hs0⟩ := hY i (r.r ≫ x)
    refine ⟨s, hs, ?_⟩
    rw [← Category.id_comp x, ← r.retract, Category.assoc, Category.assoc, ← Category.assoc r.r,
      hs0, comp_zero]

instance instIsTriangulatedKilledBy {C : ModuleCat.{u} R} : (killedBy Q P C).IsTriangulated where
  exists_zero := ⟨0, isZero_zero T, fun _ x ↦ ⟨1, P.one_mem, by
    rw [(isZero_zero T).eq_of_src x 0, zero_comp]⟩⟩
  isStableUnderShiftBy a := ⟨fun _ hM ↦ killedBy_shift hM a⟩
  ext₂' A hA h₁ h₃ := ObjectProperty.le_isoClosure _ _ (killedBy_ext₂ A hA h₁ h₃)

variable (t : TStructure T) (hQle : ∀ N, t.le 0 (Q.obj N)) (hQge : ∀ N, t.ge 0 (Q.obj N))
  (hproj : ∀ (N : ModuleCat.{u} R) (i : ℤ), 0 < i →
    ∀ x : Q.obj (ModuleCat.of R R) ⟶ (Q.obj N)⟦i⟧, x = 0)

include t hQle hQge hproj in
/-- Let every element of the module `C` be killed by an element of `P`.  Then every morphism from an
object finitely built from `Q(R)` to a shift of `Q(C)` is killed by an element of `P`. -/
theorem triangEnvelope_le_killedBy [Q.Full] [Q.Additive] (C : ModuleCat.{u} R)
    (hC : ∀ c : C, ∃ s ∈ P, s • c = 0) :
    (ObjectProperty.singleton (Q.obj (ModuleCat.of R R))).triangEnvelope ≤ killedBy Q P C := by
  rw [ObjectProperty.triangEnvelope_le_iff]
  rintro _ ⟨⟩ i x
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have : t.ge (-i) ((Q.obj C)⟦i⟧) := t.ge_shift 0 i (-i) (by lia) _ (hQge C)
    exact ⟨1, P.one_mem, by
      rw [t.zero_of_isLE_of_isGE x 0 (-i) (by lia) ⟨hQle _⟩ ⟨this⟩, zero_comp]⟩
  · let e := (shiftFunctorZero T ℤ).app (Q.obj C)
    obtain ⟨f, hf⟩ := Q.map_surjective (x ≫ e.hom)
    obtain ⟨s, hs, hs0⟩ := hC (f.hom 1)
    refine ⟨s, hs, ?_⟩
    have h₁ : f ≫ (s • 𝟙 C) = 0 := by
      ext
      simpa using hs0
    rw [← cancel_mono e.hom, Category.assoc, zero_comp]
    have h₂ : (Q.map (s • 𝟙 C))⟦(0 : ℤ)⟧' ≫ e.hom = e.hom ≫ Q.map (s • 𝟙 C) :=
      (shiftFunctorZero T ℤ).hom.naturality _
    rw [h₂, ← Category.assoc, ← hf, ← Q.map_comp, h₁, Q.map_zero]
  · exact ⟨1, P.one_mem, by rw [hproj C i hi x, zero_comp]⟩

omit [Preadditive T] [HasZeroObject T] [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive]
  [Pretriangulated T] in
variable (Q) in
private theorem map_comp_map_smul (s : R) {N N' : ModuleCat.{u} R} (g : N ⟶ N') :
    Q.map g ≫ Q.map (s • 𝟙 N') = Q.map (s • 𝟙 N) ≫ Q.map g := by
  rw [← Q.map_comp, ← Q.map_comp, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
    Category.id_comp]

include t hQle hQge in
/-- For a distinguished triangle `Q(X₁) ⟶ Q(X₂) ⟶ Q(X₃) ⟶ Q(X₁)[1]`, the morphism
`Q(X₃)[-1] ⟶ Q(X₁)` commutes with the multiplication by an element of `R`. -/
private theorem invRotate_mor₁_comp_map_smul (E : ShortComplex (ModuleCat.{u} R))
    {δ : Q.obj E.X₃ ⟶ (Q.obj E.X₁)⟦(1 : ℤ)⟧}
    (hδ : Triangle.mk (Q.map E.f) (Q.map E.g) δ ∈ distTriang T) (s : R) :
    (Triangle.mk (Q.map E.f) (Q.map E.g) δ).invRotate.mor₁ ≫ Q.map (s • 𝟙 E.X₁) =
      (Q.map (s • 𝟙 E.X₃))⟦(-1 : ℤ)⟧' ≫
        (Triangle.mk (Q.map E.f) (Q.map E.g) δ).invRotate.mor₁ := by
  obtain ⟨c, hc₁, hc₂⟩ := complete_distinguished_triangle_morphism _ _ hδ hδ (Q.map (s • 𝟙 E.X₁))
    (Q.map (s • 𝟙 E.X₂)) (map_comp_map_smul Q s E.f)
  have hc : (show Q.obj E.X₃ ⟶ Q.obj E.X₃ from c) = Q.map (s • 𝟙 E.X₃) := by
    rw [← sub_eq_zero]
    obtain ⟨k, hk⟩ := Triangle.yoneda_exact₃ _ hδ
      ((show Q.obj E.X₃ ⟶ Q.obj E.X₃ from c) - Q.map (s • 𝟙 E.X₃)) (by
        rw [Preadditive.comp_sub, sub_eq_zero]
        exact hc₁.trans (map_comp_map_smul Q s E.g).symm)
    have : t.le (-1) ((Q.obj E.X₁)⟦(1 : ℤ)⟧) := t.le_shift 0 1 (-1) (by lia) _ (hQle _)
    have hk0 : k = 0 := t.zero_of_isLE_of_isGE k (-1) 0 (by lia) ⟨this⟩ ⟨hQge _⟩
    rw [hk, hk0, comp_zero]
  let φ : Triangle.mk (Q.map E.f) (Q.map E.g) δ ⟶ Triangle.mk (Q.map E.f) (Q.map E.g) δ :=
    { hom₁ := Q.map (s • 𝟙 E.X₁)
      hom₂ := Q.map (s • 𝟙 E.X₂)
      hom₃ := c
      comm₁ := map_comp_map_smul Q s E.f
      comm₂ := hc₁
      comm₃ := hc₂ }
  rw [← hc]
  exact ((invRotate T).map φ).comm₁

include t hQle hQge hproj in
/-- **Morphisms that vanish in a localization are killed by a denominator**: let
`0 → N → N' → C → 0` be an exact sequence of modules such that every element of `C` is killed by an
element of the multiplicative set `P`, for instance the inclusion of `R ⧸ p` in its field of
fractions, and let `M` be finitely built from `Q(R)`.  If a morphism `M ⟶ Q(N)` vanishes in `Q(N')`,
then it is killed by an element of `P`. -/
theorem exists_comp_map_smul_eq_zero [Q.Full] [Q.Additive]
    (E : ShortComplex (ModuleCat.{u} R))
    (hE : ∃ δ, Triangle.mk (Q.map E.f) (Q.map E.g) δ ∈ distTriang T)
    (hC : ∀ c : E.X₃, ∃ s ∈ P, s • c = 0) {M : T}
    (hM : (ObjectProperty.singleton (Q.obj (ModuleCat.of R R))).triangEnvelope M)
    (x : M ⟶ Q.obj E.X₁) (hx : x ≫ Q.map E.f = 0) :
    ∃ s ∈ P, x ≫ Q.map (s • 𝟙 E.X₁) = 0 := by
  obtain ⟨δ, hδ⟩ := hE
  have hinv := inv_rot_of_distTriang _ hδ
  obtain ⟨y, hy⟩ := Triangle.coyoneda_exact₂ _ hinv x hx
  obtain ⟨s, hs, hs0⟩ := triangEnvelope_le_killedBy t hQle hQge hproj E.X₃ hC M hM (-1) y
  have h₁ := invRotate_mor₁_comp_map_smul t hQle hQge E hδ s
  have h₂ : (y ≫ (Triangle.mk (Q.map E.f) (Q.map E.g) δ).invRotate.mor₁) ≫
      (show (Triangle.mk (Q.map E.f) (Q.map E.g) δ).invRotate.obj₂ ⟶ Q.obj E.X₁ from
        Q.map (s • 𝟙 E.X₁)) = 0 :=
    (Category.assoc _ _ _).trans ((congrArg (y ≫ ·) h₁).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hs0).trans zero_comp)))
  exact ⟨s, hs, by rw [hy]; exact h₂⟩

end CategoryTheory.Triangulated
