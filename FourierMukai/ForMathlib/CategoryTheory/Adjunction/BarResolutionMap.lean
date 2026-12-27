/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.CategoryTheory.Adjunction.BarResolution

/-!
# Functoriality of the bar resolution of an adjunction

Let `F ⊣ U` and `F' ⊣ U'` be adjunctions, between `𝔄`, `𝔅` and between `𝔄'`, `𝔅'`, and let
`H : 𝔅' ⥤ 𝔅` be a functor with a natural transformation `τ : F U H ⟶ H F' U'` compatible with
the counits.  A morphism `φ : X ⟶ H X'` then induces a morphism from the bar resolution of `X`
to the image under `H` of the bar resolution of `X'`.

## Main definitions

* `CategoryTheory.Adjunction.barObjMap`: the morphisms `(F U)^n X ⟶ H ((F' U')^n X')`.
* `CategoryTheory.Adjunction.barComplexMap`: the morphism of bar resolutions.

## Tags

bar resolution, comonad
-/

@[expose] public section

open CategoryTheory Category Limits

noncomputable section

namespace CategoryTheory.Adjunction

variable {𝔄 𝔅 𝔄' 𝔅' : Type*} [Category 𝔄] [Category 𝔅] [Category 𝔄'] [Category 𝔅']
  {F : 𝔄 ⥤ 𝔅} {U : 𝔅 ⥤ 𝔄} {F' : 𝔄' ⥤ 𝔅'} {U' : 𝔅' ⥤ 𝔄'} {H : 𝔅' ⥤ 𝔅}
  (τ : H ⋙ U ⋙ F ⟶ (U' ⋙ F') ⋙ H) {X : 𝔅} {X' : 𝔅'} (φ : X ⟶ H.obj X')

/-- The morphisms `(F U)^n X ⟶ H ((F' U')^n X')` induced by `φ : X ⟶ H X'` and a natural
transformation `τ : F U H ⟶ H F' U'`. -/
def barObjMap : ∀ n : ℕ, barObj F U X n ⟶ H.obj (barObj F' U' X' n)
  | 0 => φ
  | n + 1 => F.map (U.map (barObjMap n)) ≫ τ.app (barObj F' U' X' n)

/-- The morphism induced by `φ : X ⟶ H X'` on the objects of index `0` of the augmented bar
resolutions is `φ`. -/
@[simp]
lemma barObjMap_zero : barObjMap τ φ 0 = φ :=
  rfl

/-- The recursion for the morphisms `φₙ : Bₙ ⟶ H B'ₙ` induced by `φ : X ⟶ H X'` on the objects of
the augmented bar resolutions: `φₙ₊₁` is `F (U φₙ)` followed by the component of
`τ : F U H ⟶ H F' U'` at `B'ₙ`. -/
lemma barObjMap_succ (n : ℕ) :
    barObjMap τ φ (n + 1) = F.map (U.map (barObjMap τ φ n)) ≫ τ.app (barObj F' U' X' n) :=
  rfl

variable (adj : F ⊣ U) (adj' : F' ⊣ U')

/-- The morphisms `(F U)^n X ⟶ H ((F' U')^n X')` commute with the counits, when `τ` does. -/
lemma barObjMap_comp_map_barCounit
    (hτ : ∀ Y : 𝔅', τ.app Y ≫ H.map (adj'.counit.app Y) = adj.counit.app (H.obj Y)) (n : ℕ) :
    barObjMap τ φ (n + 1) ≫ H.map (adj'.barCounit X' n) =
      adj.barCounit X n ≫ barObjMap τ φ n :=
  (assoc _ _ _).trans ((congrArg (F.map (U.map (barObjMap τ φ n)) ≫ ·) (hτ _)).trans
    (adj.counit.naturality _))

/-- The morphism `(F U)^{n+1} X ⟶ H ((F' U')^{n+1} X')` commutes with the image under `F U`,
`F' U'` of morphisms that commute with those of the lower degrees. -/
lemma barObjMap_comp_map_barMap {m n : ℕ} (f : barObj F U X m ⟶ barObj F U X n)
    (f' : barObj F' U' X' m ⟶ barObj F' U' X' n)
    (h : barObjMap τ φ m ≫ H.map f' = f ≫ barObjMap τ φ n) :
    barObjMap τ φ (m + 1) ≫ H.map (barMap f') = barMap f ≫ barObjMap τ φ (n + 1) := by
  have key : F.map (U.map (barObjMap τ φ m)) ≫ F.map (U.map (H.map f')) =
      F.map (U.map f) ≫ F.map (U.map (barObjMap τ φ n)) := by
    rw [← F.map_comp, ← U.map_comp, h, U.map_comp, F.map_comp]
  exact (assoc _ _ _).trans ((congrArg (F.map (U.map (barObjMap τ φ m)) ≫ ·)
    (τ.naturality f').symm).trans
      ((assoc (F.map (U.map (barObjMap τ φ m))) (F.map (U.map (H.map f')))
        (τ.app (barObj F' U' X' n))).symm.trans
          ((congrArg (· ≫ τ.app (barObj F' U' X' n)) key).trans (assoc _ _ _))))

variable [Preadditive 𝔅] [Preadditive 𝔅'] [H.Additive]

/-- The morphisms `(F U)^n X ⟶ H ((F' U')^n X')` commute with the differentials of the bar
resolutions, when `τ` is compatible with the counits. -/
lemma barObjMap_comp_map_barD
    (hτ : ∀ Y : 𝔅', τ.app Y ≫ H.map (adj'.counit.app Y) = adj.counit.app (H.obj Y)) (n : ℕ) :
    barObjMap τ φ (n + 1) ≫ H.map (adj'.barD X' n) = adj.barD X n ≫ barObjMap τ φ n := by
  induction n with
  | zero => exact barObjMap_comp_map_barCounit τ φ adj adj' hτ 0
  | succ n ih =>
    rw [barD_succ, barD_succ, H.map_sub, Preadditive.comp_sub, Preadditive.sub_comp,
      barObjMap_comp_map_barCounit τ φ adj adj' hτ (n + 1),
      barObjMap_comp_map_barMap τ φ _ _ ih]

variable [(U ⋙ F).PreservesZeroMorphisms] [(U' ⋙ F').PreservesZeroMorphisms]

/-- The morphism from the bar resolution of `X` to the image under `H` of the bar resolution of
`X'` induced by `φ : X ⟶ H X'` and a natural transformation `τ : F U H ⟶ H F' U'` compatible
with the counits. -/
def barComplexMap
    (hτ : ∀ Y : 𝔅', τ.app Y ≫ H.map (adj'.counit.app Y) = adj.counit.app (H.obj Y)) :
    adj.barComplex X ⟶ (H.mapHomologicalComplex _).obj (adj'.barComplex X') where
  f n := barObjMap τ φ (n + 1)
  comm' i j hij := by
    obtain rfl : j + 1 = i := hij
    rw [Functor.mapHomologicalComplex_obj_d, barComplex_d, barComplex_d]
    exact barObjMap_comp_map_barD τ φ adj adj' hτ (j + 1)

/-- The morphism from the bar resolution of `X` to the image under `H` of that of `X'`, induced by
`φ : X ⟶ H X'` and by `τ` compatible with the counits, is in degree `n` the morphism
`Bₙ₊₁ ⟶ H B'ₙ₊₁` between the objects of the augmented bar resolutions. -/
@[simp]
lemma barComplexMap_f
    (hτ : ∀ Y : 𝔅', τ.app Y ≫ H.map (adj'.counit.app Y) = adj.counit.app (H.obj Y)) (n : ℕ) :
    (barComplexMap τ φ adj adj' hτ).f n = barObjMap τ φ (n + 1) :=
  rfl

end CategoryTheory.Adjunction
