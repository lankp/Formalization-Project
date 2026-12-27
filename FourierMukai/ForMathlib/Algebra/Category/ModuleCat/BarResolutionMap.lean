/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.BarResolution
public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ExtendScalarsMap
public import FourierMukai.ForMathlib.CategoryTheory.Adjunction.BarResolutionMap

/-!
# Functoriality of the bar resolution of a module in the ring

For a commutative square of commutative rings

```
S₀ --f--> S
|         |
h₀        h
v         v
S₀' -f'-> S'
```

an `S`-module `M`, an `S'`-module `M'` and an `S`-linear map `φ : M ⟶ M'`, this file constructs
the morphism from the bar resolution of `M` relative to `f` to the bar resolution of `M'`
relative to `f'`, restricted to `S`: on pure tensors it is
`s₀ ⊗ ⋯ ⊗ sₙ ⊗ m ↦ h s₀ ⊗ ⋯ ⊗ h sₙ ⊗ φ m`.

## Main definitions

* `ModuleCat.extendRestrictScalarsMap`: the natural transformation
  `S ⊗[S₀] Y ⟶ S' ⊗[S₀'] Y`, `s ⊗ y ↦ h s ⊗ y`, for `S'`-modules `Y`.
* `ModuleCat.barResolutionObjMap`, `ModuleCat.barResolutionMap`: the morphism of bar
  resolutions.

## Tags

bar resolution, change of rings
-/

@[expose] public section

open CategoryTheory

open scoped ChangeOfRings

universe u

noncomputable section

namespace ModuleCat

variable {S₀ S S₀' S' : Type u} [CommRing S₀] [CommRing S] [CommRing S₀'] [CommRing S']
  (f : S₀ →+* S) (f' : S₀' →+* S') (h₀ : S₀ →+* S₀') (h : S →+* S')
  (hsq : h.comp f = f'.comp h₀)

/-- The identity of an `S'`-module `Y`, between its two restrictions to `S₀` along a commutative
square of rings. -/
def restrictScalarsSquareHom (Y : ModuleCat.{u} S') :
    (restrictScalars.{u, u, u} f).obj ((restrictScalars.{u, u, u} h).obj Y) ⟶
      (restrictScalars.{u, u, u} h₀).obj ((restrictScalars.{u, u, u} f').obj Y) :=
  (restrictScalarsComp' f h _ rfl).inv.app Y ≫ (restrictScalarsComp' h₀ f' _ hsq).hom.app Y

/-- The morphisms `S ⊗[S₀] Y ⟶ S' ⊗[S₀'] Y`, `s ⊗ y ↦ h s ⊗ y`, natural in the `S'`-module
`Y`: the maps `extendScalarsSquareMap` of the identity of `Y`. -/
def extendRestrictScalarsMap :
    restrictScalars.{u, u, u} h ⋙ restrictScalars.{u, u, u} f ⋙ extendScalars.{u, u, u} f ⟶
      (restrictScalars.{u, u, u} f' ⋙ extendScalars.{u, u, u} f') ⋙
        restrictScalars.{u, u, u} h where
  app Y := extendScalarsSquareMap h₀ f f' h hsq (restrictScalarsSquareHom f f' h₀ h hsq Y)
  naturality _ _ g := (extendScalarsSquareMap_naturality h₀ f f' h hsq _ _
    ((restrictScalars.{u, u, u} f).map ((restrictScalars.{u, u, u} h).map g))
    ((restrictScalars.{u, u, u} f').map g) rfl).symm

/-- For a commutative square of rings and an `S'`-module `Y`, the map
$S\otimes_{S_0}Y\to S'\otimes_{S_0'}Y$ sends $s\otimes y$ to $h(s)\otimes y$. -/
lemma extendRestrictScalarsMap_app_mk (Y : ModuleCat.{u} S') (s : S)
    (y : (restrictScalars.{u, u, u} f).obj ((restrictScalars.{u, u, u} h).obj Y)) :
    (extendRestrictScalarsMap f f' h₀ h hsq).app Y (ExtendScalars.mk f s y) =
      ExtendScalars.mk f' (h s) (show (restrictScalars.{u, u, u} f').obj Y from y) :=
  extendScalarsSquareMap_mk h₀ f f' h hsq (restrictScalarsSquareHom f f' h₀ h hsq Y) s y

/-- The morphisms `s ⊗ y ↦ h s ⊗ y` are compatible with the counits `s ⊗ y ↦ s • y`. -/
lemma extendRestrictScalarsMap_app_comp_counit (Y : ModuleCat.{u} S') :
    (extendRestrictScalarsMap f f' h₀ h hsq).app Y ≫ (restrictScalars.{u, u, u} h).map
        ((extendRestrictScalarsAdj.{u, u, u} f').counit.app Y) =
      (extendRestrictScalarsAdj.{u, u, u} f).counit.app ((restrictScalars.{u, u, u} h).obj Y) := by
  ext z
  induction z using ExtendScalars.induction_on with
  | mk s y =>
    exact (congrArg ((extendRestrictScalarsAdj.{u, u, u} f').counit.app Y).hom
      (extendRestrictScalarsMap_app_mk f f' h₀ h hsq Y s y)).trans
        ((ExtendScalars.counit_app_mk f' Y (h s) _).trans
          (ExtendScalars.counit_app_mk f ((restrictScalars.{u, u, u} h).obj Y) s y).symm)
  | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {M : ModuleCat.{u} S} {M' : ModuleCat.{u} S'}
  (φ : M ⟶ (restrictScalars.{u, u, u} h).obj M')

/-- The `S`-linear maps `Bₙ(M) ⟶ Bₙ(M')` between the terms of the augmented bar resolutions
induced by an `S`-linear map `φ : M ⟶ M'`, for a commutative square of rings. -/
def barResolutionObjMap (n : ℕ) :
    barResolutionObj f M n ⟶ (restrictScalars.{u, u, u} h).obj (barResolutionObj f' M' n) :=
  Adjunction.barObjMap (extendRestrictScalarsMap f f' h₀ h hsq) φ n

/-- On the term $B_0(M)=M$ of the augmented bar resolution, the map induced by
$\varphi\colon M\to M'$ is $\varphi$ itself. -/
@[simp]
lemma barResolutionObjMap_zero : barResolutionObjMap f f' h₀ h hsq φ 0 = φ :=
  rfl

/-- The map between the terms of the bar resolutions is `s ⊗ x ↦ h s ⊗ φₙ x`. -/
lemma barResolutionObjMap_succ_mk (n : ℕ) (s : S)
    (x : (restrictScalars.{u, u, u} f).obj (barResolutionObj f M n)) :
    barResolutionObjMap f f' h₀ h hsq φ (n + 1) (ExtendScalars.mk f s x) =
      ExtendScalars.mk f' (h s)
        (show (restrictScalars.{u, u, u} f').obj (barResolutionObj f' M' n) from
          barResolutionObjMap f f' h₀ h hsq φ n x) := by
  rw [barResolutionObjMap, Adjunction.barObjMap_succ]
  exact (congrArg ((extendRestrictScalarsMap f f' h₀ h hsq).app (barResolutionObj f' M' n)).hom
    (ExtendScalars.map_mk f ((restrictScalars.{u, u, u} f).map
      (barResolutionObjMap f f' h₀ h hsq φ n)) s x)).trans
        (extendRestrictScalarsMap_app_mk f f' h₀ h hsq _ s _)

/-- The maps between the terms of the bar resolutions commute with the differentials. -/
@[reassoc]
lemma barResolutionObjMap_comp_map_barD (n : ℕ) :
    barResolutionObjMap f f' h₀ h hsq φ (n + 1) ≫ (restrictScalars.{u, u, u} h).map
        ((extendRestrictScalarsAdj.{u, u, u} f').barD M' n) =
      (extendRestrictScalarsAdj.{u, u, u} f).barD M n ≫ barResolutionObjMap f f' h₀ h hsq φ n :=
  Adjunction.barObjMap_comp_map_barD (extendRestrictScalarsMap f f' h₀ h hsq) φ
    (extendRestrictScalarsAdj.{u, u, u} f) (extendRestrictScalarsAdj.{u, u, u} f')
    (extendRestrictScalarsMap_app_comp_counit f f' h₀ h hsq) n

/-- The morphism from the bar resolution of `M` relative to `f` to the bar resolution of `M'`
relative to `f'`, restricted to `S`, induced by an `S`-linear map `φ : M ⟶ M'` for a
commutative square of rings. -/
def barResolutionMap :
    barResolution f M ⟶
      ((restrictScalars.{u, u, u} h).mapHomologicalComplex _).obj (barResolution f' M') :=
  Adjunction.barComplexMap (extendRestrictScalarsMap f f' h₀ h hsq) φ
    (extendRestrictScalarsAdj.{u, u, u} f) (extendRestrictScalarsAdj.{u, u, u} f')
    (extendRestrictScalarsMap_app_comp_counit f f' h₀ h hsq)

/-- In degree `n` the morphism of bar resolutions induced by $\varphi\colon M\to M'$ is the induced
map $B_{n+1}(M)\to B_{n+1}(M')$ of the terms of the augmented bar resolutions. -/
@[simp]
lemma barResolutionMap_f (n : ℕ) :
    (barResolutionMap f f' h₀ h hsq φ).f n = barResolutionObjMap f f' h₀ h hsq φ (n + 1) :=
  rfl

end ModuleCat
