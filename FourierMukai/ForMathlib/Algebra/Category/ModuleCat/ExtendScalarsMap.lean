/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.Additive

/-!
# Maps between extensions of scalars along a factorization

Let `e : S →+* T` factor as `e' ∘ h` with `h : S →+* S'` and `e' : S' →+* T`.  An `S`-linear map
`ψ : X ⟶ X'` from an `S`-module to an `S'`-module induces the `T`-linear map
`T ⊗[S] X ⟶ T ⊗[S'] X'`, `t ⊗ x ↦ t ⊗ ψ x`.  The construction is compatible with composition,
so it extends to complexes.

## Main definitions

* `ModuleCat.extendScalarsCompMap`: the map `T ⊗[S] X ⟶ T ⊗[S'] X'`.
* `ModuleCat.extendScalarsCompMapComplex`: the induced morphism of complexes.
* `ModuleCat.extendScalarsSquareMap`, `ModuleCat.extendScalarsSquareMapComplex`: the maps
  `T ⊗[S] X ⟶ T' ⊗[S'] X'` over a commutative square of rings.
-/

@[expose] public section

open CategoryTheory

open scoped ChangeOfRings

universe u

noncomputable section

namespace ModuleCat

/-! ### Maps over a commutative square of rings -/

section Square

variable {S S' T T' : Type u} [CommRing S] [CommRing S'] [CommRing T] [CommRing T']
  (h : S →+* S') (d : S →+* T) (d' : S' →+* T') (w : T →+* T')
  (hw : w.comp d = d'.comp h)

section Modules

variable {X : ModuleCat.{u} S} {X' : ModuleCat.{u} S'}
  (ψ : X ⟶ (restrictScalars.{u, u, u} h).obj X')

/-- The `S`-linear map `x ↦ 1 ⊗ ψ x` from `X` to `T' ⊗[S'] X'`, for an `S`-linear map
`ψ : X ⟶ X'` and a commutative square of rings `S ⟶ T ⟶ T'`, `S ⟶ S' ⟶ T'`. -/
def toExtendScalarsSquareMap :
    X ⟶ (restrictScalars.{u, u, u} d).obj ((restrictScalars.{u, u, u} w).obj
      ((extendScalars.{u, u, u} d').obj X')) :=
  ofHom (X := X) (Y := (restrictScalars.{u, u, u} d).obj ((restrictScalars.{u, u, u} w).obj
      ((extendScalars.{u, u, u} d').obj X')))
    { toFun := fun x ↦ ExtendScalars.mk d' 1 (show X' from ψ x)
      map_add' := fun x y ↦
        (congrArg (ExtendScalars.mk d' 1) (map_add ψ.hom x y)).trans (map_add _ _ _)
      map_smul' := fun r x ↦
        (congrArg (ExtendScalars.mk d' 1) (map_smul ψ.hom r x)).trans
          ((ExtendScalars.mk_mul_map d' 1 (h r) (show X' from ψ x)).symm.trans
            ((congrArg (fun t : T' ↦ ExtendScalars.mk d' t (show X' from ψ x))
              ((one_mul _).trans ((RingHom.congr_fun hw r).symm.trans (mul_one _).symm))).trans
              (ExtendScalars.smul_mk d' (w (d r)) 1 (show X' from ψ x)).symm)) }

/-- The `T`-linear map `T ⊗[S] X ⟶ T' ⊗[S'] X'`, `t ⊗ x ↦ w t ⊗ ψ x`, induced by an `S`-linear
map `ψ : X ⟶ X'` to an `S'`-module, for a commutative square of rings `S ⟶ T ⟶ T'`,
`S ⟶ S' ⟶ T'`. -/
def extendScalarsSquareMap :
    (extendScalars.{u, u, u} d).obj X ⟶
      (restrictScalars.{u, u, u} w).obj ((extendScalars.{u, u, u} d').obj X') :=
  ((extendRestrictScalarsAdj.{u, u, u} d).homEquiv _ _).symm
    (toExtendScalarsSquareMap h d d' w hw ψ)

/-- For a commutative square of rings `S ⟶ T ⟶ T'`, `S ⟶ S' ⟶ T'` and an `S`-linear map `ψ : X ⟶ X'`
to an `S'`-module, the induced map `T ⊗[S] X ⟶ T' ⊗[S'] X'` sends `t ⊗ x` to `w t ⊗ ψ x`, where `w`
is the homomorphism `T ⟶ T'`. -/
@[simp]
lemma extendScalarsSquareMap_mk (t : T) (x : X) :
    extendScalarsSquareMap h d d' w hw ψ (ExtendScalars.mk d t x) =
      ExtendScalars.mk d' (w t) (show X' from ψ x) := by
  rw [extendScalarsSquareMap, ExtendScalars.homEquiv_symm_mk]
  exact (ExtendScalars.smul_mk d' (w t) 1 (show X' from ψ x)).trans (by rw [mul_one])

/-- The maps `t ⊗ x ↦ w t ⊗ ψ x` commute with the maps induced by a commutative square. -/
@[reassoc]
lemma extendScalarsSquareMap_naturality {Y : ModuleCat.{u} S} {Y' : ModuleCat.{u} S'}
    (χ : Y ⟶ (restrictScalars.{u, u, u} h).obj Y') (b : X ⟶ Y) (b' : X' ⟶ Y')
    (hb : ψ ≫ (restrictScalars.{u, u, u} h).map b' = b ≫ χ) :
    extendScalarsSquareMap h d d' w hw ψ ≫
        (restrictScalars.{u, u, u} w).map ((extendScalars.{u, u, u} d').map b') =
      (extendScalars.{u, u, u} d).map b ≫ extendScalarsSquareMap h d d' w hw χ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun z ↦ ?_)
  induction z using ExtendScalars.induction_on with
  | mk t x =>
    exact (congrArg ((extendScalars.{u, u, u} d').map b').hom
      (extendScalarsSquareMap_mk h d d' w hw ψ t x)).trans
        ((ExtendScalars.map_mk d' b' (w t) _).trans
          ((congrArg (ExtendScalars.mk d' (w t)) (congrArg (fun g ↦ g.hom x) hb)).trans
            ((congrArg (extendScalarsSquareMap h d d' w hw χ).hom
              (ExtendScalars.map_mk d b t x)).trans
                (extendScalarsSquareMap_mk h d d' w hw χ t (b x))).symm))
  | add x y hx hy => rw [map_add, map_add, hx, hy]

end Modules

/-- The morphism of complexes `T ⊗[S] K ⟶ T' ⊗[S'] K'` induced by a morphism `κ : K ⟶ K'` of
complexes of `S`-modules to a complex of `S'`-modules, for a commutative square of rings
`S ⟶ T ⟶ T'`, `S ⟶ S' ⟶ T'`. -/
def extendScalarsSquareMapComplex {ι : Type*} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} S) c} {K' : HomologicalComplex (ModuleCat.{u} S') c}
    (κ : K ⟶ ((restrictScalars.{u, u, u} h).mapHomologicalComplex c).obj K') :
    ((extendScalars.{u, u, u} d).mapHomologicalComplex c).obj K ⟶
      ((restrictScalars.{u, u, u} w).mapHomologicalComplex c).obj
        (((extendScalars.{u, u, u} d').mapHomologicalComplex c).obj K') where
  f n := extendScalarsSquareMap h d d' w hw (κ.f n)
  comm' i j _ := extendScalarsSquareMap_naturality h d d' w hw (κ.f i) (κ.f j) (K.d i j)
    (K'.d i j) (κ.comm i j)

/-- The morphism of complexes `T ⊗[S] K ⟶ T' ⊗[S'] K'` induced by a morphism `κ : K ⟶ K'` over a
commutative square of rings is in degree `n` the map `T ⊗[S] K_n ⟶ T' ⊗[S'] K'_n` induced by the
component of `κ`. -/
@[simp]
lemma extendScalarsSquareMapComplex_f {ι : Type*} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} S) c} {K' : HomologicalComplex (ModuleCat.{u} S') c}
    (κ : K ⟶ ((restrictScalars.{u, u, u} h).mapHomologicalComplex c).obj K') (n : ι) :
    (extendScalarsSquareMapComplex h d d' w hw κ).f n =
      extendScalarsSquareMap h d d' w hw (κ.f n) :=
  rfl

end Square

/-! ### Maps over a factorization -/

section Comp

variable {S S' T : Type u} [CommRing S] [CommRing S'] [CommRing T]
  (e : S →+* T) (e' : S' →+* T) (h : S →+* S') (he : e'.comp h = e)

section Modules

variable {X : ModuleCat.{u} S} {X' : ModuleCat.{u} S'}
  (ψ : X ⟶ (restrictScalars.{u, u, u} h).obj X')

/-- The `T`-linear map `T ⊗[S] X ⟶ T ⊗[S'] X'`, `t ⊗ x ↦ t ⊗ ψ x`, induced by an `S`-linear map
`ψ : X ⟶ X'` to an `S'`-module, for a factorization `e = e' ∘ h` of `e : S →+* T`: the case of
`extendScalarsSquareMap` where `T ⟶ T'` is the identity. -/
def extendScalarsCompMap :
    (extendScalars.{u, u, u} e).obj X ⟶ (extendScalars.{u, u, u} e').obj X' :=
  extendScalarsSquareMap h e e' (RingHom.id T) (by rw [RingHom.id_comp, he]) ψ ≫
    (restrictScalarsId'App (RingHom.id T) rfl _).hom

/-- For a factorization `S ⟶ S' ⟶ T` of a ring homomorphism and an `S`-linear map `ψ : X ⟶ X'` to an
`S'`-module, the induced map `T ⊗[S] X ⟶ T ⊗[S'] X'` sends `t ⊗ x` to `t ⊗ ψ x`. -/
@[simp]
lemma extendScalarsCompMap_mk (t : T) (x : X) :
    extendScalarsCompMap e e' h he ψ (ExtendScalars.mk e t x) =
      ExtendScalars.mk e' t (show X' from ψ x) :=
  extendScalarsSquareMap_mk h e e' (RingHom.id T) _ ψ t x

/-- The maps `t ⊗ x ↦ t ⊗ ψ x` commute with the maps induced by a commutative square. -/
@[reassoc]
lemma extendScalarsCompMap_naturality {Y : ModuleCat.{u} S} {Y' : ModuleCat.{u} S'}
    (χ : Y ⟶ (restrictScalars.{u, u, u} h).obj Y') (d : X ⟶ Y) (d' : X' ⟶ Y')
    (hd : ψ ≫ (restrictScalars.{u, u, u} h).map d' = d ≫ χ) :
    extendScalarsCompMap e e' h he ψ ≫ (extendScalars.{u, u, u} e').map d' =
      (extendScalars.{u, u, u} e).map d ≫ extendScalarsCompMap e e' h he χ := by
  have n₁ := extendScalarsSquareMap_naturality h e e' (RingHom.id T)
    (by rw [RingHom.id_comp, he]) ψ χ d d' hd
  have n₂ := (restrictScalarsId' (RingHom.id T) rfl).hom.naturality
    ((extendScalars.{u, u, u} e').map d')
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) n₂.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) n₁).trans (Category.assoc _ _ _))))

end Modules

/-- The morphism of complexes `T ⊗[S] K ⟶ T ⊗[S'] K'` induced by a morphism `κ : K ⟶ K'` of
complexes of `S`-modules to a complex of `S'`-modules, for a factorization `e = e' ∘ h`. -/
def extendScalarsCompMapComplex {ι : Type*} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} S) c} {K' : HomologicalComplex (ModuleCat.{u} S') c}
    (κ : K ⟶ ((restrictScalars.{u, u, u} h).mapHomologicalComplex c).obj K') :
    ((extendScalars.{u, u, u} e).mapHomologicalComplex c).obj K ⟶
      ((extendScalars.{u, u, u} e').mapHomologicalComplex c).obj K' where
  f n := extendScalarsCompMap e e' h he (κ.f n)
  comm' i j _ := extendScalarsCompMap_naturality e e' h he (κ.f i) (κ.f j) (K.d i j) (K'.d i j)
    (κ.comm i j)

/-- The morphism of complexes `T ⊗[S] K ⟶ T ⊗[S'] K'` induced by a morphism `κ : K ⟶ K'` for a
factorization `S ⟶ S' ⟶ T` of a ring homomorphism is in degree `n` the map
`T ⊗[S] K_n ⟶ T ⊗[S'] K'_n` induced by the component of `κ`. -/
@[simp]
lemma extendScalarsCompMapComplex_f {ι : Type*} {c : ComplexShape ι}
    {K : HomologicalComplex (ModuleCat.{u} S) c} {K' : HomologicalComplex (ModuleCat.{u} S') c}
    (κ : K ⟶ ((restrictScalars.{u, u, u} h).mapHomologicalComplex c).obj K') (n : ι) :
    (extendScalarsCompMapComplex e e' h he κ).f n = extendScalarsCompMap e e' h he (κ.f n) :=
  rfl

end Comp

end ModuleCat
