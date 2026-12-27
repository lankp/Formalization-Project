/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Linear

/-!
# Scalars and the restriction of scalars on derived categories

Let `φ : R →+* R'` be a homomorphism of commutative rings.  The restriction of scalars
`D(R') ⥤ D(R)` sends multiplication by `φ r` to multiplication by `r`, and so its left adjoint sends
multiplication by `r` to multiplication by `φ r`.

## Main results

* `ModuleCat.mapDerivedCategory_restrictScalars_map_smul_id`: the restriction of scalars.
* `ModuleCat.map_smul_id_of_adjunction_restrictScalars`: its left adjoint.

## Tags

derived category, restriction of scalars, extension of scalars, linear functor
-/

public section

open CategoryTheory

universe w w' u

namespace ModuleCat

variable {R R' : Type u} [CommRing R] [CommRing R'] (φ : R →+* R')
  [HasDerivedCategory.{w} (ModuleCat.{u} R)] [HasDerivedCategory.{w'} (ModuleCat.{u} R')]

/-- The restriction of scalars `D(R') ⥤ D(R)` sends multiplication by `φ r` to multiplication by
`r`. -/
theorem mapDerivedCategory_restrictScalars_map_smul_id (r : R)
    (N : DerivedCategory (ModuleCat.{u} R')) :
    (restrictScalars φ).mapDerivedCategory.map (φ r • 𝟙 N) = r • 𝟙 _ := by
  have hK (K : CochainComplex (ModuleCat.{u} R') ℤ) :
      (restrictScalars φ).mapDerivedCategory.map (φ r • 𝟙 (DerivedCategory.Q.obj K)) =
        r • 𝟙 _ := by
    have h := (restrictScalars φ).mapDerivedCategoryFactors_hom_naturality (φ r • 𝟙 K)
    have h' : ((restrictScalars φ).mapHomologicalComplex (ComplexShape.up ℤ)).map (φ r • 𝟙 K) =
        r • 𝟙 _ := by
      ext i x
      rfl
    rw [h', DerivedCategory.Q.map_smul, DerivedCategory.Q.map_smul, CategoryTheory.Functor.map_id,
      CategoryTheory.Functor.map_id, Linear.comp_smul] at h
    refine (cancel_mono ((restrictScalars φ).mapDerivedCategoryFactors.hom.app K)).1 (h.trans ?_)
    rw [Linear.smul_comp, Category.id_comp]
    exact congrArg (r • ·) (Category.comp_id _)
  let e := DerivedCategory.Q.objObjPreimageIso N
  have h : φ r • 𝟙 N = e.inv ≫ (φ r • 𝟙 _) ≫ e.hom := by
    rw [Linear.smul_comp, Category.id_comp, Linear.comp_smul, Iso.inv_hom_id]
  rw [h, Functor.map_comp, Functor.map_comp, hK, Linear.smul_comp, Category.id_comp,
    Linear.comp_smul, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]

/-- A left adjoint of the restriction of scalars `D(R') ⥤ D(R)` sends multiplication by `r` to
multiplication by `φ r`. -/
theorem map_smul_id_of_adjunction_restrictScalars
    {F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R')}
    (adj : F ⊣ (restrictScalars φ).mapDerivedCategory) (r : R)
    (M : DerivedCategory (ModuleCat.{u} R)) : F.map (r • 𝟙 M) = φ r • 𝟙 _ := by
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    mapDerivedCategory_restrictScalars_map_smul_id, adj.unit_naturality, Linear.smul_comp,
    Category.id_comp, Linear.comp_smul]
  exact congrArg (r • ·) (Category.comp_id _).symm

end ModuleCat
