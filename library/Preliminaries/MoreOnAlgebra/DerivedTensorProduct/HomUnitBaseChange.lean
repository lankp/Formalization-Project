/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalCohomology.LocalDualityExt
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom.HomModuleBaseChange
public import Preliminaries.MoreOnAlgebra.Tor.FlatDerivedHomology
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange

/-!
# Flat base change of the morphisms out of the ring

Let `T` be a flat algebra over a commutative ring `R`.  For `K ∈ D(R)` the functor `- ⊗^L_R T`
induces an isomorphism `T ⊗_R Hom_{D(R)}(R, K) ≅ Hom_{D(T)}(R ⊗^L_R T, K ⊗^L_R T)`: both sides are
`T ⊗_R H⁰(K) ≅ H⁰(K ⊗^L_R T)`.

## Main results

* `CochainComplex.DerivedExtensionScalars.exists_linearEquiv_tensor_hom_unit`: that isomorphism.

## References

* [Lan26m] P. Lank, Lemma 2.15.
* [Stacks] The Stacks Project, Tag 0GMT.

## Tags

derived category, extension of scalars, flat base change
-/

public noncomputable section

open CategoryTheory Limits TensorProduct ChangeOfRings
open RingTheory.TorIndependence

universe u

namespace CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

variable (R T : Type u) [CommRing R] [CommRing T] [Algebra R T]

/-- The object `R` of `D(R)`, in degree zero. -/
private abbrev unitObj : DerivedCategory (ModuleCat.{u} R) :=
  (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)

/-- The functor `- ⊗^L_R T`. -/
private abbrev ext : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} T) :=
  (totalDerivedExtensionScalars.{u, u, u} (algebraMap R T)).functor

variable [Module.Flat R T]

private theorem flat_algebraMap : (algebraMap R T).Flat := RingHom.flat_algebraMap_iff.2 ‹_›

/-- The element `1 ⊗ z` of `H⁰(K ⊗^L_R T) ≅ T ⊗_R H⁰(K)`. -/
private def tmulHomology (K : DerivedCategory (ModuleCat.{u} R))
    (z : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj K) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0).obj ((ext R T).obj K) :=
  ((flatDerivedHomologyIso.{u} (algebraMap R T) (flat_algebraMap R T) 0).app K).inv.hom
    ((1 : T) ⊗ₜ[R, algebraMap R T] z)

private theorem homology_map_tmulHomology {K K' : DerivedCategory (ModuleCat.{u} R)} (x : K ⟶ K')
    (z : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj K) :
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0).map ((ext R T).map x)).hom
        (tmulHomology R T K z) =
      tmulHomology R T K' (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map x).hom z) :=
  (congrArg (fun φ ↦ ModuleCat.Hom.hom φ ((1 : T) ⊗ₜ[R, algebraMap R T] z))
    ((flatDerivedHomologyIso.{u} (algebraMap R T) (flat_algebraMap R T) 0).inv.naturality x)).symm

/-- Evaluation of a morphism `R ⊗^L_R T ⟶ L` at the class `1 ⊗ 1`. -/
private def evalHomology (L : DerivedCategory (ModuleCat.{u} T)) :
    ((ext R T).obj (unitObj R) ⟶ L) →ₗ[T]
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0).obj L : Type u) where
  toFun y := ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0).map y).hom
    (tmulHomology R T _ (Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv R _ (𝟙 _)))
  map_add' y y' := by rw [Functor.map_add]; rfl
  map_smul' t y := by rw [Functor.map_smul]; rfl

private theorem evalHomology_map {K : DerivedCategory (ModuleCat.{u} R)} (x : unitObj R ⟶ K) :
    evalHomology R T _ ((ext R T).map x) = tmulHomology R T K
      (Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv R K x) := by
  refine (homology_map_tmulHomology R T x _).trans (congrArg _ ?_)
  rw [← Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv_naturality, Category.id_comp]

private theorem bijective_evalHomology (L : DerivedCategory (ModuleCat.{u} T)) :
    Function.Bijective (evalHomology R T L) := by
  let D := totalDerivedExtensionScalars.{u, u, u} (algebraMap R T)
  let adj := @derivedExtensionScalarsAdjunction.{u, u, u} R T _ _ (algebraMap R T) _ _
    D.functor D.comparison D.isLeftDerived
  let ρ := (ModuleCat.restrictScalars.{u} (algebraMap R T)).mapDerivedCategoryHomologyIso 0
  have h (y) : evalHomology R T L y = (ρ.hom.app L).hom
      (Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv R _ (adj.homEquiv _ _ y)) := by
    let z := Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv R _ (𝟙 (unitObj R))
    have h₁ : tmulHomology R T _ z = (ρ.hom.app _).hom
        (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map (adj.unit.app _)).hom z) :=
      flatDerivedHomologyIso_inv_app_one_tmul (algebraMap R T) (flat_algebraMap R T) 0 _ z
    have h₂ := Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv_naturality R
      (adj.homEquiv _ _ y) (𝟙 (unitObj R))
    rw [Category.id_comp, adj.homEquiv_unit, Functor.map_comp] at h₂
    rw [adj.homEquiv_unit, h₂]
    refine (congrArg ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0).map y).hom h₁).trans ?_
    exact congrArg (fun φ ↦ ModuleCat.Hom.hom φ
      (((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).map (adj.unit.app _)).hom z))
        (ρ.hom.naturality y).symm
  have h' : Function.Bijective fun z ↦ (ρ.hom.app L).hom z :=
    ((forget _).mapIso (ρ.app L)).toEquiv.bijective
  rw [funext h]
  exact h'.comp ((LinearEquiv.bijective _).comp (adj.homEquiv _ _).bijective)

/-- For `T` flat over `R` and `K ∈ D(R)`, the map `T ⊗_R Hom(R, K) ⟶ Hom(R ⊗^L_R T, K ⊗^L_R T)`,
`t ⊗ x ↦ t • (x ⊗^L_R T)`, is an isomorphism of `T`-modules. -/
theorem exists_linearEquiv_tensor_hom_unit (K : DerivedCategory (ModuleCat.{u} R)) :
    ∃ e : T ⊗[R] ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R) ⟶ K)
        ≃ₗ[T] ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R T)).functor.obj
          ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ⟶
            (totalDerivedExtensionScalars.{u, u, u} (algebraMap R T)).functor.obj K),
      ∀ t x, e (t ⊗ₜ x) =
        t • (totalDerivedExtensionScalars.{u, u, u} (algebraMap R T)).functor.map x := by
  let e₁ := (Dualizing.LocalDuality.homologyZeroFromSingleLinearEquiv R K).baseChange R T _ _
  let e₂ := DCAG.DerivedHom.HomModuleBaseChange.extendScalarsObjTensorEquiv (R := R) (A := T)
    ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj K)
  let e₃ : ((DerivedCategory.homologyFunctor (ModuleCat.{u} T) 0).obj ((ext R T).obj K) : Type u)
      ≃ₗ[T] _ := ((flatDerivedHomologyIso.{u} (algebraMap R T) (flat_algebraMap R T) 0).app
        K).toLinearEquiv
  let e₄ := LinearEquiv.ofBijective _ (bijective_evalHomology R T ((ext R T).obj K))
  let e := e₁.trans (e₂.symm.trans (e₃.symm.trans e₄.symm))
  have h (x) : e (1 ⊗ₜ x) = (ext R T).map x := by
    refine e₄.symm_apply_eq.2 ((evalHomology_map R T x).trans ?_).symm
    rfl
  refine ⟨e, fun t x ↦ ?_⟩
  rw [← h, ← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end CochainComplex.DerivedExtensionScalars
