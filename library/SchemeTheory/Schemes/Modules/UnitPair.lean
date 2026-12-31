/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.AdditiveFunctorBiproduct
public import SchemeTheory.Divisors.ReflexiveHull.UnitDual
public import SchemeTheory.PropertiesOfSchemes.DualBiproduct
public import SchemeTheory.Schemes.Modules.InvertibleBiproduct
public import SchemeTheory.Schemes.Modules.UnitScalar

/-!
# Endomorphisms of the free module of rank two

A two by two matrix of functions on a scheme $X$ gives an endomorphism of
$\mathcal{O}_X \oplus \mathcal{O}_X$. Its cokernel is the module with two generators and the rows of
the matrix as relations.

## Main definitions

* `AlgebraicGeometry.Scheme.unitPair`, `AlgebraicGeometry.Scheme.unitPairMap`: the module and the
  endomorphism of a matrix.
* `AlgebraicGeometry.Scheme.unitPairDualIso`: the module is its own dual.

## Main results

* `AlgebraicGeometry.Scheme.unitPairDualIso_hom_comp_dualMap_unitPairMap`: the dual of the
  endomorphism of a matrix is that of the transposed matrix.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  DCAG.RelativeProj DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry.Scheme

variable {X T : Scheme.{u}}

/-- The free module $\mathcal{O}_X \oplus \mathcal{O}_X$. It is an abbreviation, so that the lemmas
on biproducts apply. -/
abbrev unitPair (X : Scheme.{u}) : X.Modules := Scheme.unitModule X ⊞ Scheme.unitModule X

/-- The module $\mathcal{O} \oplus \mathcal{O}$ is finite locally free of rank two. -/
theorem isFiniteLocallyFreeOfRank_unitPair (X : Scheme.{u}) :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (unitPair X) 2 :=
  Modules.isFiniteLocallyFreeOfRank_biprod_of_isInvertible _ _ (isInvertible_unitModule X)
    (isInvertible_unitModule X)

/-- The module $\mathcal{O} \oplus \mathcal{O}$ is quasi-coherent. -/
instance (X : Scheme.{u}) : (unitPair X).IsQuasicoherent :=
  have := (isFiniteLocallyFreeOfRank_unitPair X).isFiniteLocallyFree
  SheafOfModules.isQuasicoherent_of_isFiniteLocallyFree _

/-- The endomorphism of $\mathcal{O}_X \oplus \mathcal{O}_X$ that carries the `i`-th generator to
the `i`-th row of the matrix `M`. -/
def unitPairMap (M : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)) : unitPair X ⟶ unitPair X :=
  biprod.desc (biprod.lift (unitScalar (M 0 0)) (unitScalar (M 0 1)))
    (biprod.lift (unitScalar (M 1 0)) (unitScalar (M 1 1)))

/-- If the endomorphism of a matrix is zero, then so are the entries. -/
theorem eq_zero_of_unitPairMap_eq_zero {M : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)} (h : unitPairMap M = 0)
    (r s : Fin 2) : M r s = 0 := by
  have h00 : biprod.inl ≫ unitPairMap M ≫ biprod.fst = unitScalar (M 0 0) := by simp [unitPairMap]
  have h01 : biprod.inl ≫ unitPairMap M ≫ biprod.snd = unitScalar (M 0 1) := by simp [unitPairMap]
  have h10 : biprod.inr ≫ unitPairMap M ≫ biprod.fst = unitScalar (M 1 0) := by simp [unitPairMap]
  have h11 : biprod.inr ≫ unitPairMap M ≫ biprod.snd = unitScalar (M 1 1) := by simp [unitPairMap]
  rw [h, zero_comp, comp_zero] at h00 h01 h10 h11
  have hz (a : Γ(X, ⊤)) (h : 0 = unitScalar a) : a = 0 := by
    exact (unitScalar_app_one a).symm.trans
      (congrArg (fun φ : X.unitModule ⟶ X.unitModule ↦ φ.app ⊤ (1 : Γ(X, ⊤))) h.symm)
  fin_cases r <;> fin_cases s
  exacts [hz _ h00, hz _ h01, hz _ h10, hz _ h11]

/-- Two morphisms on the summands of a sum determine whether the pullback is killed by `φ`. -/
theorem Modules.pullback_map_biprod_comp_eq_zero_iff {A B C : X.Modules} (g : T ⟶ X) (f : A ⊞ B ⟶ C)
    {D : T.Modules} (φ : (Scheme.Modules.pullback g).obj C ⟶ D) :
    (Scheme.Modules.pullback g).map f ≫ φ = 0 ↔
      (Scheme.Modules.pullback g).map (biprod.inl ≫ f) ≫ φ = 0 ∧
      (Scheme.Modules.pullback g).map (biprod.inr ≫ f) ≫ φ = 0 := by
  simp only [Functor.map_comp, Category.assoc]
  refine ⟨fun h ↦ by simp [h], fun ⟨h₁, h₂⟩ ↦ ?_⟩
  rw [← Category.id_comp ((Scheme.Modules.pullback g).map f ≫ φ), ← CategoryTheory.Functor.map_id,
    ← biprod.total, Functor.map_add, Preadditive.add_comp, Functor.map_comp, Functor.map_comp,
    Category.assoc, Category.assoc, h₁, h₂]
  simp

/-- The structure sheaf is its own dual. -/
def unitModuleDualIso (X : Scheme.{u}) : Scheme.unitModule X ≅ dualSheaf (Scheme.unitModule X) :=
  (unitDualIso X).symm

/-- The dual of a multiplication is the same multiplication. -/
theorem unitModuleDualIso_hom_comp_dualMap_unitScalar (r : Γ(X, ⊤)) :
    (unitModuleDualIso X).hom ≫ dualMap (unitScalar r) = unitScalar r ≫
    (unitModuleDualIso X).hom := by
  rw [← Iso.comp_inv_eq, Category.assoc]
  apply unitModule_end_ext
  rw [unitScalar_app_one]
  have h1 : dualPairing (Scheme.unitModule X) (mulFunctional X (U := ⊤) (1 : Γ(X, ⊤)))
      (Over.mk (𝟙 _)) ((unitScalar r).app ⊤ (1 : Γ(X, ⊤))) = r := by
    rw [unitScalar_app_one, mulFunctional_def]
    refine (dualPairing_smul _ _ _ _ _).trans ?_
    refine (congrArg _ (dualPairing_unitFunctional _ _ _ _)).trans ?_
    refine Eq.trans ?_ (one_mul r)
    refine congrArg (· * r) ?_
    exact map_one (X.presheaf.map _).hom
  exact h1

/-- The module $\mathcal{O}_X \oplus \mathcal{O}_X$ is its own dual. -/
def unitPairDualIso : unitPair X ≅ dualSheaf (unitPair X) where
  hom := biprod.desc ((unitModuleDualIso X).hom ≫ dualMap biprod.fst)
    ((unitModuleDualIso X).hom ≫ dualMap biprod.snd)
  inv := biprod.lift (dualMap biprod.inl ≫ (unitModuleDualIso X).inv)
    (dualMap biprod.inr ≫ (unitModuleDualIso X).inv)
  hom_inv_id := by
    have k (f : unitPair X ⟶ Scheme.unitModule X) (g : Scheme.unitModule X ⟶ unitPair X) :
        dualMap f ≫ dualMap g ≫ (unitModuleDualIso X).inv = dualMap (g ≫ f) ≫
        (unitModuleDualIso X).inv := by
      rw [dualMap_comp, Category.assoc]
    refine biprod.hom_ext' _ _ ?_ ?_ <;> refine biprod.hom_ext _ _ ?_ ?_ <;>
      simp [k, dualMap_zero]
  inv_hom_id := by
    rw [biprod.lift_desc, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
      Iso.inv_hom_id_assoc, ← dualMap_comp, ← dualMap_comp, ← dualMap_add, biprod.total, dualMap_id]

/-- The dual of the endomorphism of a matrix is the endomorphism of the transposed matrix. -/
theorem unitPairDualIso_hom_comp_dualMap_unitPairMap (M : Matrix (Fin 2) (Fin 2) Γ(X, ⊤)) :
    unitPairDualIso.hom ≫ dualMap (unitPairMap M) = unitPairMap M.transpose ≫
    unitPairDualIso.hom := by
  have h1 : unitPairMap M ≫ biprod.fst = biprod.fst ≫ unitScalar (M 0 0) + biprod.snd ≫
      unitScalar (M 1 0) := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [unitPairMap]
  have h2 : unitPairMap M ≫ biprod.snd = biprod.fst ≫ unitScalar (M 0 1) + biprod.snd ≫
      unitScalar (M 1 1) := by
    refine biprod.hom_ext' _ _ ?_ ?_ <;> simp [unitPairMap]
  have k (f : unitPair X ⟶ Scheme.unitModule X) : ((unitModuleDualIso X).hom ≫ dualMap f) ≫
      dualMap (unitPairMap M) =
      (unitModuleDualIso X).hom ≫ dualMap (unitPairMap M ≫ f) := by
    rw [dualMap_comp, Category.assoc]
  have k' (f : unitPair X ⟶ Scheme.unitModule X) (r) : (unitModuleDualIso X).hom ≫
      dualMap (f ≫ unitScalar r) =
      unitScalar r ≫ (unitModuleDualIso X).hom ≫ dualMap f := by
    rw [dualMap_comp, ← Category.assoc, unitModuleDualIso_hom_comp_dualMap_unitScalar,
      Category.assoc]
  refine biprod.hom_ext' _ _ ?_ ?_
  · rw [unitPairDualIso, biprod.inl_desc_assoc, k, h1, dualMap_add, Preadditive.comp_add, k', k',
      unitPairMap, biprod.inl_desc_assoc, biprod.lift_desc]
    rfl
  · rw [unitPairDualIso, biprod.inr_desc_assoc, k, h2, dualMap_add, Preadditive.comp_add, k', k',
      unitPairMap, biprod.inr_desc_assoc, biprod.lift_desc]
    rfl

/-- The pullback of $\mathcal{O}_X \oplus \mathcal{O}_X$ is $\mathcal{O}_T \oplus \mathcal{O}_T$. -/
def pullbackUnitPairIso (f : T ⟶ X) : unitPair T ≅ (Scheme.Modules.pullback f).obj (unitPair X) :=
  (Scheme.Modules.pullback f).biprodObjIso (Scheme.Modules.pullbackUnitIso f).symm
    (Scheme.Modules.pullbackUnitIso f).symm

end AlgebraicGeometry.Scheme
