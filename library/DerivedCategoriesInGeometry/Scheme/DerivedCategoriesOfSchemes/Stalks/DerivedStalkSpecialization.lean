/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Preliminaries.CohomologyOfSheaves.BaseChange.DerivedStalk
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# Specialization of the cohomology of derived stalks

Let `x` be a generalization of a point `y` of a scheme `X`.  For an object `K` of `D(𝒪_X)` the
cohomology of the derived stalk `K_y` is the stalk at `y` of the cohomology sheaf of `K`, so the
maps `Hⁿ(K)_y → Hⁿ(K)_x` are maps `Hⁿ(K_y) → Hⁿ(K_x)`, linear along `𝒪_{X,y} → 𝒪_{X,x}`.  For a
module `M` placed in degree `n` this is the map `M_y → M_x`.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.stalkSpecialization`: the map `M_y → M_x`.
* `AlgebraicGeometry.Scheme.derivedStalkSpecialization`: the map `Hⁿ(K_y) → Hⁿ(K_x)`.
* `AlgebraicGeometry.Scheme.singleStalkClass`: the isomorphism `M_y ≅ Hⁿ(M[-n]_y)`.

## Main results

* `AlgebraicGeometry.Scheme.derivedStalkSpecialization_map`: naturality in `K`.
* `AlgebraicGeometry.Scheme.derivedStalkSpecialization_singleStalkClass`: the value on the class of
  an element of `M_y`.

## Tags

derived category, stalk, specialization
-/

@[expose] public noncomputable section

open CategoryTheory DerivedCategory TopologicalSpace
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {x y : X} (h : x ⤳ y)

/-- The map `M_y → M_x` of the stalks of a module at a point `y` and at a generalization `x`, linear
along the map of local rings. -/
def Modules.stalkSpecialization (M : X.Modules) :
    (modulesStalkFunctor X y).obj M →ₛₗ[(X.presheaf.stalkSpecializes h).hom]
      (modulesStalkFunctor X x).obj M where
  toFun m := M.presheaf.stalkSpecializes h m
  map_add' := map_add (M.presheaf.stalkSpecializes h).hom
  map_smul' r m := DCAG.ModuleStalkSpecialization.stalkSpecializes_smul M h r m

/-- The specialization of stalks is natural. -/
theorem Modules.stalkSpecialization_map {M N : X.Modules} (f : M ⟶ N)
    (m : (modulesStalkFunctor X y).obj M) :
    N.stalkSpecialization h ((modulesStalkFunctor X y).map f m) =
      (modulesStalkFunctor X x).map f (M.stalkSpecialization h m) :=
  congr($(TopCat.Presheaf.stalkSpecializes_stalkFunctor_map
    ((Modules.toPresheaf X).map f) h) m).symm

/-- The map `Hⁿ(K_y) → Hⁿ(K_x)` for a generalization `x` of `y`. -/
def derivedStalkSpecialization (K : DerivedCategory X.Modules) (n : ℤ) :
    (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).obj ((derivedStalkFunctor y).obj K)
      →ₛₗ[(X.presheaf.stalkSpecializes h).hom]
    (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n).obj ((derivedStalkFunctor x).obj K) :=
  (((modulesStalkFunctor X x).mapDerivedCategoryHomologyIso n).inv.app K).hom ∘ₛₗ
    (((homologyFunctor X.Modules n).obj K).stalkSpecialization h ∘ₛₗ
      (((modulesStalkFunctor X y).mapDerivedCategoryHomologyIso n).hom.app K).hom)

/-- The specialization of the cohomology of derived stalks is natural. -/
theorem derivedStalkSpecialization_map {K L : DerivedCategory X.Modules} (f : K ⟶ L) (n : ℤ)
    (e : (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj K)) :
    derivedStalkSpecialization h L n ((homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).map
        ((derivedStalkFunctor y).map f) e) =
      (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n).map ((derivedStalkFunctor x).map f)
        (derivedStalkSpecialization h K n e) := by
  have h₁ := congr($(((modulesStalkFunctor X y).mapDerivedCategoryHomologyIso n).hom.naturality f)
    e)
  have h₂ := fun e' ↦ congr($(((modulesStalkFunctor X x).mapDerivedCategoryHomologyIso
    n).inv.naturality f) e')
  exact (congr((((modulesStalkFunctor X x).mapDerivedCategoryHomologyIso n).inv.app L)
    (((homologyFunctor X.Modules n).obj L).stalkSpecialization h $h₁)).trans
      congr((((modulesStalkFunctor X x).mapDerivedCategoryHomologyIso n).inv.app L)
        $(Modules.stalkSpecialization_map h _ _))).trans (h₂ _)

/-- The class in `Hⁿ` of the stalk at `y` of a module `M` placed in degree `n` that is given by an
element of `M_y`. -/
def singleStalkClass (y : X) (M : X.Modules) (n : ℤ) : (modulesStalkFunctor X y).obj M ≃ₗ[
    X.presheaf.stalk y] (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj ((singleFunctor X.Modules n).obj M)) :=
  ((modulesStalkFunctor X y).mapIso
    ((singleFunctorCompHomologyFunctorIso X.Modules n).app M).symm ≪≫
      (((modulesStalkFunctor X y).mapDerivedCategoryHomologyIso n).app _).symm).toLinearEquiv

/-- The class of an element of a stalk is natural in the module. -/
theorem singleStalkClass_map (y : X) {M N : X.Modules} (f : M ⟶ N) (n : ℤ)
    (m : (modulesStalkFunctor X y).obj M) :
    (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).map ((derivedStalkFunctor y).map
        ((singleFunctor X.Modules n).map f)) (singleStalkClass y M n m) =
      singleStalkClass y N n ((modulesStalkFunctor X y).map f m) := by
  have h₁ := fun e ↦ congr($(((modulesStalkFunctor X y).mapDerivedCategoryHomologyIso
    n).inv.naturality ((singleFunctor X.Modules n).map f)) e)
  have h₂ := congr((modulesStalkFunctor X y).map
    $((singleFunctorCompHomologyFunctorIso X.Modules n).inv.naturality f) m)
  simp only [Functor.map_comp] at h₂
  exact (h₁ _).symm.trans congr((((modulesStalkFunctor X y).mapDerivedCategoryHomologyIso
    n).inv.app ((singleFunctor X.Modules n).obj N)) $(h₂.symm))

/-- The specialization of the class of an element of `M_y` is the class of its image in `M_x`. -/
theorem derivedStalkSpecialization_singleStalkClass (M : X.Modules) (n : ℤ)
    (m : (modulesStalkFunctor X y).obj M) :
    derivedStalkSpecialization h _ n (singleStalkClass y M n m) =
      singleStalkClass x M n (M.stalkSpecialization h m) := by
  have h₁ := fun e ↦ congr($(((modulesStalkFunctor X y).mapDerivedCategoryHomologyIso
    n).inv_hom_id_app ((singleFunctor X.Modules n).obj M)) e)
  exact congr((((modulesStalkFunctor X x).mapDerivedCategoryHomologyIso n).inv.app _)
    $(congr(((homologyFunctor X.Modules n).obj _).stalkSpecialization h $(h₁ _)).trans
      (Modules.stalkSpecialization_map h _ m)))

end AlgebraicGeometry.Scheme
