/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.DerivedStalkSpecialization

/-!
# Specialization of derived stalks is a localization

Let `x` be a generalization of a point `y` of a scheme `X`, and let `K` be an object of `D(𝒪_X)`
whose `n`-th cohomology sheaf is quasi-coherent.  The map `Hⁿ(K_y) → Hⁿ(K_x)` is the localization at
the elements of `𝒪_{X,y}` that become units in `𝒪_{X,x}`.

## Main results

* `AlgebraicGeometry.Scheme.exists_smul_eq_zero_of_derivedStalkSpecialization_eq_zero`: an element
  of the kernel is annihilated by an element of `𝒪_{X,y}` that is a unit in `𝒪_{X,x}`.
* `AlgebraicGeometry.Scheme.exists_derivedStalkSpecialization_eq_smul`: each element of `Hⁿ(K_x)` is
  the image of an element of `Hⁿ(K_y)` up to such a factor.

## Tags

derived category, stalk, specialization, localization
-/

public section

open CategoryTheory DerivedCategory
open DCAG.ModuleSkyscraper (modulesStalkFunctor)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}} {x y : X} (h : x ⤳ y)

/-- An element of the stalk `M_y` of a quasi-coherent module that vanishes in `M_x` is annihilated
by an element of `𝒪_{X,y}` that is a unit in `𝒪_{X,x}`. -/
theorem Modules.exists_smul_eq_zero_of_stalkSpecialization_eq_zero (M : X.Modules)
    [M.IsQuasicoherent] {m : (modulesStalkFunctor X y).obj M}
    (hm : M.stalkSpecialization h m = 0) :
    ∃ r : X.presheaf.stalk y, IsUnit (X.presheaf.stalkSpecializes h r) ∧ r • m = 0 := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let := DCAG.ModuleStalkSpecialization.stalkModule M y
  let := DCAG.ModuleStalkSpecialization.stalkSpecializesModule M h
  have := DCAG.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes M h
  obtain ⟨⟨r, hr⟩, hr'⟩ := (IsLocalizedModule.eq_zero_iff
    ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y)).primeCompl
    (DCAG.ModuleStalkSpecialization.stalkSpecializesₗ M h)).mp hm
  exact ⟨r, not_not.mp hr, hr'⟩

/-- Each element of the stalk `M_x` of a quasi-coherent module is the image of an element of `M_y`
up to an element of `𝒪_{X,y}` that is a unit in `𝒪_{X,x}`. -/
theorem Modules.exists_stalkSpecialization_eq_smul (M : X.Modules) [M.IsQuasicoherent]
    (b : (modulesStalkFunctor X x).obj M) :
    ∃ (r : X.presheaf.stalk y) (m : (modulesStalkFunctor X y).obj M),
      IsUnit (X.presheaf.stalkSpecializes h r) ∧
        M.stalkSpecialization h m = X.presheaf.stalkSpecializes h r • b := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  let := DCAG.ModuleStalkSpecialization.stalkModule M y
  let := DCAG.ModuleStalkSpecialization.stalkSpecializesModule M h
  have := DCAG.ModuleStalkSpecialization.isLocalizedModule_atPrime_stalkSpecializes M h
  obtain ⟨⟨m, r, hr⟩, hr'⟩ := IsLocalizedModule.surj
    ((IsLocalRing.maximalIdeal (X.presheaf.stalk x)).under (X.presheaf.stalk y)).primeCompl
    (DCAG.ModuleStalkSpecialization.stalkSpecializesₗ M h) b
  exact ⟨r, m, not_not.mp hr, hr'.symm⟩

variable {K : DerivedCategory X.Modules} {n : ℤ}
  [((homologyFunctor X.Modules n).obj K).IsQuasicoherent]

/-- An element of `Hⁿ(K_y)` that vanishes in `Hⁿ(K_x)` is annihilated by an element of `𝒪_{X,y}`
that is a unit in `𝒪_{X,x}`. -/
theorem exists_smul_eq_zero_of_derivedStalkSpecialization_eq_zero
    {a : (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj K)} (ha : derivedStalkSpecialization h K n a = 0) :
    ∃ r : X.presheaf.stalk y, IsUnit (X.presheaf.stalkSpecializes h r) ∧ r • a = 0 := by
  let α (z : X) := (((modulesStalkFunctor X z).mapDerivedCategoryHomologyIso n).app K).toLinearEquiv
  obtain ⟨r, hr, hr'⟩ := Modules.exists_smul_eq_zero_of_stalkSpecialization_eq_zero h _
    (m := α y a) ((α x).symm.map_eq_zero_iff.mp ha)
  exact ⟨r, hr, (α y).map_eq_zero_iff.mp ((map_smul (α y) r a).trans hr')⟩

/-- Each element of `Hⁿ(K_x)` is the image of an element of `Hⁿ(K_y)` up to an element of `𝒪_{X,y}`
that is a unit in `𝒪_{X,x}`. -/
theorem exists_derivedStalkSpecialization_eq_smul
    (b : (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk x)) n).obj
      ((derivedStalkFunctor x).obj K)) :
    ∃ (r : X.presheaf.stalk y) (a : (homologyFunctor (ModuleCat.{u} (X.presheaf.stalk y)) n).obj
      ((derivedStalkFunctor y).obj K)), IsUnit (X.presheaf.stalkSpecializes h r) ∧
        derivedStalkSpecialization h K n a = X.presheaf.stalkSpecializes h r • b := by
  let α (z : X) := (((modulesStalkFunctor X z).mapDerivedCategoryHomologyIso n).app K).toLinearEquiv
  obtain ⟨r, m, hr, hm⟩ := Modules.exists_stalkSpecialization_eq_smul h _ (α x b)
  refine ⟨r, (α y).symm m, hr, (α x).injective ?_⟩
  refine ((α x).apply_symm_apply _).trans ?_
  refine congr(Modules.stalkSpecialization h _ $((α y).apply_symm_apply m)).trans (hm.trans ?_)
  exact (map_smul (α x) _ b).symm

end AlgebraicGeometry.Scheme
