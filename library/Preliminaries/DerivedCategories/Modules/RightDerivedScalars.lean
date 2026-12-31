/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.SmallSiteSheafification
public import Preliminaries.ModulesOnSites.Differentials
public import Preliminaries.DifferentialGradedAlgebra.DifferentialGraded.HomRepresentation
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Preliminaries.HomologicalAlgebra.Abelian.DeltaFunctor.Effaceable
public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Preliminaries.DerivedCategories.RightDerivedLinear
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.ModulesOnSites.ComplexesDGCategoryBaseRing

/-!
# Scalars on the cohomology of a right derived functor to modules

Let `A` be a commutative algebra over a commutative ring `k` and `T` a `k`-linear functor from a
`k`-linear abelian category to `A`-modules.  On $H^n(RT(K))$ the action of a scalar of `k` through
`A` is the action through `K`.

## Main results

* `CategoryTheory.Functor.homology_rightDerived_map_smul_id`
-/

public section

open CategoryTheory

universe w w' v u r

namespace CategoryTheory

/-- Let `T` be an additive functor from a `k`-linear abelian category to modules over a commutative
`k`-algebra `A`, which is `k`-linear, and `RT` its right derived functor on the unbounded derived
category.  Then a scalar `r` of `k` acts on $H^n(RT(K))$ through the endomorphism `r` of `K`. -/
theorem Functor.homology_rightDerived_map_smul_id {k A : Type*} [CommRing k] [CommRing A]
    (ψ : k →+* A)
    {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C] [CategoryTheory.Linear k C]
    [HasDerivedCategory.{w'} (ModuleCat.{r} A)] (T : C ⥤ ModuleCat.{r} A) [T.Additive]
    (hT : ∀ {X Y : C} (f : X ⟶ Y) (a : k), T.map (a • f) = ψ a • T.map f)
    (RT : DerivedCategory C ⥤ DerivedCategory (ModuleCat.{r} A))
    (α : T.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RT)
    [RT.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))] (n : ℤ) (a : k)
    (K : DerivedCategory C)
    (x : (DerivedCategory.homologyFunctor (ModuleCat.{r} A) n).obj (RT.obj K)) :
    ((DerivedCategory.homologyFunctor _ n).map (RT.map (a • 𝟙 K))).hom x = ψ a • x := by
  let _ : CategoryTheory.Linear k (ModuleCat.{r} A) := CategoryTheory.Linear.ofRingHom ψ
  have : T.Linear k := ⟨hT⟩
  have : RT.Linear k := IsRightDerivedFunctor.linear k RT α
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
  have h : (DerivedCategory.homologyFunctor _ n).map (RT.map (a • 𝟙 K)) =
      a • 𝟙 ((DerivedCategory.homologyFunctor _ n).obj (RT.obj K)) := by
    rw [RT.map_smul, Functor.map_smul, RT.map_id, Functor.map_id]
  exact congrArg (fun f ↦ f.hom x) h

end CategoryTheory
