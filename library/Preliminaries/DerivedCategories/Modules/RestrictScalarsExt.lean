/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.CategoryTheory.Shift.ShiftedHom
public import Mathlib.RingTheory.Finiteness.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.Modules.ModuleCatAlgebra

/-!
# Restriction of scalars on Ext modules

For a homomorphism `S → R` of commutative rings, restriction of scalars induces `S`-linear maps
$\operatorname{Ext}^n_R(M, N) \to \operatorname{Ext}^n_S(M, N)$ for `M`, `N` in `D(R)`.

## Main definitions

* `DerivedCategory.restrictExt`: these maps.

## Main results

* `DerivedCategory.derivedCategoryBBounded_restrictScalars`: for `R` finite over
  `S`, restriction preserves complexes with bounded and finite cohomology.
* `DerivedCategory.exists_forall_lt_subsingleton_ext`: Ext modules of bounded
  complexes vanish in low degrees.
-/

@[expose] public section

open CategoryTheory

open scoped ModuleCat.Algebra

universe u

noncomputable section

/-- Restriction of scalars along `S → R` is an `S`-linear functor. -/
instance ModuleCat.instLinearRestrictScalarsAlgebraMap (S : Type u) {R : Type u} [CommRing S]
    [CommRing R] [Algebra S R] : (ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).Linear S :=
  inferInstanceAs ((ModuleCat.restrictScalars.{u, u, u} (Algebra.ofId S R).toRingHom).Linear S)

namespace DerivedCategory

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (S : Type u) {R : Type u} [CommRing S] [CommRing R] [Algebra S R]

variable (M N : DerivedCategory (ModuleCat.{u} R))

/-- Restriction of scalars along `S → R` on the modules
$\operatorname{Ext}^n_R(M, N) = \operatorname{Hom}_{D(R)}(M, N[n])$, as an `S`-linear map. -/
def restrictExt (n : ℤ) : (M ⟶ N⟦n⟧) →ₗ[S]
    ((ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj M ⟶
      ((ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj N)⟦n⟧) where
  toFun u := ShiftedHom.map u (ModuleCat.restrictScalars.{u, u, u}
    (algebraMap S R)).mapDerivedCategory
  map_add' u v := by simp [ShiftedHom.map]
  map_smul' r u := by simp [ShiftedHom.map]

/-- Restriction of scalars on $\operatorname{Ext}^n$ is the action of the functor of restriction of
scalars on shifted morphisms. -/
lemma restrictExt_apply (n : ℤ) (u : M ⟶ N⟦n⟧) :
    restrictExt S M N n u = ShiftedHom.map u (ModuleCat.restrictScalars.{u, u, u}
      (algebraMap S R)).mapDerivedCategory :=
  rfl

variable {M N}

/-- For `R` finite over `S`, restriction of scalars preserves the complexes with bounded and finite
cohomology. -/
lemma derivedCategoryBBounded_restrictScalars [Module.Finite S R]
    (hM : DerivedCategoryB.derivedCategoryBBounded
      (fun X : ModuleCat.{u} R ↦ Module.Finite R X) M) :
    DerivedCategoryB.derivedCategoryBBounded (fun X : ModuleCat.{u} S ↦ Module.Finite S X)
      ((ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)).mapDerivedCategory.obj M) := by
  let F := ModuleCat.restrictScalars.{u, u, u} (algebraMap S R)
  let e (n : ℤ) : (homologyFunctor (ModuleCat.{u} S) n).obj (F.mapDerivedCategory.obj M) ≅
      F.obj ((homologyFunctor (ModuleCat.{u} R) n).obj M) :=
    (F.mapDerivedCategoryHomologyIso n).app M
  obtain ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hfin⟩ := hM
  refine ⟨⟨⟨a, fun n hn ↦ (F.map_isZero (ha n hn)).of_iso (e n)⟩,
    ⟨b, fun n hn ↦ (F.map_isZero (hb n hn)).of_iso (e n)⟩⟩, fun n ↦ ?_⟩
  let X := (homologyFunctor (ModuleCat.{u} R) n).obj M
  have : Module.Finite R X := hfin n
  have h : Module.Finite S X := Module.Finite.trans R X
  have h' : Module.Finite S (F.obj X) := h
  exact Module.Finite.equiv (e n).symm.toLinearEquiv

/-- For `M` bounded above and `N` bounded below there is `n₀` such that
$\operatorname{Ext}^n(M, N) = 0$ for all `n < n₀`. -/
lemma exists_forall_lt_subsingleton_ext {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]
    {M N : DerivedCategory C} (hM : DerivedCategoryB.IsBoundedAbove M)
    (hN : DerivedCategoryB.IsBoundedBelow N) :
    ∃ n₀ : ℤ, ∀ n < n₀, Subsingleton (M ⟶ N⟦n⟧) := by
  obtain ⟨b, hb⟩ := hM
  obtain ⟨a, ha⟩ := hN
  have : M.IsLE b := (isLE_iff M b).2 hb
  have : N.IsGE a := (isGE_iff N a).2 ha
  refine ⟨a - b, fun n hn ↦ ⟨fun x y ↦ sub_eq_zero.1 ?_⟩⟩
  have : (N⟦n⟧).IsGE (a - n) := TStructure.t.isGE_shift N a n (a - n) (by lia)
  exact TStructure.t.zero_of_isLE_of_isGE (x - y) b (a - n) (by lia) inferInstance
    inferInstance

end DerivedCategory
