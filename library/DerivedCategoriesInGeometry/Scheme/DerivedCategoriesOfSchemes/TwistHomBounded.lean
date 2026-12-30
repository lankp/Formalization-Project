/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCohomologyGrowth
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.DetectingBoundednessOfAPerfectComplex
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LimitHomDescent.Counterexample
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.TensorPowCongrIntBidegree
public import SchemeTheory.ChowHomologyAndChernClasses.ChernClassDerived.TwistByInvertible

/-!
# Morphisms from the powers of an invertible module to complexes in low degrees

On a quasi-compact and quasi-separated scheme `X` there is an integer `d` such that
`Hom(𝓛, S) = 0` for every invertible module `𝓛` and every complex `S` with quasi-coherent
cohomology in degrees `≤ -d`: tensoring with the inverse of `𝓛` reduces the statement to `𝓛 = 𝒪_X`,
where it is the bound for the cohomological dimension of `X`. The statement here is for the powers
of one invertible module.

## Main results

* `AlgebraicGeometry.exists_forall_subsingleton_hom_tensorPowModule`: the bound.

## References

* [Bal09, Lemma 7.7]
* [Stacks Project, Tag 09M4](https://stacks.math.columbia.edu/tag/09M4)
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Ample

universe u

attribute [local instance 100000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable (X : Scheme.{u}) [CompactSpace X] [QuasiSeparatedSpace X] (L : X.Modules)
  [IsInvertibleModule X L]

/-- **Morphisms from the powers of an invertible module to complexes in low degrees vanish,
uniformly.** On a quasi-compact and quasi-separated scheme there is a natural number `d` with
`Hom(𝓛^l, S) = 0` for all integers `l` and all `S` with quasi-coherent cohomology in degrees
`≤ -d`. -/
theorem exists_forall_subsingleton_hom_tensorPowModule :
    ∃ d : ℕ, ∀ (l : ℤ) (S : DerivedCategory X.Modules),
      (∀ j, ((DerivedCategory.homologyFunctor X.Modules j).obj S).IsQuasicoherent) →
        S.IsLE (-(d : ℤ)) → Subsingleton
          ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L l) ⟶ S) := by
  obtain ⟨a, b, -, h⟩ := DCAG.DerivedQCoh.exists_window_subsingleton_hom_of_isPerfect_qcqs X
    ((DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf))
    (DescentSituation.isPerfect_unitObj _)
  refine ⟨a.natAbs + 1, fun l S hS hS₀ ↦ ?_⟩
  let T := DCAG.Chow.twistFunctor (tensorPowModule X L (-l))
  let F := T.mapDerivedCategory
  have : F.IsEquivalence := DCAG.Injectives.mapDerivedCategory_isEquivalence T
  let e : F.obj ((DerivedCategory.singleFunctor X.Modules 0).obj (tensorPowModule X L l)) ≅
      (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf) :=
    (T.mapDerivedCategorySingleFunctor 0).app _ ≪≫ (DerivedCategory.singleFunctor _ 0).mapIso
      (DCAG.AlgebraicGeometry.TensorPowCongrInt.tensorPowModuleInvIsoRight X L l)
  have eH (j : ℤ) : (DerivedCategory.homologyFunctor X.Modules j).obj (F.obj S) ≅
      T.obj ((DerivedCategory.homologyFunctor X.Modules j).obj S) :=
    (DCAG.PseudoCoherence.mapDerivedCategoryHomologyIso T j).app S
  have h₀ := h (F.obj S) (fun j ↦ ?_) fun j hj _ ↦ IsZero.of_iso
    (T.map_isZero (DerivedCategory.isZero_of_isLE S (-((a.natAbs + 1 : ℕ) : ℤ)) j (by lia))) (eH j)
  · exact ⟨fun x y ↦ F.map_injective ((cancel_epi e.inv).1 (h₀.elim _ _))⟩
  · refine (SheafOfModules.isQuasicoherent X.ringCatSheaf).prop_of_iso (eH j).symm ?_
    exact @tensorSheaf_isQuasicoherent X.toRingedSpace _ _ (hS j)
      (DCAG.AmpleGlobalGeneration.isQuasicoherent_tensorPowModule L (-l))

end AlgebraicGeometry
