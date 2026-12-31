/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/PseudoCoherentHomComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# Exact functors preserve the bounds of the cohomology

Let `F` be an exact functor of abelian categories. The functor that `F` induces on the derived
categories preserves the vanishing of the cohomology in a degree, below a degree and above a degree.

## Main results

* `CategoryTheory.Functor.isGE_mapDerivedCategory_obj`: it maps `D^{≥ n}` to `D^{≥ n}`.
* `CategoryTheory.Functor.isLE_mapDerivedCategory_obj`: it maps `D^{≤ n}` to `D^{≤ n}`.
-/

public section

open CategoryTheory.Limits

namespace CategoryTheory.Functor

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]
  (K : DerivedCategory C)

/-- If the cohomology of `K` vanishes in degree `j`, then so does that of the image of `K`. -/
theorem isZero_homology_mapDerivedCategory_obj (j : ℤ)
    (hK : IsZero ((DerivedCategory.homologyFunctor C j).obj K)) :
    IsZero ((DerivedCategory.homologyFunctor D j).obj (F.mapDerivedCategory.obj K)) :=
  (F.map_isZero hK).of_iso ((F.mapDerivedCategoryHomologyIso j).app K)

/-- An exact functor maps `D^{≥ n}` to `D^{≥ n}`. -/
theorem isGE_mapDerivedCategory_obj (n : ℤ) (hK : K.IsGE n) :
    (F.mapDerivedCategory.obj K).IsGE n := by
  rw [DerivedCategory.isGE_iff] at hK ⊢
  exact fun i hi ↦ F.isZero_homology_mapDerivedCategory_obj K i (hK i hi)

/-- An exact functor maps `D^{≤ n}` to `D^{≤ n}`. -/
theorem isLE_mapDerivedCategory_obj (n : ℤ) (hK : K.IsLE n) :
    (F.mapDerivedCategory.obj K).IsLE n := by
  rw [DerivedCategory.isLE_iff] at hK ⊢
  exact fun i hi ↦ F.isZero_homology_mapDerivedCategory_obj K i (hK i hi)

end CategoryTheory.Functor

end
