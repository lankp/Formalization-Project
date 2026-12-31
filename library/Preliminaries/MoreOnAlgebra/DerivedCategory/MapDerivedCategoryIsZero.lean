/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/DerivedCategory/MapDerivedCategoryIsZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.IsZero
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso

/-!
# Faithful exact functors reflect zero objects of derived categories

## Main results

* `DCAG.DerivedCategoryHomology.isZero_of_isZero_mapDerivedCategory_obj`: an object of the derived
  category is zero if its image under a faithful exact functor is.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedCategoryHomology

/-- Let `F` be a faithful exact functor. An object of the derived category is zero if its image
under `F` is zero. -/
theorem isZero_of_isZero_mapDerivedCategory_obj
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasDerivedCategory C] [HasDerivedCategory D]
    (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F] [F.Faithful]
    {K : DerivedCategory C} (h : IsZero (F.mapDerivedCategory.obj K)) : IsZero K := by
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  intro n
  have hF : IsZero (F.obj ((DerivedCategory.homologyFunctor C n).obj K)) :=
    ((DerivedCategory.homologyFunctor D n).map_isZero h).of_iso
      ((mapDerivedCategoryHomologyIso F n).app K).symm
  exact (IsZero.iff_id_eq_zero _).2
    (F.map_injective (hF.eq_of_src _ _))

end DCAG.DerivedCategoryHomology
