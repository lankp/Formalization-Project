/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/PuncturedConeDepthDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Ubiquity
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UniversallyCatenary
public import Preliminaries.MoreOnAlgebra.DerivedComplete.CompleteKoszulPowers
public import Preliminaries.MoreOnAlgebra.Homotopy

/-!
# A finite type algebra over a field has a dualizing complex

## Main results

* `DCAG.Algebraization.exists_isDualizingComplex_of_finiteType_field`

## References

* [Stacks Project, Tag 0A7K](https://stacks.math.columbia.edu/tag/0A7K)
-/

@[expose] public noncomputable section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace DCAG.Algebraization

/-- A finite type algebra over a field has a dualizing complex. -/
theorem exists_isDualizingComplex_of_finiteType_field (k : Type u) [Field k]
    (A : Type u) [CommRing A] [IsNoetherianRing A] [Algebra k A] [Algebra.FiniteType k A] :
    ∃ K : DerivedCategory (ModuleCat.{u} A), Dualizing.IsDualizingComplex K := by
  obtain ⟨K, hK⟩ := Dualizing.exists_isDualizingComplex k
  obtain ⟨_hA, L, hL⟩ := Dualizing.exists_isDualizingComplex_of_isEssentiallyOfFiniteType
    (Dualizing.isEssentiallyOfFiniteType_of_finiteType (A := k) (C := A) inferInstance) K hK
  exact ⟨L, hL⟩

end DCAG.Algebraization
