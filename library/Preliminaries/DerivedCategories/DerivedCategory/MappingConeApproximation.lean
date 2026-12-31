/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MappingConeApproximation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation

/-!
# The mapping cone of a morphism that is an isomorphism on cohomology in high degrees

## Main results

* `CochainComplex.isZero_homology_mappingCone_of_approximation`: let `α` be a morphism of complexes
  in an abelian category such that `Hⁱ(α)` is an isomorphism for `i > m` and an epimorphism for
  `i = m`. Then the mapping cone of `α` has no cohomology in degrees `≥ m`.

## References

* [Stacks Project, Tag 0FPV](https://stacks.math.columbia.edu/tag/0FPV)
* [Stacks Project, Tag 05TC](https://stacks.math.columbia.edu/tag/05TC)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w v u

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A]
  {K L : CochainComplex A ℤ} (α : K ⟶ L)

/-- Let `α` be a morphism of complexes such that `Hⁱ(α)` is an isomorphism for `i > m` and an
epimorphism for `i = m`. Then the mapping cone of `α` has no cohomology in degrees `≥ m`. -/
theorem isZero_homology_mappingCone_of_approximation (m : ℤ)
    (hiso : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hepi : Epi (HomologicalComplex.homologyMap α m)) (i : ℤ) (hi : m ≤ i) :
    IsZero ((mappingCone α).homology i) := by
  have hLE : (DerivedCategory.Q.obj (mappingCone α)).IsLE (m - 1) :=
    DerivedCategory.triangle_obj₃_isLE_of_approximation _
      (DerivedCategory.mappingCone_triangle_distinguished α) m
      (fun j hj ↦ (NatIso.isIso_map_iff (DerivedCategory.homologyFunctorFactors A j) α).mpr
        (hiso j hj))
      (((MorphismProperty.epimorphisms A).arrow_mk_iso_iff
        (Arrow.isoOfNatIso (DerivedCategory.homologyFunctorFactors A m) (Arrow.mk α))).2 hepi)
  have := hLE
  exact (DerivedCategory.isZero_of_isLE _ (m - 1) i (by lia)).of_iso
    ((DerivedCategory.homologyFunctorFactors A i).app (mappingCone α)).symm

end CochainComplex

end
