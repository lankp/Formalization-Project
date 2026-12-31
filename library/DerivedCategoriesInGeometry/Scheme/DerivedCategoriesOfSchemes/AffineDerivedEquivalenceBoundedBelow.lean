/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/AffineDerivedEquivalenceBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Bounded below complexes with quasi-coherent cohomology on an affine scheme

Let `R` be a commutative ring. An object `M` of `D(R)` is bounded below if and only if the
associated object of `D(𝒪_{Spec R})` is. So every object of `D⁺_QCoh(𝒪_{Spec R})` comes from a
bounded below object of `D(R)`.

## Main results

* `AlgebraicGeometry.StandardModel.isZero_homology_mapDerivedCategory_obj_iff`
* `AlgebraicGeometry.StandardModel.isBoundedBelow_mapDerivedCategory_obj_iff`
* `AlgebraicGeometry.StandardModel.exists_isBoundedBelow_iso_mapDerivedCategory`

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 08DQ](https://stacks.math.columbia.edu/tag/08DQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.StandardModel

variable (R : CommRingCat.{u})

/-- The cohomology sheaf in degree `n` of the object associated with `M` is zero if and only if
`Hⁿ(M) = 0`. -/
theorem isZero_homology_mapDerivedCategory_obj_iff (M : DerivedCategory (ModuleCat.{u} R))
    (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor (Spec R).Modules n).obj
        ((tilde.functor R).mapDerivedCategory.obj M)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} R) n).obj M) :=
  (((tilde.functor R).mapDerivedCategoryHomologyIso n).app M).isZero_iff.trans
    ⟨IsZero.of_full_of_faithful_of_isZero (tilde.functor R) _, (tilde.functor R).map_isZero⟩

/-- The object of `D(𝒪_{Spec R})` associated with `M` is bounded below if and only if `M` is. -/
theorem isBoundedBelow_mapDerivedCategory_obj_iff (M : DerivedCategory (ModuleCat.{u} R)) :
    DerivedCategoryB.IsBoundedBelow ((tilde.functor R).mapDerivedCategory.obj M) ↔
      DerivedCategoryB.IsBoundedBelow M := by
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, fun i hi ↦ (isZero_homology_mapDerivedCategory_obj_iff R M i).1 (hn i hi)⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, fun i hi ↦ (isZero_homology_mapDerivedCategory_obj_iff R M i).2 (hn i hi)⟩

/-- Every object of `D⁺_QCoh(𝒪_{Spec R})` is associated with a bounded below object of `D(R)`. -/
theorem exists_isBoundedBelow_iso_mapDerivedCategory (E : DerivedCategory (Spec R).Modules)
    (hE : DerivedCategoryB.derivedCategoryBPlus (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf) E) :
    ∃ L : DerivedCategory (ModuleCat.{u} R), DerivedCategoryB.IsBoundedBelow L ∧
      Nonempty ((tilde.functor R).mapDerivedCategory.obj L ≅ E) := by
  obtain ⟨L, ⟨e⟩⟩ := AlgebraicGeometry.exists_iso_tilde_mapDerivedCategory R E hE.2
  exact ⟨L, (isBoundedBelow_mapDerivedCategory_obj_iff R L).1
    (DerivedCategoryB.isBoundedBelow_of_iso e.symm hE.1), ⟨e⟩⟩

end AlgebraicGeometry.StandardModel

end
