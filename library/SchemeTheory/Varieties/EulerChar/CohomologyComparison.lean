/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/EulerChar/CohomologyComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; proofs,
docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.Order.CompletePartialOrder
public import Preliminaries.CohomologyOfSheaves.Locality.CohomologyVanishesLocally
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.SectionsOverAnOpen
public import SchemeTheory.Varieties.EulerChar.Cohomology

/-!
# Vanishing of cohomology over a field and of cohomology groups

The cohomology of a sheaf of modules on a scheme over a field `k` is defined as a `k`-vector space
(`AlgebraicGeometry.cohomologyOverField`) and as an abelian group (`Hgroup`). One vanishes exactly
when the other does.

## Main results

* `AlgebraicGeometry.isZero_cohomologyOverField_iff_isZero_hgroup`: the `k`-vector space
  `Hⁱ(X, ℱ)` is zero if and only if the abelian group `Hⁱ(X, ℱ)` is zero.

## References

* [Stacks Project, Tag 01F1](https://stacks.math.columbia.edu/tag/01F1)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace

namespace AlgebraicGeometry

universe u

/-- For a sheaf of modules `ℱ` on a scheme `X` over a field `k`, the `k`-vector space `Hⁱ(X, ℱ)` is
zero if and only if the abelian group `Hⁱ(X, ℱ)` is zero. -/
theorem isZero_cohomologyOverField_iff_isZero_hgroup (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (F : X.Modules) (i : ℕ) :
    IsZero (cohomologyOverField k f F i) ↔ IsZero (Hgroup X.ringCatSheaf ⊤ i F) :=
  ⟨fun h ↦
    have hs : Subsingleton
        (((SheafOfModules.evaluation X.ringCatSheaf (op (⊤ : X.Opens))).rightDerived i).obj F) :=
      ModuleCat.subsingleton_of_isZero (M := cohomologyOverField k f F i) h
    ((forget₂ (ModuleCat.{u} (X.ringCatSheaf.obj.obj (op (⊤ : X.Opens))))
        AddCommGrpCat.{u}).map_isZero (ModuleCat.isZero_iff_subsingleton.mpr hs)).of_iso
      ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
        X.ringCatSheaf ⊤ i).app F).symm,
  fun h ↦
    (ModuleCat.restrictScalars _).map_isZero
      (ModuleCat.isZero_iff_subsingleton.mpr (AddCommGrpCat.subsingleton_of_isZero
        (h.of_iso ((DCAG.Cohomology.ModuleComparison.rightDerivedEvaluationForgetIso
          X.ringCatSheaf ⊤ i).app F))))⟩

end AlgebraicGeometry

end
