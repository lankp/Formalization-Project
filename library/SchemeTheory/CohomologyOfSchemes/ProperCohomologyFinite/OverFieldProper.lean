/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperCohomologyFinite/OverFieldProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.KoszulSymmetric
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.Basic

/-!
# Cohomology of coherent modules on a proper scheme over a field

## Main results

* `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isProper`: the cohomology of a
  coherent module on a proper scheme over a field is finite-dimensional.

## References

* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.AffineBase

universe u

namespace AlgebraicGeometry

/-- Let `X` be a proper scheme over a field `k` and `F` a coherent `𝒪_X`-module.  Then `Hⁿ(X, F)` is
a finite-dimensional `k`-vector space. -/
theorem finiteDimensional_cohomologyOverField_of_isProper (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] (F : X.Modules) [F.IsCoherent]
    (n : ℕ) : FiniteDimensional k (cohomologyOverField k f F n) := by
  rw [cohomologyOverField_eq_restrictScalars_appTop k f F n]
  have hA := ProperCoherenceWitness.moduleFinite_cohomology f F n
  exact DCAG.AlgebraicGeometry.ProperCohomologyFinite.moduleFinite_compHom_of_surjective
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
    (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of k)).inv).2
    ((ModuleCat.restrictScalars f.appTop.hom).obj
      (((moduleGlobalSections X).rightDerived n).obj F))

/-- Let `X` be a proper scheme over a field `k`.  Then `Hⁿ(X, G)` is a finite-dimensional `k`-vector
space for every coherent `G` and every `n`. -/
theorem forall_finiteDimensional_cohomologyOverField_of_isProper (k : Type u) [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f] :
    ∀ G : X.Modules, _root_.SheafOfModules.IsCoherent G →
      ∀ n : ℕ, FiniteDimensional k (cohomologyOverField k f G n) := fun G hG n =>
  have := hG
  finiteDimensional_cohomologyOverField_of_isProper k f G n

end AlgebraicGeometry

end
