/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Slice/RestrictionBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality

/-!
# Restriction to a slice preserves lower bounds for the cohomology

Let `(C, O)` be a ringed site, `U` an object of `C` and `E` a complex of `O`-modules without
cohomology in degrees `< b`. Then the restriction `E|_U` has no cohomology in degrees `< b`.

## Main results

* `AlgebraicGeometry.RingedSite.isGE_Q_obj_restrictComplex`: this statement, in the derived
  categories.

## References

* [Stacks Project, Tag 04IX](https://stacks.math.columbia.edu/tag/04IX)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [∀ V : X.C, HasSheafify (X.J.over V) AddCommGrpCat.{u}]
  [∀ V : X.C, (X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- If the complex `E` of `O`-modules has no cohomology in degrees `< b`, then neither has its
restriction `E|_U`. -/
theorem isGE_Q_obj_restrictComplex (U : X.C)
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ) (b : ℤ)
    (h : (DerivedCategory.Q.obj E).IsGE b) :
    (DerivedCategory.Q.obj (restrictComplex X E U)).IsGE b := by
  have := DCAG.SheafOfModules.preservesHomology_overFunctor
    (R := DCAG.SheafOfModules.Tensor.ringSheaf X.O) U
  rw [DerivedCategory.isGE_iff] at h ⊢
  intro i hi
  exact ((SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U).map_isZero
    ((h i hi).of_iso ((DerivedCategory.homologyFunctorFactors _ i).app E).symm)).of_iso
    (((DerivedCategory.homologyFunctorFactors _ i).app (restrictComplex X E U)).trans
      ((E.sc i).mapHomologyIso
        (SheafOfModules.overFunctor.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) U)))

end AlgebraicGeometry.RingedSite

end
