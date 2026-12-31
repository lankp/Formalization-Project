/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexIntoASingleComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; docstrings.
-/
module

public import Preliminaries.Categories.Limits.CoproductSingleSupport
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexTerms
public import Preliminaries.CohomologyOnSites.InternalHom.TermwiseSplitShortExact
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# The dual of a bounded complex

Let `(C, O)` be a ringed site and `E` a bounded complex of `O`-modules. The terms of
`SheafHom(E, O)` are the duals `SheafHom(E^{-n}, O)`, and this complex is bounded.

## Main results

* `AlgebraicGeometry.RingedSite.homStructureSheafDegreeIso`
* `AlgebraicGeometry.RingedSite.sheafHomComplex_structureSheaf_bounded`

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- For a bounded complex `E` the term `SheafHom(E, O)^n` is the dual `SheafHom(E^{-n}, O)`. -/
def homStructureSheafDegreeIso
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite) (n : ℤ) :
    (sheafHomComplex X E (structureSheafComplex X)).obj.X n ≅
      internalHomSheaf X (E.X (-n))
        (SheafOfModules.unit (ringSheaf X.O)) :=
  (strictlyPerfectHomDegreeIso X E (structureSheafComplex X) hE n).trans
    ((coprodIsoOfSingleSupport
        (fun q : ℤ ↦ internalHomSheaf X (E.X (-q)) ((structureSheafComplex X).X (n - q))) n
        (fun q hq ↦ internalHomSheaf_isZero_of_isZero_target X
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (n - q)
            (by lia)))).trans
      (eqToIso (by rw [sub_self]; rfl)))

/-- If `E^{-n} = 0`, then `SheafHom(E, O)^n = 0`. -/
theorem isZero_homStructureSheafDegree
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite) (n : ℤ) (h : IsZero (E.X (-n))) :
    IsZero ((sheafHomComplex X E (structureSheafComplex X)).obj.X n) :=
  IsZero.of_iso (internalHomSheaf_isZero_of_isZero X h) (homStructureSheafDegreeIso X E hE n)

/-- If `E` is bounded, then so is `SheafHom(E, O)`. -/
theorem sheafHomComplex_structureSheaf_bounded
    (E : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite) :
    {i : ℤ | ¬ IsZero ((sheafHomComplex X E (structureSheafComplex X)).obj.X i)}.Finite :=
  (hE.image (fun i : ℤ ↦ -i)).subset fun n hn ↦
    ⟨-n, fun h ↦ hn (isZero_homStructureSheafDegree X E hE n h), neg_neg n⟩

end AlgebraicGeometry.RingedSite

end
