/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/HomComplexIntoASingleComplex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.InternalHomTermwiseSplit
public import Preliminaries.Categories.Limits.CoproductSingleSupport
import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex into a complex concentrated in one degree

Let `(C, O)` be a ringed site, let `E` be a bounded complex of `O`-modules and let `M` be an
`O`-module placed in a single degree. This file collapses the degree-`n` term of the internal
Hom complex `SheafHom(E, M[-b])` of Stacks 0A8Z to a single internal Hom sheaf.

## Main results

  `SheafHom(E, M[r - n])^n = SheafHom(E^{-r}, M)`.

* `AlgebraicGeometry.RingedSite.homStructureSheafDegreeIso`: the same for the structure sheaf
  in degree zero, `SheafHom(E, O[0])^n = SheafHom(E^{-n}, O)`.
* `AlgebraicGeometry.RingedSite.isZero_homStructureSheafDegree` and
  `AlgebraicGeometry.RingedSite.sheafHomComplex_structureSheaf_bounded`: the term vanishes where
  `E^{-n}` does, and `SheafHom(E, O[0])` is bounded when `E` is.

## References

* [Stacks Project, Tag 08JH](https://stacks.math.columbia.edu/tag/08JH)
* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **Stacks 08JH into the structure sheaf.** The degree-`n` term of the internal Hom complex
`SheafHom(E, O[0])` of a bounded complex `E` is the dual `SheafHom(E^{-n}, O)` of its
degree-`(-n)` term. -/
def homStructureSheafDegreeIso
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite) (n : ℤ) :
    (sheafHomComplex X E (structureSheafComplex X)).obj.X n ≅
      internalHomSheaf X (E.X (-n))
        (SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) :=
  (strictlyPerfectHomDegreeIso X E (structureSheafComplex X) hE n).trans
    ((coprodIsoOfSingleSupport
        (fun q : ℤ => internalHomSheaf X (E.X (-q)) ((structureSheafComplex X).X (n - q))) n
        (fun q hq => internalHomSheaf_isZero_of_isZero_target X
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ (n - q)
            (by omega)))).trans
      (eqToIso (by rw [sub_self]; rfl)))

/-- The degree-`n` term of `SheafHom(E, O[0])` vanishes where `E^{-n}` does. -/
theorem isZero_homStructureSheafDegree
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite) (n : ℤ) (h : IsZero (E.X (-n))) :
    IsZero ((sheafHomComplex X E (structureSheafComplex X)).obj.X n) :=
  IsZero.of_iso (internalHomSheaf_isZero_of_isZero X h) (homStructureSheafDegreeIso X E hE n)

/-- The internal Hom complex `SheafHom(E, O[0])` is bounded when `E` is. -/
theorem sheafHomComplex_structureSheaf_bounded
    (E : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ℤ)
    (hE : {i : ℤ | ¬ IsZero (E.X i)}.Finite) :
    {i : ℤ | ¬ IsZero ((sheafHomComplex X E (structureSheafComplex X)).obj.X i)}.Finite :=
  (hE.image (fun i : ℤ => -i)).subset fun n hn =>
    ⟨-n, fun h => hn (isZero_homStructureSheafDegree X E hE n h), neg_neg n⟩

end AlgebraicGeometry.RingedSite

end
