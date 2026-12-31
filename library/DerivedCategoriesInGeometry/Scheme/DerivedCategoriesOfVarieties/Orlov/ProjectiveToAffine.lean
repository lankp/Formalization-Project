/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/Orlov/TwistOfFixing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedLocallyFreeComplexes.Defs
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.MoreOnMorphisms.Morphisms.Projective.ProjectiveOverAmpleBase
public import SchemeTheory.MorphismsOfSchemes.HProjective.AmpleBase

/-!
# Projective morphisms to an affine scheme

## Main results

* `AlgebraicGeometry.IsProjective.isProper_and_exists_isAmple_of_isAffine`: a projective morphism
  to an affine scheme is proper and its source has an ample invertible module.

## References

* [Stacks Project, Tag 0G26](https://stacks.math.columbia.edu/tag/0G26)
* [Stacks Project, Tag 0GX0](https://stacks.math.columbia.edu/tag/0GX0)
* [Stacks Project, Tag 0G27](https://stacks.math.columbia.edu/tag/0G27)
* [Stacks Project, Tag 0G05](https://stacks.math.columbia.edu/tag/0G05)
* [Stacks Project, Tag 0G06](https://stacks.math.columbia.edu/tag/0G06)
* [Stacks Project, Tag 0FYN](https://stacks.math.columbia.edu/tag/0FYN)
* [Stacks Project, Section 0G07](https://stacks.math.columbia.edu/tag/0G07)
* [Stacks Project, Tag 0G0B](https://stacks.math.columbia.edu/tag/0G0B)
* [Stacks Project, Tag 0G0D](https://stacks.math.columbia.edu/tag/0G0D)
* [Stacks Project, Tag 0G0C](https://stacks.math.columbia.edu/tag/0G0C)
* [Stacks Project, Tag 0G01](https://stacks.math.columbia.edu/tag/0G01)
* [Stacks Project, Tag 0FZV](https://stacks.math.columbia.edu/tag/0FZV)
* [Stacks Project, Tag 0FZZ](https://stacks.math.columbia.edu/tag/0FZZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.PerfectComplexes
open DCAG.Perfect.BoundedLocallyFreeComplexes (PerfectDerivedCategory)
open CategoryTheory.MonoidalCategory

universe u

namespace DCAG.AlgebraicGeometry.DerivedVarieties.Orlov

attribute [local instance 100000] HasDerivedCategory.standard

-- Two abelian structures on `Coh(𝒪_X)` are in scope; `D^b_Coh` and the sibling relation are
-- stated with the one of `AlgebraicGeometry.CoherentAbelian`, so it is the one selected here.
attribute [local instance 100000] CoherentAbelian.coherentModulesAbelian

/-- A projective morphism to an affine scheme is proper, and its source carries an ample invertible
module ([Stacks, Tag 0B45], (1) ⟹ (5), at an affine base). -/
@[ega "III 7.7.9", sga "6 VII 3.3" "special case", sga "6 VIII 3.1" "special case"]
theorem _root_.AlgebraicGeometry.IsProjective.isProper_and_exists_isAmple_of_isAffine
    {X S : Scheme.{u}} [IsAffine S] {f : X ⟶ S} (hf : AlgebraicGeometry.IsProjective f) :
    IsProper f ∧
      ∃ (L : X.Modules) (hL : DCAG.Ample.IsInvertibleModule X L),
        letI : DCAG.Ample.IsInvertibleModule X L := hL
        DCAG.Ample.IsAmple X L :=
  ((isProjective_tfae_seven_of_exists_isAmple f
    (DCAG.HProjective.exists_isAmple_of_isAffine S)).out 1 5).mp hf

end DCAG.AlgebraicGeometry.DerivedVarieties.Orlov
