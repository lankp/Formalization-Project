/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FPAlgebraSheaf/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ConstructionsOfSchemes.RelativeSpec.QuasicoherentSquare
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidBaseChange

/-!
# Sections of a quasi-coherent algebra over a basic open

For a quasi-coherent algebra `A` and an affine open `U`, the sections over `D(f)` are the
localization of `A(U)` away from the image of `f`.

## Main results

* `isLocalization_away_sections`: for a quasi-coherent algebra, the sections over a basic open
  `D(f)` of an affine open `U` are the localization of the sections over `U` away from the image of
  `f`.

## References

* [Stacks Project, Tag 05JS](https://stacks.math.columbia.edu/tag/05JS)
* [Stacks Project, Tag 01LN](https://stacks.math.columbia.edu/tag/01LN)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open DCAG.RelativeSpec DCAG.AlgebraicGeometry.QuasicoherentBaseChange

universe u

namespace DCAG.FPAlgebraSheaf

variable {X : Scheme.{u}}

/-- For a quasi-coherent algebra, the sections over a basic open `D(f)` of an affine open `U` are
the localization of the sections over `U` away from the image of `f` [Stacks, Tag 01LN]. -/
theorem isLocalization_away_sections (A : AlgebraSheaf X) [A.IsQuasicoherent] {U : X.Opens}
    (hU : IsAffineOpen U) (f : Γ(X, U)) :
    letI := AlgebraSheaf.algebraRestrict A (X.basicOpen_le f)
    IsLocalization.Away ((A.hom.hom.app (op U)).hom f)
      (AlgebraSheaf.sections A (X.basicOpen f)) := by
  let _ := AlgebraSheaf.algebraSections A U
  let _ := AlgebraSheaf.algebraSections A (X.basicOpen f)
  let _ := AlgebraSheaf.algebraRestrict A (X.basicOpen_le f)
  let _ := AlgebraSheaf.algebraSectionsOfLE A (X.basicOpen_le f)
  let _ := AlgebraSheaf.isScalarTower_restrict A (X.basicOpen_le f)
  let _ := AlgebraSheaf.isScalarTower_sections A (X.basicOpen_le f)
  let _ := hU.isLocalization_basicOpen f
  have h : IsLocalization
      (Algebra.algebraMapSubmonoid (AlgebraSheaf.sections A U) (Submonoid.powers f))
      (AlgebraSheaf.sections A (X.basicOpen f)) :=
    (Algebra.isLocalization_iff_isPushout (Submonoid.powers f) Γ(X, X.basicOpen f)).mpr
      (AlgebraSheaf.isPushout_sections A (hU.basicOpen f) hU (X.basicOpen_le f)).symm
  rwa [Algebra.algebraMapSubmonoid_powers] at h

end DCAG.FPAlgebraSheaf
