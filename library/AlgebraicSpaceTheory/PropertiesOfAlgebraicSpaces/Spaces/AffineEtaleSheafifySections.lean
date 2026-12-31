/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineEtaleSheafifySections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections

/-!
# Sheafification on the small étale site at an affine chart

Let `F` be an algebraic space over `S` and let `P` be a presheaf of commutative rings on its small
étale site.  The affine étale charts of `F` form a dense subsite (Stacks 04JS).  If the restriction
of `P` to them is a sheaf, then `P ⟶ P^#` is an isomorphism over every affine chart.

## Main results

* `AlgebraicGeometry.Space.isIso_toSheafify_app_of_isAffine`: the isomorphism.

## References

* [Stacks Project, Tag 04JS](https://stacks.math.columbia.edu/tag/04JS)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Let `P` be a presheaf of rings on the small étale site of `F` whose restriction to the affine
étale charts is a sheaf. Then sheafification does not change the sections of `P` over an affine
chart. -/
theorem isIso_toSheafify_app_of_isAffine (hF : IsAlgebraicSpace B S hS F)
    (P : (SmallEtale B S hS F)ᵒᵖ ⥤ CommRingCat.{u})
    (hP : Presheaf.IsSheaf (AffineEtale.topology B S hS F)
      ((AffineEtale.inclusion B S hS F).op ⋙ P))
    (U : SmallEtale B S hS F) (hU : IsAffine (chartScheme U)) :
    IsIso ((toSheafify (SmallEtale.topology B S hS F) P).app (op U)) := by
  obtain ⟨_, _⟩ := AffineEtale.inclusion_isSpecialCocontinuous B S hS F hF
  exact Presheaf.isIso_toSheafify_app_of_isDenseSubsite (AffineEtale.topology B S hS F) _
    (AffineEtale.inclusion B S hS F) P hP ⟨U, hU⟩

end AlgebraicGeometry.Space
