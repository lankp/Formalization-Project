/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/SiteConventionAlgebraicLimit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleAtlasCriterion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings

/-!
# Limits of quasi-compact algebraic spaces

A cofiltered limit of quasi-compact algebraic spaces with affine transition morphisms is an
algebraic space if the limits of its affine charts lie in the site.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_limit_of_siteContainsBaseChangeLimits`

## References

* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 0BGQ](https://stacks.math.columbia.edu/tag/0BGQ)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Let `D` be a cofiltered inverse system of quasi-compact algebraic spaces with affine transition
morphisms, such that the limits of its affine charts lie in the site.  Then `lim D` is an algebraic
space. -/
theorem isAlgebraicSpace_limit_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i)) :
    IsAlgebraicSpace B S hS (limit D) := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨U₀, p₀, hU₀, hs₀, he₀⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS (D.obj i) (hD i)).mp
      (hQc i)
  obtain ⟨U, p, q, hp⟩ :=
    isAffineHom_limitπ_of_siteContainsBaseChangeLimits B S hS D hconv hAffine i ⟨U₀, hU₀⟩ p₀
  have key (W : MorphismProperty Scheme.{u}) [W.IsStableUnderBaseChange]
      (h : (W.inverseImage (BigFppfOver.toScheme B S hS)).presheaf p₀) :
      (W.inverseImage (BigFppfOver.toScheme B S hS)).presheaf p :=
    have := (W.inverseImage (BigFppfOver.toScheme B S hS)).relative_isStableUnderBaseChange
      (F := yoneda)
    MorphismProperty.of_isPullback hp.flip h
  exact isAlgebraicSpace_of_surjective_etale_atlas B S hS
    (isSheaf_limit B S hS D fun i ↦ (hD i).isSheaf) U.obj p
    (key _ hs₀) (key _ ((isEtale_iff_presheaf_of_yoneda B S hS p₀).mp he₀))

end AlgebraicGeometry.Space
