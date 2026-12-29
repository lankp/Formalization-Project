/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ProperClosedSubspaceStage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.HProjective.Basic
public import SchemeTheory.LimitsOfSchemes.Descent.Finiteness.ClosedImmersionLimit
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.LimitsOfSchemes.EventualFiniteness.Basic
public import SchemeTheory.LimitsOfSchemes.LimitUniverse.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import SchemeTheory.MorphismsOfSchemes.Proper.Projective
public import SchemeTheory.MorphismsOfSchemes.QuasiProjective.SeparatedFiniteType
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperFlatBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Induction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ClosedSubspaceApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ProperCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints

/-!
# A late member of a directed family of closed subspaces is proper

Let `g : X ⟶ Y` be a separated morphism of finite type of algebraic spaces over `S`, with `Y`
quasi-compact, and let `(Z_i)` be a directed decreasing family of closed subspaces of `X` whose
intersection is contained in a closed subspace `C ⊆ Z_i` which is proper over `Y`. Then `Z_i` is
proper over `Y` for every sufficiently large `i`.

This is the claim in the proof of **Stacks 0A0W** ("we claim that for all `i` large enough the
morphism `X_i ⟶ Y` is proper"), and the proof is the source's.

* Properness is checked after base change along one surjective étale morphism from an affine
  scheme (Stacks 083R), so `Y` may be taken affine.
* Over an affine `Y`, Chow's lemma (Stacks 089J) gives a proper surjective `π : X'' ⟶ X` from a
  scheme `X''` with an immersion `X'' ⟶ ℙⁿ_Y`. The inverse images `π⁻¹(Z_i)` are the closed
  subschemes of `X''` cut out by the chart ideals `K_i` of the `Z_i` along `π`, and `π⁻¹(C)` is
  cut out by `⨆ K_i`, because the `Z_i` intersect inside `C`.
* `π⁻¹(C)` is proper over `Y` (Stacks 04XY), hence a closed subscheme of `ℙⁿ_Y` (Stacks 04NX and
  04CD), so `π⁻¹(Z_i)` is a closed subscheme of `ℙⁿ_Y` for `i` large (the scheme case of Stacks
  0A0T, `AlgebraicGeometry.exists_forall_ge_isClosedImmersion_subschemeι_comp`, which is Tag
  0A0N), hence proper over `Y`; and `Z_i` is the image of `π⁻¹(Z_i)` under `π`, so it is proper
  over `Y` (Stacks 08AJ).

The source applies the algebraic-space Lemma 0A0T to the `π⁻¹(Z_i)`. They are closed
subschemes of the scheme `X''`, so its scheme case Tag 0A0N is what is used here; Stacks 07SR,
which the space case needs, does not enter.

## References

* [Stacks Project, Tag 0A0W](https://stacks.math.columbia.edu/tag/0A0W)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
* [Stacks Project, Tag 083R](https://stacks.math.columbia.edu/tag/083R)
* [Stacks Project, Tag 08AJ](https://stacks.math.columbia.edu/tag/08AJ)
* [Stacks Project, Tag 0A0N](https://stacks.math.columbia.edu/tag/0A0N)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Transport of properties along cartesian squares of presheaves -/

/-- A cartesian square of presheaves whose four vertices are algebraic spaces is cartesian in the
category of algebraic spaces. -/
theorem isPullback_algebraicSpaces_homMk
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (sq : IsPullback g' f' f g) :
    IsPullback (ObjectProperty.homMk g' : (⟨X', hX'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩)
      (ObjectProperty.homMk f' : (⟨X', hX'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y', hY'⟩)
      (ObjectProperty.homMk f : (⟨X, hX⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩)
      (ObjectProperty.homMk g : (⟨Y', hY'⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩) :=
  IsPullback.of_map (ObjectProperty.ι _) (ObjectProperty.hom_ext _ sq.w) sq

/-- In a cartesian square of algebraic spaces the base change of a morphism of finite type is of
finite type (Stacks 03XH), for a square of presheaves. -/
theorem isFiniteType_of_isPullback_of_isAlgebraicSpace
    {X' X Y' Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {g' : X' ⟶ X} {f' : X' ⟶ Y'} {f : X ⟶ Y} {g : Y' ⟶ Y}
    (hX' : IsAlgebraicSpace B S hS X') (hX : IsAlgebraicSpace B S hS X)
    (hY' : IsAlgebraicSpace B S hS Y') (hY : IsAlgebraicSpace B S hS Y)
    (sq : IsPullback g' f' f g) (hf : IsFiniteType B S hS f) :
    IsFiniteType B S hS f' :=
  (isFiniteType_isStableUnderBaseChange B S hS).of_isPullback
    (isPullback_algebraicSpaces_homMk B S hS hX' hX hY' hY sq) hf

end AlgebraicGeometry.Space

end
