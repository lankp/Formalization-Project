/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NormalizationInConstruction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representability
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ZariskiMainTheoremQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationQuasiFiniteLocus
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiGluingCover
public import SchemeTheory.MorphismsOfSchemes.Normalization.FunctorialComposition
public import SchemeTheory.MorphismsOfSchemes.Normalization.RelativeSmoothBaseChange
public import SchemeTheory.MorphismsOfSchemes.Normalization.Size

/-!
# Constructing the normalization of an algebraic space in another over a representable base

For a morphism `f : X ⟶ Y` of algebraic spaces, `AlgebraicGeometry.Space.NormalizationInData` is
the normalization of `Y` in `X` as data: a factorization `X ⟶ Y' ⟶ Y` of `f` whose base change
along every étale scheme chart of `Y` is the relative normalization of that chart. This file
constructs such data whenever `Y` is representable, and shows that it is unique up to a unique
compatible isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.NormalizationInData.ofRepresentable` is the normalization of the
  algebraic space represented by an object `Y₀` of the big fppf site in the one represented by
  an object `X₀`, for a quasi-compact quasi-separated morphism `f₀ : X₀ ⟶ Y₀` of the site.
* `AlgebraicGeometry.Space.NormalizationInData.ofRepresentableTarget` is the normalization of an
  arbitrary algebraic space `X` in a representable one, for a quasi-finite separated morphism.

## Main results

* `AlgebraicGeometry.Space.contains_normalization`: the big fppf site contains the relative
  normalization of a quasi-compact quasi-separated morphism of its objects.

## References

* [Stacks Project, Tag 0ABP](https://stacks.math.columbia.edu/tag/0ABP)
* [Stacks Project, Tag 0ABS](https://stacks.math.columbia.edu/tag/0ABS)
* [Stacks Project, Tag 0822](https://stacks.math.columbia.edu/tag/0822)
* [Stacks Project, Tag 035E](https://stacks.math.columbia.edu/tag/035E)
* [Stacks Project, Tag 03GV](https://stacks.math.columbia.edu/tag/03GV)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site is deep
/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
private instance hasPullbacks_presheaf_NormalizationInConstruction :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

set_option synthInstance.maxHeartbeats 400000 in
-- instance search for limits of presheaves on the big fppf site is deep
/-- Discrete limits of presheaves on the big fppf site (instance search times out without this
shortcut). -/
private instance (priority := high)
    hasLimitsOfShape_discrete_presheaf_NormalizationInConstruction
    (J : Type) : HasLimitsOfShape (Discrete J) ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  inferInstance

private instance (priority := high) hasPullback_presheaf_NormalizationInConstruction
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- **The site contains the relative normalization of a quasi-compact quasi-separated morphism
of its objects.** -/
theorem contains_normalization (X₀ Y₀ : BigFppfOver B S hS) (f₀ : X₀ ⟶ Y₀)
    [QuasiCompact ((BigFppfOver.toScheme B S hS).map f₀)]
    [QuasiSeparated ((BigFppfOver.toScheme B S hS).map f₀)] :
    B.Contains ((BigFppfOver.toScheme B S hS).map f₀).normalization :=
  (Scheme.Hom.size_normalization_le ((BigFppfOver.toScheme B S hS).map f₀)).trans_lt
    (max_lt X₀.left.property Y₀.left.property)

/-- In a cartesian square whose lower horizontal is the identity, the upper horizontal is an
isomorphism. -/
theorem isIso_fst_of_isPullback_id
    {P X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Y}
    (h : IsPullback fst snd f (𝟙 Y)) : IsIso fst := by
  obtain ⟨c, hcf, hcs⟩ : ∃ c : X ⟶ P, c ≫ fst = 𝟙 X ∧ c ≫ snd = f :=
    ⟨h.lift (𝟙 X) f (by simp), h.lift_fst _ _ _, h.lift_snd _ _ _⟩
  refine ⟨c, h.hom_ext ?_ ?_, hcf⟩
  · rw [Category.assoc, hcf, Category.comp_id, Category.id_comp]
  · rw [Category.assoc, hcs, Category.id_comp]
    simpa using h.w

end AlgebraicGeometry.Space

end
