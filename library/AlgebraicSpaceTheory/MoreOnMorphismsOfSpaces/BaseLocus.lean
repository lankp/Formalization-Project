/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/Gorenstein/BaseLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Invariance
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Locus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence

/-!
# The Gorenstein locus in the base of a morphism of algebraic spaces

For a morphism `f : X ⟶ Y` of algebraic spaces over a scheme `S`, the points of `Y` all of whose
preimages in `X` are Gorenstein points of `f` (Tag 0E14) form the locus in the base over which
`f` is Gorenstein. The morphism is Gorenstein exactly when this locus is all of `Y`, and the
complement of the locus is the image of the set of non-Gorenstein points of `X`.

When `f` is flat and locally of finite presentation, the Gorenstein locus of the source is open
and its formation commutes with arbitrary base change (Tag 0E19). Consequently the locus in the
base is open as soon as `f` is closed on points (for instance when `f` is proper), and its
formation commutes with arbitrary base change as well.

## Main results

* `AlgebraicGeometry.Space.setOf_isGorensteinAt_of_isPullback`: the Gorenstein locus of the
  source along an arbitrary cartesian square.
* `AlgebraicGeometry.Space.isGorenstein_of_isPullback`: a base change of a Gorenstein flat
  morphism locally of finite presentation is Gorenstein.

## Implementation notes

As in the source's proof of Tag 0E1M, openness is openness of the Gorenstein locus of the source
(`AlgebraicGeometry.Space.isOpen_setOf_isGorensteinAt`) pushed through the complement identity by
a closed map, and compatibility with base change is the same identity read along a cartesian
square: the preimage of an image is the image of the preimage
(`AlgebraicGeometry.Space.exists_points_of_isPullback`), and the preimage of the Gorenstein locus
is the Gorenstein locus of the base change
(`AlgebraicGeometry.Space.isGorensteinAt_pullback_locus`).

## References

* [Stacks Project, Tag 0E14](https://stacks.math.columbia.edu/tag/0E14)
* [Stacks Project, Tag 0E19](https://stacks.math.columbia.edu/tag/0E19)
* [Stacks Project, Tag 0E1M](https://stacks.math.columbia.edu/tag/0E1M)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Pullbacks of presheaves on `BigFppfOver B S hS`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_GorensteinBaseLocus :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_GorensteinBaseLocus
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_GorensteinBaseLocus B S hS).has_limit _

/-- **Tag 0E19 along an arbitrary cartesian square.** For a flat morphism `f : X ⟶ Y` of
algebraic spaces over `S` which is locally of finite presentation and any cartesian square over
it, the Gorenstein locus of the second projection is the inverse image of the Gorenstein locus
of `f` under the first projection. -/
theorem setOf_isGorensteinAt_of_isPullback {X Y Y' : AlgebraicSpaces B S hS}
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : W ⟶ X.1} {q : W ⟶ Y'.1} (f : X ⟶ Y)
    (g : Y' ⟶ Y) (sq : IsPullback p q f.hom g.hom) (hf_flat : IsFlat B S hS f.hom)
    (hf_lfp : IsLocallyOfFinitePresentation B S hS f.hom) :
    {w : points B S hS W | IsGorensteinAt B S hS q w} =
      pointsMap B S hS W p ⁻¹' {x : points B S hS X.1 | IsGorensteinAt B S hS f.hom x} := by
  have hcomm : sq.isoPullback.hom ≫ pullback.snd f.hom g.hom = q ≫ (Iso.refl Y'.1).hom := by
    rw [sq.isoPullback_hom_snd, Iso.refl_hom, Category.comp_id]
  ext w
  rw [Set.mem_ofPred_eq, isGorensteinAt_iso_iff B S hS sq.isoPullback (Iso.refl Y'.1) q
    (pullback.snd f.hom g.hom) hcomm w]
  have hmem : pointsMap B S hS W sq.isoPullback.hom w ∈
      {x' : points B S hS (pullback f.hom g.hom) |
        IsGorensteinAt B S hS (pullback.snd f.hom g.hom) x'} ↔
      pointsMap B S hS W sq.isoPullback.hom w ∈
        pointsMap B S hS (pullback f.hom g.hom) (pullback.fst f.hom g.hom) ⁻¹'
          {x : points B S hS X.1 | IsGorensteinAt B S hS f.hom x} := by
    rw [isGorensteinAt_pullback_locus B S hS f g hf_flat hf_lfp]
  rw [Set.mem_ofPred_eq] at hmem
  rw [hmem, Set.mem_preimage, ← pointsMap_comp_apply, sq.isoPullback_hom_fst, Set.mem_preimage]

/-- A base change of a Gorenstein flat morphism of algebraic spaces over `S` which is locally of
finite presentation is Gorenstein. -/
theorem isGorenstein_of_isPullback {X Y Y' : AlgebraicSpaces B S hS}
    {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : W ⟶ X.1} {q : W ⟶ Y'.1} (f : X ⟶ Y)
    (g : Y' ⟶ Y) (sq : IsPullback p q f.hom g.hom) (hf_flat : IsFlat B S hS f.hom)
    (hf_lfp : IsLocallyOfFinitePresentation B S hS f.hom) (hf : IsGorenstein B S hS f.hom) :
    IsGorenstein B S hS q := fun w =>
  (Set.ext_iff.mp (setOf_isGorensteinAt_of_isPullback B S hS f g sq hf_flat hf_lfp) w).mpr (hf _)

end AlgebraicGeometry.Space

end
