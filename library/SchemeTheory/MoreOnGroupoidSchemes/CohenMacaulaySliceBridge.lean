/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/CohenMacaulaySliceBridge.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.EquivalenceRelation
public import SchemeTheory.MoreOnGroupoidSchemes.CohenMacaulayRestriction
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint
import SchemeTheory.GroupoidSchemes.Stabilizer.EquivalenceRelationTrivial
import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionEquivalenceRelation
import SchemeTheory.MoreOnGroupoidSchemes.MaxSliceQuasiFinite
import SchemeTheory.Schemes.Points.FieldValued

/-!
# Quasi-finite slices of an equivalence relation

Let `(U, R, s, t, c)` be an equivalence relation with `s` and `t` flat and locally of finite
presentation.

## Main results

* `AlgebraicGeometry.exists_affine_slice_cohenMacaulayRestriction`: through every finite type point
  of its Cohen–Macaulay locus there is an affine slice whose source and target maps are flat,
  locally of finite presentation and locally quasi-finite.

## References

* [Stacks Project, Tag 0460](https://stacks.math.columbia.edu/tag/0460)
* [Stacks Project, Tag 0489](https://stacks.math.columbia.edu/tag/0489)
* [Stacks Project, Tag 04N0](https://stacks.math.columbia.edu/tag/04N0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

variable {S : Scheme.{u}}

/-- The restriction of an equivalence relation to its open `cohenMacaulayOpen` is an equivalence
relation. -/
theorem isEquivalenceRelation_cohenMacaulayRestriction (G : GroupoidScheme S)
    [IsEquivalenceRelation G.target G.source]
    [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    let W := cohenMacaulayOpen G
    let g : Over.mk (W.ι ≫ G.objects.hom) ⟶ G.objects := Over.homMk W.ι
    IsEquivalenceRelation (GroupoidScheme.restrict G g).groupoid.target
      (GroupoidScheme.restrict G g).groupoid.source :=
  restriction_isEquivalenceRelation G _ (GroupoidScheme.restrict G _)

/-- Let `(U, R, s, t, c)` be an equivalence relation with `s` and `t` flat and locally of finite
presentation, and `W = cohenMacaulayOpen G`. Then every finite type point of `W` lies in the image
of an immersion `g : U' ⟶ W` locally of finite presentation with `U'` affine, such that `h : U'
×_{g, W, t} R|_W ⟶ W` and the source and target maps of the restriction along `g` are flat, locally
of finite presentation and locally quasi-finite. -/
theorem exists_affine_slice_cohenMacaulayRestriction (G : GroupoidScheme S)
    [IsEquivalenceRelation G.target G.source]
    [Flat G.source.left] [Flat G.target.left]
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left] :
    let W := cohenMacaulayOpen G
    let gW : Over.mk (W.ι ≫ G.objects.hom) ⟶ G.objects := Over.homMk W.ι
    let G₁ := (GroupoidScheme.restrict G gW).groupoid
    ∀ (u : G₁.objects.left), AlgebraicGeometry.IsFiniteTypePoint u →
      ∃ (U' : Scheme.{u}) (g : U' ⟶ G₁.objects.left) (u' : U'),
        g u' = u ∧ IsAffine U' ∧ IsImmersion g ∧ LocallyOfFinitePresentation g ∧
        Flat (pullback.snd g G₁.target.left ≫ G₁.source.left) ∧
        LocallyOfFinitePresentation (pullback.snd g G₁.target.left ≫ G₁.source.left) ∧
        LocallyQuasiFinite (pullback.snd g G₁.target.left ≫ G₁.source.left) ∧
        Flat (GroupoidScheme.restrict G₁
          (Over.homMk g : Over.mk (g ≫ G₁.objects.hom) ⟶ G₁.objects)).groupoid.source.left ∧
        LocallyOfFinitePresentation (GroupoidScheme.restrict G₁
          (Over.homMk g : Over.mk (g ≫ G₁.objects.hom) ⟶ G₁.objects)).groupoid.source.left ∧
        LocallyQuasiFinite (GroupoidScheme.restrict G₁
          (Over.homMk g : Over.mk (g ≫ G₁.objects.hom) ⟶ G₁.objects)).groupoid.source.left ∧
        Flat (GroupoidScheme.restrict G₁
          (Over.homMk g : Over.mk (g ≫ G₁.objects.hom) ⟶ G₁.objects)).groupoid.target.left ∧
        LocallyOfFinitePresentation (GroupoidScheme.restrict G₁
          (Over.homMk g : Over.mk (g ≫ G₁.objects.hom) ⟶ G₁.objects)).groupoid.target.left ∧
        LocallyQuasiFinite (GroupoidScheme.restrict G₁
          (Over.homMk g : Over.mk (g ≫ G₁.objects.hom) ⟶ G₁.objects)).groupoid.target.left := by
  intro W gW G₁ u hu
  have _ : IsEquivalenceRelation G₁.target G₁.source :=
    isEquivalenceRelation_cohenMacaulayRestriction G
  have _ : LocallyOfFinitePresentation G₁.source.left :=
    restricted_source_locallyOfFinitePresentation G
  have _ : LocallyOfFinitePresentation G₁.target.left :=
    restricted_target_locallyOfFinitePresentation G
  exact exists_affine_slice_locallyQuasiFinite G₁ u hu
    (restricted_source_cohenMacaulay G) (restricted_target_cohenMacaulay G)

end AlgebraicGeometry
