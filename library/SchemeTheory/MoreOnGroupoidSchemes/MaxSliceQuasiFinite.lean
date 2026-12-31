/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/Slicing/MaxSliceQuasiFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.GroupoidSchemes.Stabilizer.Basic
public import SchemeTheory.GroupoidSchemes.Stabilizer.RestrictionGroupoid
public import SchemeTheory.MoreOnMorphisms.Defs
public import SchemeTheory.MorphismsOfSchemes.FiniteTypePoint
import SchemeTheory.MoreOnGroupoidSchemes.OverPullback
import SchemeTheory.MoreOnGroupoidSchemes.QuasiFiniteSlice
import SchemeTheory.MoreOnGroupoidSchemes.RestrictionProperties

/-!
# Quasi-finite slices of groupoid schemes

## Main results

* `AlgebraicGeometry.exists_affine_slice_locallyQuasiFinite`: a groupoid scheme with Cohen–Macaulay
  source and target maps and locally quasi-finite stabilizer has quasi-finite slices through its
  finite type points.

## References

* [Stacks Project, Tag 04N0](https://stacks.math.columbia.edu/tag/04N0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Groupoids

universe u

namespace AlgebraicGeometry

/-- A property of `h : U' ×_{g, U, t} R ⟶ U` does not depend on whether the fibre product is that of
schemes or of schemes over `S`. -/
private lemma slice_sourceMap_mem {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange]
    {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Scheme.{u}} (g : U' ⟶ G.objects.left)
    (hP : P (pullback.snd g G.target.left ≫ G.source.left)) :
    P ((pullback.snd (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)
      G.target ≫ G.source).left) := by
  let gO : Over.mk (g ≫ G.objects.hom) ⟶ G.objects := Over.homMk g
  rw [Over.comp_left, ← (overFibreProduct_isPullback gO G.target).isoPullback_hom_snd,
    Category.assoc]
  exact (P.cancel_left_of_respectsIso _ _).mpr hP

/-- Let `P` be a property of morphisms that is stable under base change. If `h : U' ×_{g, U, t} R ⟶
U` has `P`, then so do the source and target maps of the restriction along `g`. -/
private lemma slice_mem_of_over {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange]
    {S : Scheme.{u}} (G : GroupoidScheme S) {U' : Over S} (g : U' ⟶ G.objects)
    (hP : P ((pullback.snd g G.target ≫ G.source).left)) :
    P (pullback.snd g.left G.target.left ≫ G.source.left) ∧
      P (GroupoidScheme.restrict G (Over.homMk g.left : Over.mk (g.left ≫ G.objects.hom) ⟶
        G.objects)).groupoid.source.left ∧
      P (GroupoidScheme.restrict G (Over.homMk g.left : Over.mk (g.left ≫ G.objects.hom) ⟶
        G.objects)).groupoid.target.left := by
  have h : P (pullback.snd g.left G.target.left ≫ G.source.left) := by
    rw [Over.comp_left, ← (overFibreProduct_isPullback g G.target).isoPullback_hom_snd,
      Category.assoc, P.cancel_left_of_respectsIso] at hP
    exact hP
  exact ⟨h, restriction_source_mem G _ _ P (slice_sourceMap_mem G _ h),
    restriction_target_mem G _ _ P (slice_sourceMap_mem G _ h)⟩

/-- Let `(U, R, s, t, c)` be a groupoid scheme with `s` and `t` Cohen–Macaulay and locally of finite
presentation and locally quasi-finite stabilizer, and `u` a finite type point of `U`. Then there is
an immersion `g : U' ⟶ U` locally of finite presentation with `U'` affine and `u` in its image, such
that `h : U' ×_{g, U, t} R ⟶ U` and the source and target maps of the restriction along `g` are
flat, locally of finite presentation and locally quasi-finite. -/
@[stacks 04N0]
theorem exists_affine_slice_locallyQuasiFinite {S : Scheme.{u}}
    (G : GroupoidScheme S) (u : G.objects.left)
    (hu : AlgebraicGeometry.IsFiniteTypePoint u)
    [LocallyOfFinitePresentation G.source.left]
    [LocallyOfFinitePresentation G.target.left]
    (hs : ∃ hf : ∀ y : G.objects.left, IsLocallyNoetherian (G.source.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.source.left hf)
    (ht : ∃ hf : ∀ y : G.objects.left, IsLocallyNoetherian (G.target.left.fiber y),
      Scheme.Hom.IsCohenMacaulay G.target.left hf)
    [LocallyQuasiFinite (stabilizer G).hom] :
    ∃ (U' : Scheme.{u}) (g : U' ⟶ G.objects.left) (u' : U'),
      g u' = u ∧ IsAffine U' ∧ IsImmersion g ∧ LocallyOfFinitePresentation g ∧
      Flat (pullback.snd g G.target.left ≫ G.source.left) ∧
      LocallyOfFinitePresentation (pullback.snd g G.target.left ≫ G.source.left) ∧
      LocallyQuasiFinite (pullback.snd g G.target.left ≫ G.source.left) ∧
      Flat (GroupoidScheme.restrict G
        (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)).groupoid.source.left ∧
      LocallyOfFinitePresentation (GroupoidScheme.restrict G
        (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)).groupoid.source.left ∧
      LocallyQuasiFinite (GroupoidScheme.restrict G
        (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)).groupoid.source.left ∧
      Flat (GroupoidScheme.restrict G
        (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)).groupoid.target.left ∧
      LocallyOfFinitePresentation (GroupoidScheme.restrict G
        (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)).groupoid.target.left ∧
      LocallyQuasiFinite (GroupoidScheme.restrict G
        (Over.homMk g : Over.mk (g ≫ G.objects.hom) ⟶ G.objects)).groupoid.target.left := by
  obtain ⟨U', g, u', hgu, hAffine, hImm, hgLFP, ⟨hflatO, hlfpO, hqfO⟩, -, -⟩ :=
    exists_affine_slice_locallyQuasiFinite_of_isFiniteTypePoint G u hu hs ht
  obtain ⟨hflat, hflatS, hflatT⟩ := slice_mem_of_over (P := @Flat) G g hflatO
  obtain ⟨hfp, hfpS, hfpT⟩ := slice_mem_of_over (P := @LocallyOfFinitePresentation) G g hlfpO
  obtain ⟨hqf, hqfS, hqfT⟩ := slice_mem_of_over (P := @LocallyQuasiFinite) G g hqfO
  exact ⟨U'.left, g.left, u', hgu, hAffine, hImm, hgLFP, hflat, hfp, hqf, hflatS, hfpS, hqfS,
    hflatT, hfpT, hqfT⟩

end AlgebraicGeometry
