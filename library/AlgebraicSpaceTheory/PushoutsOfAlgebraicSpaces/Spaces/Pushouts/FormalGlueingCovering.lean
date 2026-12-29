/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Pushouts/FormalGlueingCovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SchemeTheoreticImageSiteOpen
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Preliminaries.CommutativeAlgebra.Spectrum.Prime.Topology
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat.AtAPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenComplement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoverAffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import Preliminaries.Topology.Constructible.MeetConstructible

/-!
# An fpqc covering adapted to a formal glueing situation

In a formal glueing situation `(f : Y ⟶ X, Z, U = X \ Z, V = Y \ f⁻¹(Z))` the ambient
algebraic space `X` is covered, for the fpqc topology, by algebraic spaces each of which maps
to `X` through `U ⟶ X` or through `f : Y ⟶ X`. This common refinement of the two morphisms is
what reduces a statement about modules on `X` to the corresponding statements on `U` and
on `Y`.

## Implementation notes

The refinement is recorded as a factorization of every covering arrow through one of the two
arrows `U ⟶ X` and `Y ⟶ X`, rather than as a morphism of covering families; this is what the
consumers need and it avoids choosing an index map.

The proof reduces to affine étale charts `b : T ⟶ X` by Stacks 03FY and Stacks 03H6, lifts
each chart to an affine chart `W` of `Y ×_X T`, and splits `T` into the locus where the chart
misses `f⁻¹(Z)` — covered by affine opens of `T`, each factoring through `U` — and a
neighbourhood of `f⁻¹(Z)` on which the chart morphism `W ⟶ T` is flat, hence an fpqc cover of
that part. Flatness along the closed locus comes from the flatness hypothesis of the situation
through the pointed étale charts of Stacks 04NC; the local rings are compared with
`AlgebraicGeometry.ProEtale.localizationRing`, the localization of a scheme at a locally closed
set of points.

## References

* [Stacks Project, Tag 0AF1](https://stacks.math.columbia.edu/tag/0AF1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

/-- Flatness of the germ morphism induced by a morphism of schemes at a point is flatness of the
morphism of ringed spaces at that point. -/
theorem flatAt_of_isFlat_germ {A T : Scheme.{u}} (f : A ⟶ T) (a : A)
    (h : MorphismOfGerms.IsFlat (_root_.AlgebraicGeometry.MorphismOfGerms.ofSchemeHom f a)) :
    _root_.AlgebraicGeometry.IsFlatAt f.toLRSHom.toShHom a := by
  obtain ⟨r, hr, hflat⟩ := h
  let r₀ : _root_.AlgebraicGeometry.MorphismOfGerms.Representative
      ⟨A, a⟩ ⟨T, f a⟩ := {
    source := ⊤
    mem_source := by simp
    hom := A.topIso.hom ≫ f
    map_point := rfl
  }
  have hrr₀ : _root_.AlgebraicGeometry.MorphismOfGerms.mk r =
      _root_.AlgebraicGeometry.MorphismOfGerms.mk r₀ := hr.trans (by rfl)
  obtain ⟨W, haW, hWr, hWr₀, hEq⟩ :=
    (_root_.AlgebraicGeometry.MorphismOfGerms.mk_eq_mk_iff).mp hrr₀
  let k : W.toScheme ⟶ r.source.toScheme := A.homOfLE hWr
  let j : W.toScheme ⟶ (⊤ : A.Opens).toScheme := A.homOfLE hWr₀
  let w : W.toScheme := ⟨a, haW⟩
  have hwk : k w = ⟨a, r.mem_source⟩ := by
    simpa [k, w] using (Scheme.homOfLE_apply' hWr a haW)
  have hwj : j w = ⟨a, by simp⟩ := by
    simpa [j, w] using (Scheme.homOfLE_apply' hWr₀ a haW)
  have hkflat : (k.stalkMap w).hom.Flat := by
    change _root_.AlgebraicGeometry.IsFlatAt k.toLRSHom.toShHom w
    exact Flat.stalkMap k w
  have hjbij : Function.Bijective (j.stalkMap w).hom :=
    ConcreteCategory.bijective_of_isIso (j.stalkMap w)
  have hkcomp : ((k ≫ r.hom).stalkMap w).hom.Flat := by
    have hrflat : (r.hom.stalkMap (k w)).hom.Flat := by
      rw [hwk]
      exact hflat
    have heq := Scheme.Hom.stalkMap_comp k r.hom w
    rw [heq]
    change RingHom.Flat ((k.stalkMap w).hom.comp (r.hom.stalkMap (k w)).hom)
    exact RingHom.Flat.comp hrflat hkflat
  have hrightFlat : ((j ≫ r₀.hom).stalkMap w).hom.Flat := by
    have hleft := hkcomp
    rw [hEq] at hleft
    exact hleft
  have hr₀flat : (r₀.hom.stalkMap (j w)).hom.Flat := by
    have hright := Scheme.Hom.stalkMap_comp j r₀.hom w
    rw [hright] at hrightFlat
    change RingHom.Flat ((j.stalkMap w).hom.comp (r₀.hom.stalkMap (j w)).hom) at hrightFlat
    exact (RingHom.Flat.comp_iff_of_bijective_left hjbij).mp hrightFlat
  let p₀ : (⊤ : A.Opens).toScheme := ⟨a, by simp⟩
  have htopbij : Function.Bijective ((A.topIso.hom.stalkMap p₀).hom) :=
    ConcreteCategory.bijective_of_isIso (A.topIso.hom.stalkMap p₀)
  have hjp : j w = p₀ := by simpa [p₀] using hwj
  rw [hjp] at hr₀flat
  have hcompFlat :
      ((f.stalkMap (A.topIso.hom p₀) ≫ A.topIso.hom.stalkMap p₀).hom).Flat := by
    rw [← Scheme.Hom.stalkMap_comp]
    change ((r₀.hom.stalkMap p₀).hom).Flat
    exact hr₀flat
  have hcompRingFlat :
      ((A.topIso.hom.stalkMap p₀).hom.comp
        (f.stalkMap (A.topIso.hom p₀)).hom).Flat := by
    rw [← CommRingCat.hom_comp]
    exact hcompFlat
  exact (RingHom.Flat.comp_iff_of_bijective_left htopbij).mp hcompRingFlat

/- Instance search for pullbacks of presheaves on `BigFppfOver B S hS` times out under Lean
v4.35.0; supply the functor-category instance. -/
private local instance (priority := high) hasPullbacks_presheaf
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  functorCategoryHasLimitsOfShape

private local instance (priority := high) hasPullback_presheaf
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf B S hS).has_limit _

end AlgebraicGeometry.Space

end
