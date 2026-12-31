/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.AlgebraicCurves.PlaneCubic.Smooth
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Basic
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Composition
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Syntomic
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.MinimalDegreeFibreBound
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IsoInvariance
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.GeometricPointNeighborhoodLift
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.LocalProperties.EtaleLocalList
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.OverAField
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.Descent.AffineFlatChartCandidate
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.GroupoidSchemes.InvariantSubobject
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.Schemes.IdealSheafComapMul
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Subcanonical
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Varieties.Smooth.Regular
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibreScheme
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.GenusOneCurve
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity

/-!
# An elliptic fibration with nonempty base

The plane cubic `y² = x³ - x` over `ℚ` is an elliptic fibration (`IsEllipticFibration`), the
hypothesis under which the ideal sheaf of the diagonal gives an autoequivalence (Guisado
Villalgordo–Lank (GL26), §11, **Reminder 11.2**, `rem:elliptic_fibration`, and **Theorem 1.7**,
`thm:elliptic_fibration_autoequivalence`).

**`isEllipticFibration_ellipticFibrationXCubedMinusX`**: in every big fppf site `B` (of universe
`0`), over the base `S = Spec ℚ`, the morphism of algebraic spaces `h_E ⟶ h_{Spec ℚ}` represented
by the plane cubic `E : y² = x³ - x` and its projection to `Spec ℚ`
(`ellipticFibrationXCubedMinusX`) is an elliptic `h_{Spec ℚ}`-fibration
(`Examples.Elliptic.IsEllipticFibration`).  `isEllipticFibration_nonVacuity`: hence elliptic
fibrations with nonempty base exist in every big fppf site.
(`FourierMukaiTheory/Examples/EllipticFibration/IdentityMorphism.lean` gives only the empty base.)

## Main definitions

* `curveProjection`: The projection of the plane cubic `y² = x³ - x` to `Spec ℚ`.
* `curveObj`: The plane cubic `y² = x³ - x`, with its projection to `Spec ℚ`, as an object of the
  big fppf site over `Spec ℚ`.
* `curveHom`: The projection of the plane cubic to `Spec ℚ`, as a morphism of the big fppf site over
  `Spec ℚ`.
* `ellipticFibrationXCubedMinusX`: The elliptic fibration `h_E ⟶ h_{Spec ℚ}`.
* `ratPoint`: The representative `Spec ℚ ⟶ h_{Spec ℚ}` of the unique point of the base: the field
  `ℚ` with the identity of `Spec ℚ`.

## Main results

* `contains_specRat`: `Spec ℚ` lies in every big fppf site: `ℚ` is countable and the cutoff is
  uncountable.
* `contains_curve`: The plane cubic `y² = x³ - x` lies in every big fppf site: it is of finite type
  over `Spec ℚ`.
* `ratPoint_hom`: The morphism of algebraic spaces of `ratPoint` is the identity of `h_{Spec ℚ}`.
* `isEllipticFibration_ellipticFibrationXCubedMinusX`: An elliptic fibration with nonempty base
  (GL26 Reminder 11.2, `rem:elliptic_fibration`).
* `isEllipticFibration_nonVacuity`: Non-vacuity of `Examples.Elliptic.IsEllipticFibration` (GL26
  Reminder 11.2, `rem:elliptic_fibration`).

## Implementation notes

### Proof, field by field

* **Membership in the site.** `Spec ℚ` lies in `B` (`ℚ` is countable and the cutoff of `B` is
  uncountable, AxiomMath's `BigFppfSite.contains_spec_of_mk_lt_cutoff`), and so does `E`, which is
  of finite type over it (`Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact`).
* **Noetherian base**: `AlgebraicSpace.isNoetherianSpace_baseSpace` (`Spec ℚ` affine and
  Noetherian).
* **Noetherian source**: `E` is quasi-compact, quasi-separated and locally Noetherian, being
  proper over `Spec ℚ` (`WeierstrassCurve.isProper_planeCubicToSpec`, Stacks 072S); AxiomMath's
  `isQuasiCompactSpace_yoneda_obj`, `isAbsolutelyQuasiSeparated_yoneda_obj` and
  `hasEtaleLocalProperty_of_representable` transfer these to `h_E`.
* **Proper**: the projection is proper, and `Elliptic.isProper_yoneda_map_iff` (AxiomMath's
  comparison, Stacks 03ZM for representable morphisms).
* **Gorenstein** (Stacks 0E14): AxiomMath's `isGorenstein_yoneda_map_iff` reduces it to the
  projection being flat with Gorenstein fibres.  The projection is smooth (the discriminant `64`
  is a unit, `WeierstrassCurve.smoothOfRelativeDimension_planeCubicToSpec`), hence flat, and `E` is
  regular (`isRegular_of_smooth_over_field`), hence Gorenstein (`isGorenstein_of_isRegular`),
  which over a field is the statement on the fibres (`isGorenstein_iff_forall_fiber_of_field`).
* **Fibres.** `|h_{Spec ℚ}|` is a single point (`subsingleton_points_yoneda_of_isoSpec_toScheme`),
  represented by `ratPoint : Spec ℚ ⟶ h_{Spec ℚ}`, the identity (`ratPoint_hom`).  Its fibre
  `h_E ×_{h_{Spec ℚ}} Spec ℚ` is `h_E` itself (the lift of `(𝟙, f)` into the fibre product is
  invertible, the second factor being the identity), with projection represented by
  `E ⟶ Spec ℚ`; and `E ⟶ Spec ℚ` is a geometrically integral `1`-dimensional curve of genus one
  (`isGenusOneCurve_curveXCubedMinusX`,
  `FourierMukaiTheory/Examples/EllipticFibration/GenusOneCurve.lean`).

## References

* [GL26] Theorem 1.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03ZM, 072S, 0E14.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.AlgebraicSpace DCAG.Examples.Elliptic

variable (B : BigFppfSite.{0})

/-- `Spec ℚ` lies in every big fppf site: `ℚ` is countable and the cutoff is uncountable. -/
theorem contains_specRat : B.Contains (Spec (.of ℚ)) :=
  BigFppfSite.contains_spec_of_mk_lt_cutoff B (Cardinal.mk_le_aleph0.trans_lt B.aleph0_lt_cutoff)

/-- The projection of the plane cubic `y² = x³ - x` to `Spec ℚ`. -/
abbrev curveProjection :
    WeierstrassCurve.planeCubic curveXCubedMinusX ⟶ Spec (.of ℚ) :=
  WeierstrassCurve.planeCubicToSpec curveXCubedMinusX

instance : IsProper curveProjection := WeierstrassCurve.isProper_planeCubicToSpec _

instance : SmoothOfRelativeDimension 1 curveProjection :=
  WeierstrassCurve.smoothOfRelativeDimension_planeCubicToSpec curveXCubedMinusX
    isUnit_Δ_curveXCubedMinusX

instance : Smooth curveProjection := SmoothOfRelativeDimension.smooth 1 _

/-- The plane cubic `y² = x³ - x` lies in every big fppf site: it is of finite type over
`Spec ℚ`. -/
theorem contains_curve : B.Contains (WeierstrassCurve.planeCubic curveXCubedMinusX) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact curveProjection (contains_specRat B)

/-- The plane cubic `y² = x³ - x`, with its projection to `Spec ℚ`, as an object of the big fppf
site over `Spec ℚ`. -/
def curveObj : BigFppfOver B (Spec (.of ℚ)) (contains_specRat B) :=
  Over.mk (⟨curveProjection⟩ : B.obj (contains_curve B) ⟶ B.obj (contains_specRat B))

/-- The projection of the plane cubic to `Spec ℚ`, as a morphism of the big fppf site over
`Spec ℚ` to the terminal object (the object of `baseSpace`). -/
def curveHom : curveObj B ⟶ Over.mk (𝟙 (B.obj (contains_specRat B))) :=
  Over.homMk ⟨curveProjection⟩ (Category.comp_id _)

/-- **The elliptic fibration `h_E ⟶ h_{Spec ℚ}`** of the plane cubic `E : y² = x³ - x`: the
morphism of algebraic spaces over `Spec ℚ` represented by its projection. -/
def ellipticFibrationXCubedMinusX :
    yonedaSpace B (Spec (.of ℚ)) (contains_specRat B) (curveObj B) ⟶
      AlgebraicSpace.baseSpace B (Spec (.of ℚ)) (contains_specRat B) :=
  ObjectProperty.homMk (yoneda.map (curveHom B))

/-- The representative `Spec ℚ ⟶ h_{Spec ℚ}` of the unique point of the base: the field `ℚ`
with the identity of `Spec ℚ`. -/
def ratPoint : Representative (AlgebraicSpace.baseSpace B (Spec (.of ℚ)) (contains_specRat B)) where
  carrier := ℚ
  contained := contains_specRat B
  toBase := 𝟙 _
  value := 𝟙 (Over.mk (𝟙 (B.obj (contains_specRat B))))

/-- The morphism of algebraic spaces of `ratPoint` is the identity of `h_{Spec ℚ}`. -/
theorem ratPoint_hom : (ratPoint B).hom = 𝟙 _ := by
  ext1
  exact yonedaEquiv.injective (by
    simp only [Representative.hom, ratPoint, ObjectProperty.homMk_hom]
    rfl)

/-- The algebraic space of the plane cubic `y² = x³ - x` is Noetherian. -/
theorem isNoetherianSpace_curveObj :
    IsNoetherianSpace (yonedaSpace B (Spec (.of ℚ)) (contains_specRat B) (curveObj B)) := by
  have h₁ : CompactSpace (WeierstrassCurve.planeCubic curveXCubedMinusX) :=
    AlgebraicGeometry.QuasiCompact.compactSpace_of_compactSpace curveProjection
  have h₂ : QuasiSeparatedSpace (WeierstrassCurve.planeCubic curveXCubedMinusX) :=
    AlgebraicGeometry.quasiSeparatedSpace_of_quasiSeparated curveProjection
  have h₃ : IsLocallyNoetherian (WeierstrassCurve.planeCubic curveXCubedMinusX) :=
    AlgebraicGeometry.LocallyOfFiniteType.isLocallyNoetherian curveProjection
  exact ⟨isQuasiCompactSpace_yoneda_obj B _ _ (U := curveObj B) h₁,
    isAbsolutelyQuasiSeparated_yoneda_obj B _ _ (curveObj B) h₂,
    hasEtaleLocalProperty_of_representable B _ _ _
      (fun X : Scheme.{0} ↦ IsLocallyNoetherian X) (curveObj B) (Iso.refl _) h₃⟩

/-- The morphism `h_E ⟶ h_{Spec ℚ}` of the plane cubic `E : y² = x³ - x` is Gorenstein. -/
theorem isGorensteinHom_ellipticFibrationXCubedMinusX :
    AlgebraicSpace.Elliptic.IsGorensteinHom (ellipticFibrationXCubedMinusX B) := by
  have hf : ∀ y, IsLocallyNoetherian
      (((BigFppfOver.toScheme B _ _).map (curveHom B)).fiber y) :=
    fun y ↦ isLocallyNoetherian_fiber_of_locallyOfFiniteType curveProjection y
  refine (isGorenstein_yoneda_map_iff B _ _ _ _ (curveHom B) hf).2 ⟨?_, ?_⟩
  · exact inferInstanceAs (Flat curveProjection)
  · have : AlgebraicGeometry.IsGorenstein (WeierstrassCurve.planeCubic curveXCubedMinusX) :=
      isGorenstein_of_isRegular _ (isRegular_of_smooth_over_field curveProjection)
    exact (isGorenstein_iff_forall_fiber_of_field ℚ curveProjection).2 this

/-- **An elliptic fibration with nonempty base** (GL26 Reminder 11.2, `rem:elliptic_fibration`;
the hypothesis of Theorem 1.7, `thm:elliptic_fibration_autoequivalence`): in every big fppf site,
`h_E ⟶ h_{Spec ℚ}` for the plane cubic `E : y² = x³ - x` is an elliptic fibration (proof: module
docstring). -/
theorem isEllipticFibration_ellipticFibrationXCubedMinusX :
    IsEllipticFibration (ellipticFibrationXCubedMinusX B) where
  isNoetherian_base := isNoetherianSpace_baseSpace B _ _
  isNoetherian_source := isNoetherianSpace_curveObj B
  isProper := (Examples.Elliptic.isProper_yoneda_map_iff (curveHom B)).2 (by exact inferInstanceAs
    (IsProper curveProjection))
  isGorenstein := isGorensteinHom_ellipticFibrationXCubedMinusX B
  fibre p := by
    have := subsingleton_points_yoneda_of_isoSpec_toScheme B (Spec (.of ℚ)) (contains_specRat B)
      (Over.mk (𝟙 (B.obj (contains_specRat B)))) (K := ℚ) (by exact Iso.refl _)
    refine ⟨ratPoint B, Subsingleton.elim _ _, curveObj B, curveHom B, ?_⟩
    let f := ellipticFibrationXCubedMinusX B
    have hx : IsIso (ratPoint B).hom := by rw [ratPoint_hom]; exact IsIso.id _
    have hw : 𝟙 _ ≫ f = (ObjectProperty.homMk (yoneda.map (curveHom B)) :
        yonedaSpace B _ _ (curveObj B) ⟶ (ratPoint B).space) ≫ (ratPoint B).hom := by
      rw [ratPoint_hom]; rfl
    let l := pullback.lift (𝟙 _) _ hw
    have hl : IsIso l := IsIso.of_isIso_fac_right (pullback.lift_fst _ _ hw)
    refine ⟨(ObjectProperty.ι _).mapIso (asIso l), ?_, ?_⟩
    · exact congrArg (fun t ↦ t.hom) (pullback.lift_snd _ _ hw)
    · exact isGenusOneCurve_curveXCubedMinusX

/-- **Non-vacuity of `Examples.Elliptic.IsEllipticFibration`** (GL26 Reminder 11.2,
`rem:elliptic_fibration`; Theorem 1.7, `thm:elliptic_fibration_autoequivalence`): every big fppf
site has an elliptic fibration `f : Y ⟶ X` whose base `X` has a point, namely
`ellipticFibrationXCubedMinusX`. -/
theorem isEllipticFibration_nonVacuity :
    ∃ (S : Scheme.{0}) (hS : B.Contains S) (X Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
      Nonempty (Pts X) ∧ IsEllipticFibration f :=
  ⟨_, _, _, _, ellipticFibrationXCubedMinusX B, ⟨(ratPoint B).point⟩,
    isEllipticFibration_ellipticFibrationXCubedMinusX B⟩

end DCAG.Examples
