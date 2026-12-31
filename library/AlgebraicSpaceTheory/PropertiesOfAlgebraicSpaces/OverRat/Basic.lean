/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartOfOpenMorphismLift
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Stacks.InvertibleCoherent
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeDecency
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreInducing
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonablePermanence
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ClosedSubsetsOfProperSpaces
import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.QuasiFiniteAtComposition
import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ModuleMapChartRestriction
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.CompositeChartData
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModulePointChartIndependence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SpaceRationalFunctionChart
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentSituation
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CartesianChartDiagramsOfModulePullback
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartBaseChangeComparisonBijective
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionFinitePresentation
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionToOpen
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeIdEtaleChartTensor
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkExactness
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InjectiveQuasicoherentPushforward
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleModuleQuasicoherent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelianSmallEtale
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesTensorQuasicoherent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointOfFieldValuedPoint
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleGlobalSections
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.AffineEtaleEnlargementOfOpen.Enlargement
import Preliminaries.Categories.Functor.ConjugateHom
import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
import Preliminaries.CohomologyOfSheaves.FilteredColimits.SectionsOverAQuasiCompactOpen
import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
import Preliminaries.CommutativeAlgebra.TensorProduct.SubmoduleFaithfullyFlatDescent
import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
import Preliminaries.ModulesOnSites.LocallyBijective
import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
import Preliminaries.ModulesOnSites.Sites.Cohomology.DerivedPushforward.PullbackAdjunction
import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
import Preliminaries.Topology.Bases.QuasiCompactOpens
import SchemeTheory.Descent.AssociatedModule.SmallEtaleCoveringFpqc
import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
import SchemeTheory.Descent.QuasiCoherent.FpqcEffective
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.Divisors.MeromorphicQuasicoherent.Product
import SchemeTheory.Divisors.RelativeWeakAssassin.FinitePushforward
import SchemeTheory.EtaleMorphismsOfSchemes.ElementaryNeighborhood.ProjectiveSectionsAlongFibre
import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullbackFibre
import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible
import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# Algebraic spaces over the rational numbers

If the algebraic space `X` is over `ℚ`, then the positive integers are invertible in the functions
on every scheme with a morphism to `X`, étale or not. So a scheme with a morphism to `X` has a
morphism to the spectrum of `ℚ`, and every algebraic space with a morphism to `X` is over `ℚ`.

## Main results

* `DCAG.AlgebraicSpace.IsOverRat.isUnit_natCast`: positive integers are invertible on every
  scheme with a morphism to `X`.
* `DCAG.AlgebraicSpace.IsOverRat.nonempty_hom`: such a scheme has a morphism to `Spec ℚ`.
* `DCAG.AlgebraicSpace.IsOverRat.of_hom`: the property passes along morphisms.
* `DCAG.AlgebraicSpace.isOverRat_of_hom_fieldSpace`: a space with a morphism over the base
  to the spectrum of a field of characteristic zero is over `ℚ`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Section 2.

## Tags

algebraic space, characteristic zero, rational numbers
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- A positive integer which is invertible on the source of a morphism of schemes is invertible in
the local rings of the target at the points of the image. -/
theorem isUnit_natCast_stalk_of_hom {Z T : Scheme.{u}} (g : Z ⟶ T) (z : Z) {n : ℕ}
    (hn : IsUnit (n : Γ(Z, ⊤))) : IsUnit (n : T.presheaf.stalk (g z)) := by
  have h := hn.map (Z.presheaf.germ ⊤ z trivial).hom
  rw [map_natCast] at h
  refine isUnit_of_map_unit (g.stalkMap z).hom _ ?_
  rwa [map_natCast]

/-- If `X` is over `ℚ`, then every positive integer is invertible in the field of a geometric point
of `X`. -/
theorem IsOverRat.isUnit_natCast_geometricPoint (hX : IsOverRat X) (x : GeometricPoint B S hS X.1)
    {n : ℕ} (hn : 0 < n) :
    IsUnit (n : Γ((BigFppfOver.toScheme B S hS).obj x.val.siteObject, ⊤)) := by
  obtain ⟨U, b, -, hb, w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x.image
  have ha : Space.IsEtale B S hS b := (isEtale_iff_presheaf_of_yoneda B S hS _).2 hb
  obtain ⟨z, -, hz⟩ := exists_geometricPoint_lift_of_isEtale B S hS
    (yonedaSpace B S hS U).2 X.2 b ha x _ hw
  obtain ⟨x, hx⟩ := x
  obtain rfl : FieldValuedPoint.map B S hS _ b z.val = x := hz
  have h := (hX U (ObjectProperty.homMk b) ha n hn).map
    ((BigFppfOver.toScheme B S hS).map z.val.value).appTop.hom
  rwa [map_natCast] at h

/-- If `X` is over `ℚ`, then every positive integer is invertible in the functions on a scheme `T`
with a morphism to `X`, étale or not. -/
theorem IsOverRat.isUnit_natCast (hX : IsOverRat X) {T : BigFppfOver B S hS}
    (f : yonedaSpace B S hS T ⟶ X) {n : ℕ} (hn : 0 < n) :
    IsUnit (n : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) := by
  refine RingedSpace.isUnit_of_isUnit_germ _ ⊤ _ fun t ht ↦ ?_
  obtain ⟨x, hx⟩ := exists_geometricRepresentative B S hS _ ((pointsEquivScheme B S hS T).symm t)
  obtain rfl : (BigFppfOver.toScheme B S hS).map x.val.value
      (IsLocalRing.closedPoint x.val.carrier) = t :=
    (pointsToScheme_class_eq B S hS T x.val _).symm.trans
      ((Equiv.symm_apply_eq _).1 hx.symm).symm
  have h := isUnit_natCast_stalk_of_hom ((BigFppfOver.toScheme B S hS).map x.val.value)
    (IsLocalRing.closedPoint x.val.carrier)
    (hX.isUnit_natCast_geometricPoint (geometricPointMap f.hom x) hn)
  exact (map_natCast (((BigFppfOver.toScheme B S hS).obj T).presheaf.germ ⊤ _ ht).hom n).symm ▸ h

/-- A ring in which the positive integers are invertible receives a homomorphism from `ℚ`. -/
theorem nonempty_ringHom_rat {R : Type*} [CommRing R] (h : ∀ n : ℕ, 0 < n → IsUnit (n : R)) :
    Nonempty (ℚ →+* R) := by
  refine ⟨IsLocalization.lift (M := nonZeroDivisors ℤ) (g := Int.castRingHom R) fun m ↦ ?_⟩
  have hm : (m : ℤ) ≠ 0 := nonZeroDivisors.ne_zero m.2
  obtain h' | h' := Int.natAbs_eq (m : ℤ) <;> rw [h'] <;>
    simpa using h _ (Int.natAbs_pos.2 hm)

/-- If `X` is over `ℚ`, then a scheme with a morphism to `X`, étale or not, has a morphism to
`Spec ℚ`, for `ℚ` in the universe of the schemes. -/
theorem IsOverRat.nonempty_hom (hX : IsOverRat X) {T : BigFppfOver B S hS}
    (f : yonedaSpace B S hS T ⟶ X) :
    Nonempty ((BigFppfOver.toScheme B S hS).obj T ⟶ Spec (.of (ULift.{u} ℚ))) := by
  obtain ⟨φ⟩ := nonempty_ringHom_rat fun n hn ↦ hX.isUnit_natCast f (n := n) hn
  exact ⟨Scheme.toSpecΓ _ ≫ Spec.map (CommRingCat.ofHom (φ.comp ULift.ringEquiv.toRingHom))⟩

/-- An algebraic space with a morphism to one over `ℚ` is over `ℚ`. -/
theorem IsOverRat.of_hom (hX : IsOverRat X) (f : Y ⟶ X) : IsOverRat Y :=
  fun _ a _ _ hn ↦ hX.isUnit_natCast (a ≫ f) hn

/-- The spectrum of a field of characteristic zero is over `ℚ`, with every morphism to the base. -/
theorem isOverRat_fieldSpace {k : Type u} [Field k] [CharZero k] {hk : B.Contains (Spec (.of k))}
    {σ : Spec (.of k) ⟶ S} : IsOverRat (fieldSpace hS hk σ) := by
  intro U a _ n hn
  have h : IsUnit (n : k) := (Nat.cast_ne_zero.2 hn.ne').isUnit
  let g : (BigFppfOver.toScheme B S hS).obj U ⟶ Spec (.of k) :=
    (BigFppfOver.toScheme B S hS).map (yoneda.preimage a.hom)
  let φ : k →+* Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
    g.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom
  exact map_natCast φ n ▸ h.map φ

/-- An algebraic space with a morphism over the base to the spectrum of a field of characteristic
zero, for example of `ℚ`, is over `ℚ`. -/
theorem isOverRat_of_hom_fieldSpace {k : Type u} [Field k] [CharZero k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} (q : X ⟶ fieldSpace hS hk σ) :
    IsOverRat X :=
  isOverRat_fieldSpace.of_hom q

end DCAG.AlgebraicSpace
