/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteSchemeCoverChartSquares
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.FiniteSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Perfect.SquareZeroQuotient
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedCohomologyGrowth
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveBundle.Flat
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.ConstructionsOfSchemes.TwistInvertibleOverBase.Basic
public import SchemeTheory.Schemes.ResidueField
public import SchemeTheory.Varieties.NumericalIntersections.PositivityZeroDim
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic

/-!
# Projective space over a field

Let `Y` be a proper scheme of positive dimension over a field `k`.  Then `Y ⟶ Spec k` is proper and
not finite, and for an affine closed subscheme `W` of `Y`, as a closed point, the composite
`W ⟶ Y ⟶ Spec k` is finite.  The direct image of `𝒪_W` is a nonzero object of `Dᵇ_coh(Y)` with
support in `W`.  An example is `ℙⁿ` for `n ≥ 1`, which has dimension `n` and carries the invertible
module `𝒪(1)`.

## Main definitions

* `DCAG.Examples.closedSubschemeι`: the inclusion of a closed subscheme `W` of `Y`, as a
  morphism of algebraic spaces.

## Main results

* `DCAG.Examples.not_isFinite_overFieldHom` and
  `DCAG.Examples.isFinite_closedSubschemeι_comp`: `Y ⟶ Spec k` is not finite, and
  `W ⟶ Y ⟶ Spec k` is.
* `DCAG.Examples.dbCohSupported_push_closedSubschemeι`: the direct image of `𝒪_W`.
* `DCAG.Examples.exists_isClosedImmersion_fromSpecResidueField`: `Y` has a closed point.
* `DCAG.Examples.topologicalKrullDim_projectiveSpaceOver` and
  `DCAG.Examples.projectiveSpaceOver_properties`: the dimension of `ℙⁿ`, and `𝒪` and `𝒪(1)`.

### Hypotheses shown to hold together

* [Lan26k, Lemmas 4.2 and 4.3] and [Lan26g, Lemma 3.2]: a closed immersion `p : W ⟶ Y` whose image
  supports a nonzero object of `Dᵇ_coh(Y)`, and a proper morphism `q : Y ⟶ T` that is not finite
  with `p ≫ q` finite.
* [Lan26l, Lemma 5.4]: a proper scheme over a field, an invertible module, and an object of
  `Dᵇ_coh(X)` with support of dimension `d`, for every `d`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemmas 4.2 and 4.3.
* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Lemma 3.2.
* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 5.4.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry (yonedaSpace)
open DCAG.AlgebraicSpace DCAG.BaseChange

namespace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
/-- A scheme of positive dimension over a field is not finite over the field. -/
theorem not_isFinite_of_topologicalKrullDim_pos {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) (hY : 0 < topologicalKrullDim Y) :
    ¬ _root_.AlgebraicGeometry.IsFinite f := fun _ ↦
  have : IsLocallyArtinian Y := .of_locallyQuasiFinite f
  hY.not_ge (topologicalKrullDim_zero_of_discreteTopology Y)

/-- The projective space `ℙⁿ` over a field has dimension `n`. -/
theorem topologicalKrullDim_projectiveSpaceOver (k : Type u) [Field k] (n : ℕ) :
    topologicalKrullDim (projectiveSpaceOver n (Spec (.of k))) = n := by
  let e := (DCAG.AlgebraicGeometry.ProjBaseChange.polynomialComparison k n).iso
  rw [IsHomeomorph.topologicalKrullDim_eq _ e.hom.homeomorph.isHomeomorph]
  simpa using DCAG.ProjectiveSpace.topologicalKrullDim_proj_fin k (r := n + 1) n.succ_pos

/-- The projective space `ℙⁿ` over a field `k`, with `L = 𝒪(1)` and `E = 𝒪`: the support of `E`
has dimension `n`. -/
theorem projectiveSpaceOver_properties (k : Type u) [Field k] (n : ℕ) :
    let X := projectiveSpaceOver n (Spec (.of k))
    let E := (DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf)
    IsProper (X ↘ Spec (.of k)) ∧
      DCAG.Ample.IsInvertibleModule X
        (DCAG.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n (Spec (.of k))) ∧
      boundedCoherentDerived X E ∧ topologicalKrullDim (Scheme.Modules.derivedSupp E) = n := by
  intro X E
  refine ⟨inferInstance, inferInstance, ?_, ?_⟩
  · refine ⟨⟨⟨0, fun j h ↦ DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ h.ne'⟩,
      ⟨0, fun j h ↦ DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ h.ne⟩⟩, fun j ↦ ?_⟩
    obtain rfl | h := eq_or_ne j 0
    · have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
      have := isWeakSerreClass_coherentModules X
      exact ObjectProperty.prop_of_iso (P := fun M : X.Modules ↦ M.IsCoherent)
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso X.Modules 0).app _).symm
        (DCAG.AlgebraicGeometry.CoherenceCriteria.structureSheaf_isCoherent _)
    · exact AlgebraicGeometry.SheafOfModules.isCoherent_of_isZero
        (DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ h.symm)
  · rw [show Scheme.Modules.derivedSupp E = Set.univ from
      (Scheme.Modules.derivedSupp_singleFunctor_obj _).trans (supp_unit_eq_univ X)]
    exact (IsHomeomorph.topologicalKrullDim_eq _
      (Homeomorph.Set.univ X).isHomeomorph).trans (topologicalKrullDim_projectiveSpaceOver k n)

section Spaces

/-- A nonempty proper scheme over a field has a closed point `y`, and `Spec κ(y) ⟶ Y` is a closed
immersion. -/
theorem exists_isClosedImmersion_fromSpecResidueField {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] [Nonempty Y] :
    ∃ y : Y, IsClosedImmersion (Y.fromSpecResidueField y) := by
  have : CompactSpace Y := QuasiCompact.compactSpace_of_compactSpace f
  obtain ⟨y, -, hy⟩ := isClosed_univ.exists_closed_singleton (S := (Set.univ : Set Y))
    Set.univ_nonempty
  exact ⟨y, Scheme.isClosedImmersion_fromSpecResidueField hy⟩

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k))
  [IsProper f] {W : Scheme.{u}} (i : W ⟶ Y) [IsClosedImmersion i]

variable (hS) in
/-- A closed subscheme `W` of a proper scheme `Y` over `k`, as an object of the site over `S`. -/
def closedSubschemeObject : BigFppfOver B S hS :=
  BigFppfOver.siteObjectOver B S hS (overFieldObject hS hk σ f)
    (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact i
      (overFieldObject hS hk σ f).left.property) i

variable (hS) in
/-- The inclusion of a closed subscheme, as a morphism of the site. -/
def closedSubschemeSiteHom :
    closedSubschemeObject hS hk σ f i ⟶ overFieldObject hS hk σ f :=
  Over.homMk ⟨i⟩ rfl

variable (hS) in
/-- The inclusion of a closed subscheme, as a morphism of algebraic spaces. -/
def closedSubschemeι : yonedaSpace B S hS (closedSubschemeObject hS hk σ f i) ⟶
    yonedaSpace B S hS (overFieldObject hS hk σ f) :=
  representedSpaceMap B S hS (closedSubschemeSiteHom hS hk σ f i)

/-- The inclusion of a closed subscheme is a closed immersion of algebraic spaces. -/
theorem isClosedImmersion_closedSubschemeι :
    Space.IsClosedImmersion B S hS (closedSubschemeι hS hk σ f i).hom :=
  (BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    (@_root_.AlgebraicGeometry.IsClosedImmersion.{u}) (closedSubschemeSiteHom hS hk σ f i)).2
    (inferInstanceAs (_root_.AlgebraicGeometry.IsClosedImmersion i))

/-- Let `Y` be a proper scheme over a field `k` and `W` an affine closed subscheme.  Then
`W ⟶ Y ⟶ Spec k` is finite. -/
theorem isFinite_closedSubschemeι_comp [IsAffine W] :
    Space.IsFinite B S hS (closedSubschemeι hS hk σ f i ≫ overFieldHom hS hk σ f).hom := by
  have h := (isFinite_yoneda_map_iff B S hS
    (closedSubschemeSiteHom hS hk σ f i ≫ overFieldSiteHom hS hk σ f)).2
    (IsFinite.iff_isProper_and_isAffineHom.2
      ⟨inferInstanceAs (IsProper (i ≫ f)), inferInstanceAs (IsAffineHom (i ≫ f))⟩)
  rwa [Functor.map_comp] at h

/-- The structure morphism of a proper scheme of positive dimension over a field is not a finite
morphism of algebraic spaces. -/
theorem not_isFinite_overFieldHom (hY : 0 < topologicalKrullDim Y) :
    ¬ Space.IsFinite B S hS (overFieldHom hS hk σ f).hom := fun h ↦
  not_isFinite_of_topologicalKrullDim_pos f hY
    ((isFinite_yoneda_map_iff B S hS (overFieldSiteHom hS hk σ f)).1 h)

/-- The direct image of `𝒪_W` is a nonzero object of `Dᵇ_coh(Y)` supported on the nonempty closed
subscheme `W`. -/
theorem dbCohSupported_push_closedSubschemeι [IsAffine W] [Nonempty W] :
    DbCohSupported _ (Set.range (ptsMap (closedSubschemeι hS hk σ f i)))
      ((push (closedSubschemeι hS hk σ f i)).obj (IntegralTransform.structureObj _)) ∧
    ¬ IsZero ((push (closedSubschemeι hS hk σ f i)).obj (IntegralTransform.structureObj _)) := by
  have hYN := isNoetherianSpace_of_isProperHom (overFieldHom hS hk σ f)
    AlgebraicSpace.isNoetherianSpace_fieldSpace
    (isProperHom_overFieldHom hk σ f)
  have hi := isClosedImmersion_closedSubschemeι (hS := hS) hk σ f i
  have hW : IsNoetherianSpace
      (yonedaSpace B S hS (closedSubschemeObject hS hk σ f i)) :=
    isNoetherianSpace_of_isProperHom (closedSubschemeι hS hk σ f i) hYN
      (isProper_of_isClosedImmersion B S hS (yonedaSpace B S hS _).2
        (yonedaSpace B S hS _).2 _ hi)
  have hd := Elliptic.dbCoh_structureObj
    (yonedaSpace B S hS (closedSubschemeObject hS hk σ f i))
  refine ⟨triangEnvelope_map_push_dbCoh_le hYN _ hi _
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.prop_map_obj _ _ hd)), fun h ↦ ?_⟩
  have h0 := AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom _
    (AlgebraicSpace.isQuasiAffineHom_of_isAffineHom _
      (isFinite_of_isClosedImmersion B S hS _ hi).isAffineHom)
    hW.1 hW.2.1 hYN.2.1 _ hd.1.2 h
  have : Nontrivial Γ((BigFppfOver.toScheme B S hS).obj (closedSubschemeObject hS hk σ f i), ⊤) :=
    inferInstanceAs (Nontrivial Γ(W, ⊤))
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (closedSubschemeObject hS hk σ f i)) :=
    inferInstanceAs (IsAffine W)
  exact SheafHomBaseChangeCounterexample.not_isZero_unit
    (U' := closedSubschemeObject hS hk σ f i) (IsZero.of_full_of_faithful_of_isZero
      (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS _ _) 0) _ h0)

end Spaces

end DCAG.Examples
