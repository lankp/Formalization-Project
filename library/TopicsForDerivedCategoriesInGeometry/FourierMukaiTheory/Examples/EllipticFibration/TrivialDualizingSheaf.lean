/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPointIso
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.OpenLocus
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.EtaleCharts
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingComplexBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingComplexOverFieldClauses
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.Locality
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.OverAField
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.DualizingInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.CohenMacaulay
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexModelIndependence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.RegularShiftedInvertible
public import Preliminaries.Categories.Monoidal.InvertibleObjectDual
public import Preliminaries.Categories.Monoidal.InvertibleTransport
public import SchemeTheory.AlgebraicCurves.GeometricallyReducedCohenMacaulay
public import SchemeTheory.AlgebraicCurves.VanishingResults.AutomaticProperties
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.FibrationBaseChange

/-!
# The elliptic fibration `Y ×_k Y ⟶ Y` of a genus one curve with trivial dualizing sheaf

Let `Y` be a proper, geometrically integral curve of genus one over a field `k` whose dualizing
sheaf is trivial.  Then `Y` is Gorenstein, the projection `Y ×_k Y ⟶ Y` is an elliptic fibration,
and its fibre over every morphism `Spec L ⟶ Y` from the spectrum of a field is a projective
geometrically integral curve of genus one over `L` with trivial dualizing sheaf.

## Main results

* `isGorenstein_of_isDualizingComplex_singleFunctor_unit`: a locally Noetherian scheme whose
  structure sheaf, placed in some degree, is a dualizing complex is Gorenstein.
* `IsGenusOneCurve.isGorenstein_of_isTrivial`: a proper geometrically integral curve of genus one
  with trivial dualizing sheaf is Gorenstein.
* `IsGenusOneCurve.fibre_pullback_snd`: the fibres of `Y ×_k Y ⟶ Y` over field-valued points.
* `isEllipticFibration_schemeSpaceMap`: a proper Gorenstein geometrically integral curve of genus
  one over a field, as a morphism of algebraic spaces, is an elliptic fibration.
* `isEllipticFibration_pullback_snd_schemeSpaceMap`: `Y ×_k Y ⟶ Y` is an elliptic fibration.

## References

* [GL26, Example 11.3]
* [Stacks Project, Tags 0A26, 0BFQ, 0BY9, 0C03, 0FD2, 0FVZ, 0FW1]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.SheafOfModules (IsTrivial)
open DCAG.HQuasiProjectiveDimensionOne
  (isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one)

namespace DCAG.Examples.Elliptic

universe u

/-! ### Trivial dualizing sheaf and Gorenstein curves -/

section Standard

attribute [local instance high] HasDerivedCategory.standard

/-- A locally Noetherian scheme whose structure sheaf, placed in some degree `n`, is a dualizing
complex is Gorenstein: the complex `𝒪_X[0]` is then dualizing, and it is invertible in `D(𝒪_X)`
(Stacks 0BFQ). -/
theorem isGorenstein_of_isDualizingComplex_singleFunctor_unit {X : Scheme.{u}}
    [IsLocallyNoetherian X] (n : ℤ)
    (h : DCAG.Duality.IsDualizingComplex ((DerivedCategory.singleFunctor X.Modules n).obj
      (SheafOfModules.unit X.ringCatSheaf))) : AlgebraicGeometry.IsGorenstein X := by
  have h₀ : DCAG.Duality.IsDualizingComplex ((DerivedCategory.singleFunctor X.Modules 0).obj
      (SheafOfModules.unit X.ringCatSheaf)) :=
    DCAG.Duality.isDualizingComplex_of_iso
      (((DerivedCategory.singleFunctors X.Modules).shiftIso n 0 n (add_zero n)).app _)
      (DCAG.Duality.isDualizingComplex_shift h n)
  refine (DCAG.Duality.isGorenstein_iff_isInvertible_dualizingComplex _ h₀).2 ?_
  let := Scheme.Modules.derivedMonoidal X
  exact MonoidalCategory.isInvertible_of_iso
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf)
    MonoidalCategory.isInvertible_unit

end Standard

variable {k : Type u} [Field k] {Z : Scheme.{u}} {π : Z ⟶ Spec (.of k)}

section LocallySmall

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- The dualizing complex of a proper geometrically integral curve of genus one over a field is
its dualizing sheaf placed in degree `-1`: the curve is Cohen–Macaulay and equidimensional
(Stacks 0FVZ). -/
theorem IsGenusOneCurve.nonempty_dualizingComplex_iso_singleFunctor (hπ : IsGenusOneCurve π)
    [IsProper π] :
    Nonempty ((DCAG.Duality.dualizingComplexOverField π).obj ≅
      (DerivedCategory.singleFunctor Z.Modules (-1)).obj
        (DCAG.Duality.dualizingSheafOverField π)) := by
  have := hπ.isIso_globalSections
  have : GeometricallyIntegral π := hπ.geometricallyIntegral
  have hdim : topologicalKrullDim Z = 1 := hπ.topologicalKrullDim_eq_one
  rw [DCAG.Duality.dualizingSheafOverField_eq_relativeDualizingModule π hdim]
  exact ⟨DCAG.Duality.relativeDualizingComplexIsoShiftOfIsProper π
      (isCohenMacaulay_of_geometricallyReduced_of_topologicalKrullDim_le_one π hdim.le)
      (equidimensional_of_isIso_globalSections_of_dimension_one k π hdim) 1
      (by exact_mod_cast hdim) ≪≫
    ((DerivedCategory.singleFunctors Z.Modules).shiftIso 1 (-1) 0 (by lia)).app _⟩

/-- **A genus one curve with trivial dualizing sheaf is Gorenstein**: for a proper geometrically
integral curve `Z` of genus one over a field with `ω_Z ≅ 𝒪_Z`, the dualizing complex is
`𝒪_Z[1]`, which is invertible (Stacks 0BFQ). -/
theorem IsGenusOneCurve.isGorenstein_of_isTrivial (hπ : IsGenusOneCurve π) [IsProper π]
    (hω : IsTrivial Z.presheaf Z.ringCatSheaf.2
      (DCAG.Duality.dualizingSheafOverField π)) : AlgebraicGeometry.IsGorenstein Z := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian π
  obtain ⟨e⟩ := hπ.nonempty_dualizingComplex_iso_singleFunctor
  obtain ⟨i⟩ := hω
  refine isGorenstein_of_isDualizingComplex_singleFunctor_unit (-1)
    ((DCAG.Duality.isDualizingComplex_singleFunctor_model_iff (HasDerivedCategory.standard _)
      (Scheme.Modules.hasDerivedCategory Z) (-1) _).1 ?_)
  exact DCAG.Duality.isDualizingComplex_of_iso
    (e ≪≫ (DerivedCategory.singleFunctor Z.Modules (-1)).mapIso i)
    (DCAG.Duality.isDualizingComplex_dualizingComplexOverField π)

end LocallySmall

/-! ### The fibres of `Y ×_k Y ⟶ Y` -/

/-- A scheme locally of finite type over a field `k` that is Gorenstein stays so after extension
of the field (Stacks 0C03). -/
theorem isGorenstein_of_isPullback {K : Type u} [Field K] [Algebra k K] {W : Scheme.{u}}
    {q : W ⟶ Z} {ρ : W ⟶ Spec (.of K)} [LocallyOfFiniteType π] [AlgebraicGeometry.IsGorenstein Z]
    (sq : IsPullback q ρ π (Spec.map (CommRingCat.ofHom (algebraMap k K)))) :
    AlgebraicGeometry.IsGorenstein W := by
  refine (isGorenstein_iff_of_iso sq.isoPullback).2 ?_
  exact
    { toIsLocallyNoetherian := LocallyOfFiniteType.isLocallyNoetherian (pullback.snd π _)
      isGorensteinLocalRing :=
        isGorensteinLocalRing_stalk_baseChange π K IsGorenstein.isGorensteinLocalRing }

/-- **Example 11.3** (`ex:elliptic_fibrations`), the fibres over a field: let `Z` be a proper
geometrically integral curve of genus one over a field `k` with trivial dualizing sheaf, and
`y : Spec L ⟶ Z` a morphism from the spectrum of a field.  The base change `W ⟶ Spec L` of
`Z ×_k Z ⟶ Z` along `y` is proper, with `H⁰(W, 𝒪_W) = L`, Gorenstein, projective, geometrically
integral of dimension one and genus one, and has trivial dualizing sheaf.

Source statement: "Consequently, the base change of $Y\times_k Y$ over
$\operatorname{Spec}(L)\to Y$ is projective, geometrically integral, of Krull dimension one, genus
one, and with trivial dualizing sheaf." -/
@[paper GL26 "ex:elliptic_fibrations" "field, fibres"]
theorem IsGenusOneCurve.fibre_pullback_snd (hπ : IsGenusOneCurve π) [IsProper π]
    (hω : IsTrivial Z.presheaf Z.ringCatSheaf.2
      (DCAG.Duality.dualizingSheafOverField π))
    {L : Type u} [Field L] {y : Spec (.of L) ⟶ Z} {W : Scheme.{u}} {q : W ⟶ pullback π π}
    {ρ : W ⟶ Spec (.of L)} (sq : IsPullback q ρ (pullback.snd π π) y) :
    ∃ _ : IsProper ρ, IsIso ((Scheme.ΓSpecIso (.of L)).inv ≫ ρ.appTop) ∧
      AlgebraicGeometry.IsGorenstein W ∧ IsProjectiveMorphism ρ ∧ IsGenusOneCurve ρ ∧
        IsTrivial W.presheaf W.ringCatSheaf.2
          (DCAG.Duality.dualizingSheafOverField ρ) := by
  -- `W` is the base change of `Z` along `L / k`
  let : Algebra k L := (Spec.preimage (y ≫ π)).hom.toAlgebra
  have hL : Spec.map (CommRingCat.ofHom (algebraMap k L)) = y ≫ π := Spec.map_preimage _
  have sqL : IsPullback (q ≫ pullback.fst π π) ρ π
      (Spec.map (CommRingCat.ofHom (algebraMap k L))) :=
    hL ▸ sq.paste_horiz (.of_hasPullback π π)
  have : GeometricallyIntegral π := hπ.geometricallyIntegral
  have : GeometricallyIntegral ρ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @GeometricallyIntegral) sqL ‹_›
  have : IsProper ρ := isProper_of_isPullback π L _ ρ sqL
  have hG : AlgebraicGeometry.IsGorenstein Z := hπ.isGorenstein_of_isTrivial hω
  have hρ : IsGenusOneCurve ρ := hπ.of_isPullback π L _ ρ sqL
  obtain ⟨i⟩ := hω
  exact ⟨‹_›,
    (isIso_globalSections_iff_geometricallyConnected L ρ).2
      (geometricallyConnected_of_geometricallyIrreducible ρ),
    isGorenstein_of_isPullback sqL,
    isProjectiveMorphism_of_isProper_of_topologicalKrullDim_le_one ρ
      hρ.topologicalKrullDim_eq_one.le,
    hρ,
    ⟨(DCAG.Duality.dualizingSheafOverFieldBaseChangeIso π _ ρ sqL).symm ≪≫
      (Scheme.Modules.pullback _).mapIso i ≪≫ Scheme.Modules.pullbackUnitIso _⟩⟩

/-! ### The elliptic fibration -/

open AlgebraicGeometry.Space DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S}
  {Y : BigFppfOver B S hS}

/-- **A Gorenstein genus one curve is an elliptic fibration over a point**: a proper Gorenstein
geometrically integral curve `Y` of genus one over a field `k`, as a morphism of algebraic spaces
to `Spec k`, is an elliptic fibration. -/
theorem isEllipticFibration_schemeSpaceMap (p : Y ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper ((BigFppfOver.toScheme B S hS).map p)]
    [AlgebraicGeometry.IsGorenstein ((BigFppfOver.toScheme B S hS).obj Y)]
    (hp : IsGenusOneCurve (k := k) ((BigFppfOver.toScheme B S hS).map p)) :
    IsEllipticFibration (schemeSpaceMap p) := by
  have hprop : IsProperHom (schemeSpaceMap p) := (isProper_yoneda_map_iff p).2 ‹_›
  have hN : IsNoetherianSpace (AlgebraicSpace.fieldSpace hS hk σ) :=
    isNoetherianSpace_fieldSpace
  have hfib := isLocallyNoetherian_fiber_of_locallyOfFiniteType
    ((BigFppfOver.toScheme B S hS).map p)
  refine ⟨hN, BaseChange.isNoetherianSpace_of_isProperHom _ hN hprop, hprop,
    (isGorenstein_yoneda_map_iff B S hS _ _ p hfib).2 ⟨inferInstanceAs (Flat (Y := Spec (.of k)) _),
      (isGorenstein_iff_forall_fiber_of_field k _).2 ‹_›⟩, fun t ↦ ?_⟩
  refine ⟨tautological hS hk σ, (pts_fieldSpace_eq hS hk σ t).symm,
    fibreIsScheme_iff_exists_isPullback.2 ⟨Y, p, 𝟙 _, ?_, hp⟩⟩
  have sq {Z : AlgebraicSpaces B S hS} (q : schemeSpace Y ⟶ Z) (x : Z ⟶ Z) (h : x = 𝟙 Z) :
      IsPullback (𝟙 _) q q x := h ▸ .id_horiz q
  exact sq (schemeSpaceMap p) _ hom_tautological

/-- **Example 11.3** (`ex:elliptic_fibrations`), over a field: let `p : Y ⟶ Spec k` be a proper
geometrically integral curve of genus one over a field `k` with trivial dualizing sheaf.  Then
the projection `Y ×_k Y ⟶ Y` is an elliptic fibration.

Source statement: "Let $k$ be a field. Consider a proper geometrically integral $1$-dimensional
$k$-scheme $Y$ of genus one with trivial dualizing sheaf. Then the canonical morphism $Y\times_k Y
\to Y$ is an elliptic fibration." -/
@[paper GL26 "ex:elliptic_fibrations" "field"]
theorem isEllipticFibration_pullback_snd_schemeSpaceMap (p : Y ⟶ AlgebraicSpace.fieldObject hS hk σ)
    [IsProper (Y := Spec (.of k)) ((BigFppfOver.toScheme B S hS).map p)]
    (hp : IsGenusOneCurve (k := k) ((BigFppfOver.toScheme B S hS).map p))
    (hω : IsTrivial ((BigFppfOver.toScheme B S hS).obj Y).presheaf
      ((BigFppfOver.toScheme B S hS).obj Y).ringCatSheaf.2
      (DCAG.Duality.dualizingSheafOverField (k := k) ((BigFppfOver.toScheme B S hS).map p))) :
    IsEllipticFibration (pullback.snd (schemeSpaceMap p) (schemeSpaceMap p)) :=
  have := hp.isGorenstein_of_isTrivial hω
  (isEllipticFibration_schemeSpaceMap p hp).pullback_snd_self

end DCAG.Examples.Elliptic
