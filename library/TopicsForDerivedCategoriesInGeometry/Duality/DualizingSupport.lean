/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineFromQuasiAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NoetherianOfFiniteTypeOverIntegers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSup
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.RepresentedStalk
public import TopicsForDerivedCategoriesInGeometry.Duality.DualizingComplex
public import TopicsForDerivedCategoriesInGeometry.Duality.DualizingComplexOverField
public import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriekNatural
public import TopicsForDerivedCategoriesInGeometry.Duality.Nagata
public import TopicsForDerivedCategoriesInGeometry.Duality.ShriekCharts
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.DplusCoh

/-!
# The support of the dualizing complex of an algebraic space over a field

Let `f : X ⟶ Spec k` be a separated morphism of finite type from an algebraic space to the spectrum
of a field.  On an étale chart `U` of `X` by an affine scheme,
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ restricts to a dualizing complex of `U`.  Hence its
support is $|X|$.

## Main results

* `DCAG.Duality.nonempty_pull_upperShriek_fieldSpace_iso`: the restriction to a chart.
* `DCAG.Duality.isDualizingOnRepresented_pull_upperShriek_fieldSpace`: it is dualizing.
* `DCAG.Duality.supp_upperShriek_fieldSpace`: the support.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Lemma 2.7.
* [GL26, Lemmas 2.19 and 2.21]
* [GL26b, Lemma 3.2]
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AA3, 0A7G.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Duality

open DCAG.IntegralTransform
open DCAG.AlgebraicSpace

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {X : AlgebraicSpaces B S hS}
  {f : X ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- The structure sheaf of the spectrum of a field is a dualizing complex on it. -/
theorem isDualizingOnRepresented_structureQcObj_fieldSpace
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ))] :
    IsDualizingOnRepresented B S hS (AlgebraicSpace.fieldObject hS hk σ)
      (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ)).obj :=
  have hN := (isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)).2.2
  (isDualizingComplexOnSpace_representedSpace_iff hN _).1
    (isDualizingComplexOnSpace_structureQcObj_fieldSpace hN)

variable (hsep : IsSeparated B S hS f.hom) (hft : IsFiniteType B S hS f.hom)
  (c : Compactification f) {U : BigFppfOver B S hS}
  (hU : IsAffine ((BigFppfOver.toScheme B S hS).obj U)) {a : Space.yonedaSpace B S hS U ⟶ X}
  (ha : IsEtale B S hS a.hom)

include hsep hft hU ha

/-- Let `f : X ⟶ Spec k` be separated and of finite type, and `a : U ⟶ X` an étale morphism from an
affine scheme.  Then `X` and `U` are Noetherian, `a` is separated, and `f_U = f ∘ a` is separated
and of finite type. -/
theorem isSeparated_and_isFiniteType_comp_of_isEtale :
    IsNoetherianSpace X ∧
      IsNoetherianSpace (Space.yonedaSpace B S hS U) ∧
      IsSeparated B S hS a.hom ∧ IsSeparated B S hS (a ≫ f).hom ∧
        IsFiniteType B S hS (a ≫ f).hom := by
  have hX : IsNoetherianSpace X :=
    isNoetherian_of_isFiniteType_of_isQuasiSeparated B.contains_terminal X.2
      (AlgebraicSpace.fieldSpace hS hk σ).2 f.hom hft (isQuasiSeparated_of_isSeparated B S hS hsep)
      isNoetherianSpace_fieldSpace
  have hU' : IsQuasiCompactSpace B S hS (Space.yonedaSpace B S hS U).1 :=
    isQuasiCompactSpace_yoneda_of_isAffine B S hS _ hU
  have hasep := (AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hX.2.1 U inferInstance
    a).isSeparated
  have hasft : IsFiniteType B S hS a.hom := ⟨isLocallyOfFiniteType_of_isEtale' B S hS _ ha,
    isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hX.2.1 hU' a.hom⟩
  exact ⟨hX, isNoetherian_of_isFiniteType_of_isQuasiSeparated B.contains_terminal
      (Space.yonedaSpace B S hS U).2 X.2 a.hom hasft
        (isQuasiSeparated_of_isSeparated B S hS hasep) hX,
    hasep, isSeparated_comp B S hS a.hom f.hom hasep hsep,
    isFiniteType_comp B S hS (Space.yonedaSpace B S hS U).2 X.2
      (AlgebraicSpace.fieldSpace hS hk σ).2 a.hom f.hom
      hasft
      hft⟩

/-- Let `f : X ⟶ Spec k` be separated and of finite type, `a : U ⟶ X` an étale morphism from an
affine scheme and `f_U = f ∘ a`.  Then
$\mathbf{L}a^*f^!\mathcal{O}_{\operatorname{Spec}(k)} \cong
f_U^!\mathcal{O}_{\operatorname{Spec}(k)}$ for all compactifications defining `f^!` and
`f_U^!` ([GL26, Lemma 2.21], [GL26b, Lemma 3.2]). -/
theorem nonempty_pull_upperShriek_fieldSpace_iso (c' : Compactification (a ≫ f)) :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    Nonempty ((pull a).obj ((upperShriek c hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj ≅
      ((upperShriek c' hk'.1 hk'.2.1).obj
        (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj) := by
  intro hk'
  obtain ⟨hX, hU', hasep, -, -⟩ := isSeparated_and_isFiniteType_comp_of_isEtale hsep hft hU ha
  have hO := Reflexivity.structureQcObj_mem_dplusCoh hk'
  obtain ⟨ca⟩ := nonempty_compactification a hX.1 hX.2.1 hasep
    ⟨isLocallyOfFiniteType_of_isEtale' B S hS _ ha,
      isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hX.2.1 hU'.1 a.hom⟩
  obtain ⟨e₁⟩ := nonempty_upperShriek_comp_iso hU' hX hk' ca c c'
    (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ)) ⟨hO.1, fun i ↦ (coh_iff.1 (hO.2 i)).1⟩
  obtain ⟨e₂⟩ := nonempty_upperShriek_iso_pullQc_of_isEtale hU' hX hasep ha ca
  exact ⟨((Dqc _).ι.mapIso (e₁ ≪≫ e₂.app _)).symm⟩

/-- In the situation of `nonempty_pull_upperShriek_fieldSpace_iso`, the complex
$\mathbf{L}a^*f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is a dualizing complex on the scheme `U`
(Stacks 0AA3). -/
theorem isDualizingOnRepresented_pull_upperShriek_fieldSpace
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U)] :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    IsDualizingOnRepresented B S hS U ((pull a).obj ((upperShriek c hk'.1 hk'.2.1).obj
      (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj) := by
  intro hk'
  obtain ⟨-, -, -, hUsep, hUft⟩ := isSeparated_and_isFiniteType_comp_of_isEtale hsep hft hU ha
  obtain ⟨g, hg⟩ : ∃ g : U ⟶ AlgebraicSpace.fieldObject hS hk σ,
      (ObjectProperty.homMk (yoneda.map g) :
        Space.yonedaSpace B S hS U ⟶ AlgebraicSpace.fieldSpace hS hk σ) = a ≫ f :=
    ⟨yoneda.preimage (a ≫ f).hom, ObjectProperty.hom_ext _ (yoneda.map_preimage _)⟩
  obtain ⟨c'⟩ := nonempty_compactification (a ≫ f) hk'.1 hk'.2.1 hUsep hUft
  obtain ⟨e⟩ := nonempty_pull_upperShriek_fieldSpace_iso hsep hft c hU ha c'
  refine isDualizingOnRepresented_of_iso e.symm ?_
  have : AlgebraicGeometry.IsNoetherian
      ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    inferInstanceAs (AlgebraicGeometry.IsNoetherian (Spec (.of k)))
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map g) :=
    (holdsOnEveryEtaleChart_yoneda_map_iff B S hS
      isEtaleLocalOnSourceAndTarget_locallyOfFiniteType g).1 (hg ▸ hUft).1
  have : AlgebraicGeometry.IsSeparated ((BigFppfOver.toScheme B S hS).map g) := inferInstance
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (AlgebraicSpace.fieldObject hS hk σ)) :=
    inferInstanceAs (IsAffine (Spec (.of k)))
  revert c' e
  rw [← hg]
  intro c' _
  exact isDualizingOnRepresented_upperShriek_obj g hk' c' _
    isDualizingOnRepresented_structureQcObj_fieldSpace

omit hU ha in
/-- **Lemma 2.7** (`lem:dualizing_support`).  Let `f : X ⟶ Spec k` be a separated morphism of finite
type from an algebraic space to the spectrum of a field.  Then the support of
$f^!\mathcal{O}_{\operatorname{Spec}(k)}$ is $|X|$.

Source statement: $\operatorname{Supp}(f^!\mathcal{O}_{\operatorname{Spec}(k)})=|X|$.

In the source `f` is proper. -/
@[paper Lan26k "lem:dualizing_support"]
theorem supp_upperShriek_fieldSpace :
    let hk' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
    supp X ((upperShriek c hk'.1 hk'.2.1).obj
      (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))).obj =
      Set.univ := by
  intro hk'
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨U, a, hU, ha', w, hw⟩ := exists_affine_etale_chart_at_point B S hS X.1 X.2 x
  let a : Space.yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk a
  have ha : IsEtale B S hS a.hom := (isEtale_iff_presheaf_of_yoneda B S hS _).2 ha'
  obtain ⟨hX, -⟩ := isSeparated_and_isFiniteType_comp_of_isEtale hsep hft hU ha
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj U) :=
    (exists_atlas_iff_forall_etale B S hS X.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T) X.2).1
      hX.2.2 U a.hom ha'
  let ω := (upperShriek c hk'.1 hk'.2.1).obj (structureQcObj (AlgebraicSpace.fieldSpace hS hk σ))
  have h := supp_eq_univ_of_isDualizingOnRepresented
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS a ω.obj ω.property)
    (isDualizingOnRepresented_pull_upperShriek_fieldSpace hsep hft c hU ha)
  exact (supAt_pull_of_isFlat (isFlat_of_isEtale B S hS ha) ω.property hw).1.1 (h ▸ Set.mem_univ w)

end DCAG.Duality
