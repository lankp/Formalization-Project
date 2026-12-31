/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Basic
public import SchemeTheory.Descent.SchemeProperty.Regular
public import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineGenerator
public import TopicsForDerivedCategoriesInGeometry.Perfectness.ClosedPoints
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BoundedCoherentScheme
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedPerfectPseudoCoherentTransport
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularBoundedCoherentPerfect

/-!
# Bounded coherent objects on a regular algebraic space are perfect

On a quasi-compact regular algebraic space $X$, every object of $D^b_{coh}(X)$ (a bounded,
pseudo-coherent object of $D_{qc}(\mathcal{O}_X)$) is perfect.  This is the forward half of
[Stacks, Tag 0FDC], carried over from schemes to algebraic spaces.

## Main results

* `DCAG.Perfectness.isRegularRing_of_isRegularSpace`: an affine scheme étale over a
  regular algebraic space has a regular ring of functions.
* `DCAG.Perfectness.isPerfect_chartSections`: over an affine étale chart with regular ring of
  functions $A$, the derived sections of $E \in D^b_{coh}(X)$ are a perfect object of $D(A)$.
* `DCAG.Perfectness.perf_pull_of_isPerfect_chartSections`: if these derived sections are perfect, so
  is $\mathbf{L}u^*E$.
* `DCAG.Perfectness.dbCoh_le_perf_of_isAffineSpace`: the inclusion below for an affine space.
* `DCAG.Perfectness.dbCoh_le_perf_of_isRegularSpace`: $D^b_{coh}(X) \subseteq
  \mathrm{Perf}(X)$ for $X$ quasi-compact and regular.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 066E, 066Z, 0FDC.
* [GL26], Lemma 3.5.

## Tags

perfect complex, regular algebraic space, bounded coherent, pseudo-coherent
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Perfectness

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The ring of functions of an affine scheme étale over a regular algebraic space is regular. -/
theorem isRegularRing_of_isRegularSpace {X : AlgebraicSpaces B S hS} (hreg : IsRegularSpace X)
    (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (g : yoneda.obj T ⟶ X.1)
    (hg : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) g) :
    IsRegularRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
  (isRegular_iff_isRegularRing_appTop _).1
    ((exists_atlas_iff_forall_etale B S hS X.1 _ X.2).1 hreg T g hg)

section Chart

variable {X : AlgebraicSpaces B S hS} (U : SmallEtale B S hS X.1) [IsAffine (chartScheme U)]

/-- Over an affine chart with regular ring of functions, the derived sections of a bounded
pseudo-coherent object with quasi-coherent cohomology are perfect (Stacks 066E, 066Z). -/
theorem isPerfect_chartSections [IsRegularRing Γ(chartScheme U, ⊤)] {E : D B S hS X}
    (hE : DbCoh X E) : DCAG.Perfect.IsPerfect (AlgebraicSpace.chartSections U E) := by
  obtain ⟨⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hq⟩, hpc⟩ := hE
  have hK := isPseudoCoherent_chartSections U E hq hpc
  have hfin := ((DCAG.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    (AlgebraicSpace.chartSections U E) 0 Γ(chartScheme U, ⊤)).2.1.1 hK).2
  refine (DCAG.Perfect.isPerfectModule_iff_finite_and_isPerfect_iff_bounded_finiteCohomology
    (R := Γ(chartScheme U, ⊤))).2 _ |>.2 ⟨⟨a, ?_⟩, ⟨b, ?_⟩, hfin⟩
  · rw [DerivedCategory.isGE_iff]
    exact fun n hn ↦ isZero_homology_chartSections U E hq n (ha n hn)
  · rw [DerivedCategory.isLE_iff]
    exact fun n hn ↦ isZero_homology_chartSections U E hq n (hb n hn)

/-- If the derived sections of `E ∈ D_qc(X)` over an affine chart `u : U ⟶ X` are perfect, then
`Lu^*E` is perfect: it is the object associated to its derived sections. -/
theorem perf_pull_of_isPerfect_chartSections {E : D B S hS X} (hE : Dqc X E)
    (hK : DCAG.Perfect.IsPerfect (AlgebraicSpace.chartSections U E)) :
    Perf _ ((pull (representedChartToSpace X U)).obj E) := by
  have hT : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :=
    ‹IsAffine (chartScheme U)›
  let ι := representedChartToSpace X U
  have hι := isEtale_representedChartToSpace X U
  let F := (etaleModulePullback.{u, u} B S hS ι hι).mapDerivedCategory.obj E
  let e₁ : (pull ι).obj E ≅ F := (smallEtaleDerivedModulePullbackIsoEtale B S hS ι hι).app E
  have hF : QcohDerived B S hS _ F := (QcohDerived B S hS _).prop_of_iso e₁
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS ι E hE)
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS
    ((SmallEtale.toOver B S hS X.1).obj U) F hF
  let e₂ : F ≅ (representedAffineDerivedAssociated B S hS _).obj
    (AlgebraicSpace.chartSections U E) :=
    (asIso ((representedAffineDerivedAdjunction B S hS _).counit.app F)).symm
  exact RingedSite.IsPerfect.of_iso _
    (isPerfect_representedAffineDerivedAssociated_obj B S hS _ _ hK) (e₁ ≪≫ e₂).symm

end Chart

/-- **Bounded coherent objects on a regular algebraic space are perfect.**  For a quasi-compact
regular algebraic space $X$, every object of $D^b_{coh}(X)$ is perfect.  For an étale presentation
$s : U \to X$ with $U$ affine, $U$ is a regular scheme, so $\mathbf{L}s^*E$ is perfect for $E \in
D^b_{coh}(X)$ ([Stacks, Tag 0FDC]), and so is $E$ ([GL26, Lemma 3.5]). -/
theorem dbCoh_le_perf_of_isRegularSpace {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hreg : IsRegularSpace X) :
    DbCoh X ≤ Perf X := by
  intro E hE
  obtain ⟨T, c, hT, hsurj, het⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS X.1 X.2).1 hXqc
  let s : schemeSpace T ⟶ X := ObjectProperty.homMk c
  have hU : IsRegular ((BigFppfOver.toScheme B S hS).obj T) :=
    (exists_atlas_iff_forall_etale B S hS X.1 _ X.2).1 hreg T c
      ((isEtale_iff_presheaf_of_yoneda B S hS c).1 het)
  have := isLocallyNoetherian_of_isRegular hU
  have : _root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T) := {}
  let F : (DbCoh (schemeSpace T)).FullSubcategory :=
    ⟨(pull s).obj E, dbCoh_pull (isFlat_of_isEtale B S hS het) hE⟩
  let K := (boundedCoherentAssociated T).objPreimage F
  refine perf_of_perf_pull_of_etale_surjective s het
    ((presheafSurjective_iff_isSurjective_yoneda B S hS X.1 X.2 T c).1 hsurj) E ?_
  exact RingedSite.IsPerfect.of_iso _ (isPerfect_representedDerivedAssociatedModule B S hS T K.obj
    (DCAG.AlgebraicGeometry.PerfectCohomology.isPerfect_of_isBoundedCoherent_of_isRegular hU _
      K.property)) ((DbCoh (schemeSpace T)).ι.mapIso
        ((boundedCoherentAssociated T).objObjPreimageIso F))

/-- For an affine regular algebraic space $X = \operatorname{Spec}(R)$, every object `E` of
$D^b_{coh}(X)$ is perfect: $\mathbf{R}\Gamma(X, E)$ is bounded with finite cohomology over the
regular ring $R$, so it is perfect ([Stacks, Tag 066Z]). -/
theorem dbCoh_le_perf_of_isAffineSpace {X : AlgebraicSpaces B S hS}
    (hX : IsAffineSpace B S hS X.1) (hreg : IsRegularSpace X) : DbCoh X ≤ Perf X := by
  intro E hE
  obtain ⟨T, hT, ⟨i⟩⟩ := hX
  let e := i.symm
  have het : IsEtale B S hS e.hom := isEtale_of_isIso B S hS e.hom
  let U : SmallEtale B S hS X.1 :=
    ⟨CostructuredArrow.mk e.hom, isEtaleChart_of_isEtale B S hS e.hom het⟩
  have : IsAffine (chartScheme U) := hT
  have : IsRegularRing Γ(chartScheme U, ⊤) :=
    isRegularRing_of_isRegularSpace hreg T e.hom ((isEtale_iff_presheaf_of_yoneda B S hS _).1 het)
  exact perf_of_perf_pull_of_etale_surjective _ (isEtale_representedChartToSpace X U)
    (isSurjective_of_isIso B S hS e.hom) E
    (perf_pull_of_isPerfect_chartSections U hE.1.2 (isPerfect_chartSections U hE))

/-- **Example 2.1** (`ex:regular_ring`).  On an affine regular algebraic space `X` the structure
sheaf finitely builds the bounded coherent objects:
$\langle \mathcal{O}_X \rangle = D^b_{coh}(X)$, the thick envelope being taken in `D(𝒪_X)`.

Source statement ([GL26b]): Let $X=\operatorname{Spec}(R)$ where $R$ is a regular ring.  Then
$\langle \mathcal{O}_X \rangle = D^b_{\operatorname{coh}}(X)$.  See [Tag 066Z] and
[Nee92, Lemma 1.2].

Source statement ([GL26]): Let $X=\operatorname{Spec}(R)$ where $R$ is a regular ring.  Then
$\langle \mathcal{O}_X \rangle = D^b_{\operatorname{coh}}(X)$.  [...]

The second claim of the example in [GL26] is `triangEnvelope_singleton_eq_perf_inf_dbCohSupported`
(`library/TopicsForDerivedCategoriesInGeometry/Perfectness/AffineThickSubcategory.lean`).

The statement is for any affine regular algebraic space; the printed $X = \operatorname{Spec}(R)$
is `triangEnvelope_structureObj_eq_dbCoh_yonedaSpace`.  It combines
$\langle \mathcal{O}_X \rangle = \operatorname{Perf}(X)$ on an affine space
(`triangEnvelope_structureObj_eq_perf`, [Nee92, Lemma 1.2], obtained from Stacks 0GFC, 09SR and
09M8) with $\operatorname{Perf}(X) = D^b_{coh}(X)$ on an affine regular space
(`dbCoh_le_perf_of_isAffineSpace`, [Stacks, Tag 066Z], and
`DCAG.Perfectness.perf_le_dbCoh`). -/
@[paper GL26b "ex:regular_ring", paper GL26 "ex:regular_ring" "(first claim)"]
theorem triangEnvelope_structureObj_eq_dbCoh {X : AlgebraicSpaces B S hS}
    (hX : IsAffineSpace B S hS X.1) (hreg : IsRegularSpace X) :
    (ObjectProperty.singleton (IntegralTransform.structureObj X)).triangEnvelope = DbCoh X := by
  rw [triangEnvelope_structureObj_eq_perf hX]
  exact le_antisymm (perf_le_dbCoh hX.isQuasiCompactSpace)
    (dbCoh_le_perf_of_isAffineSpace hX hreg)

/-- **Example 2.1** (`ex:regular_ring`) as printed: for an object `T` of the site with
$T = \operatorname{Spec}(R)$ affine and $R = \Gamma(T, \mathcal{O}_T)$ regular, the structure
sheaf of the represented algebraic space finitely builds its bounded coherent objects. -/
theorem triangEnvelope_structureObj_eq_dbCoh_yonedaSpace (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsRegularRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] :
    (ObjectProperty.singleton (IntegralTransform.structureObj
      (yonedaSpace B S hS T))).triangEnvelope =
      DbCoh (yonedaSpace B S hS T) :=
  triangEnvelope_structureObj_eq_dbCoh (isAffineSpace_yoneda B S hS T inferInstance)
    (hasEtaleLocalProperty_of_representable B S hS _ (fun T : Scheme.{u} ↦ IsRegular T) T
      (Iso.refl _)
      ((isRegular_iff_isRegularRing_appTop _).2 inferInstance))

end DCAG.Perfectness
