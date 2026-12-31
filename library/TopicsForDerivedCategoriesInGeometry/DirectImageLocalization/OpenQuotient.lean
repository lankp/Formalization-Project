/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SupportedRestriction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsAffine
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullComp
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenRestriction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Permanence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.PointwiseSupTensor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedPerfectAnnihilator
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Excision
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.ConeSupport
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.OpenSubspace
import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineThickSubcategory
import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
import TriangulatedCategories.VerdierLocalization.AdjunctionLocalization
import TriangulatedCategories.VerdierLocalization.VerdierQuotientEquivalence

/-!
# Restriction to an open subspace with supports

Let `W` be a Noetherian algebraic space, `U` an open subspace and `Z` a closed subset of `|W|`.  The
restriction to `U` identifies the Verdier quotient of `D^b_{coh,Z}(W)` by the complexes supported in
`Z ∩ (|W| ∖ |U|)` with `D^b_{coh,Z ∩ |U|}(U)`.

## Main results

* `DCAG.DirectImageLocalization.exists_dbCohSupported_inter_fac`: a morphism from a complex
  supported in `Z` to one supported in `T` factors through one supported in `Z ∩ T`.
* `DCAG.DirectImageLocalization.isLocalization_supportedPull`,
  `DCAG.DirectImageLocalization.isEquivalence_liftVerdierQuotient_supportedPull`: the
  restriction is a Verdier localization.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 4.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 0AEE.

## Tags

Verdier quotient, open subspace, support, bounded coherent complexes
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback isClosedUnderIsomorphisms_dbCohSupported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {U W : AlgebraicSpaces B S hS}

/-- On a Noetherian algebraic space, every morphism `a ⟶ k` of bounded coherent complexes with `a`
supported in `Z` and `k` supported in a closed subset `T` factors through a bounded coherent complex
supported in `Z ∩ T`.  By AxiomMath's theorem for Stacks, Tag 0AEE
(`exists_isPerfect_comp_tensor_eq_zero_of_cohomologySupportedOn`), there is a morphism `I ⟶ 𝒪` from
a perfect complex, invertible outside `T`, with zero composite `I ⊗ a ⟶ a ⟶ k`; the complex
is `C ⊗ a` for a cone `C` of `I ⟶ 𝒪`. -/
theorem exists_dbCohSupported_inter_fac (hW : IsNoetherianSpace W) {Z T : Set (Pts W)}
    (hT : IsClosed T) {a k : D B S hS W} (ha : DbCohSupported W Z a) (hk : DbCohSupported W T k)
    (δ : a ⟶ k) : ∃ (a' : D B S hS W) (c : a ⟶ a') (d : a' ⟶ k),
      DbCohSupported W (Z ∩ T) a' ∧ c ≫ d = δ := by
  have : TopologicalSpace.NoetherianSpace (Pts W) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS W.1 W.2 hW.1 hW.2.2
  obtain ⟨⟨⟨m, hm⟩, -⟩, -⟩ := (BaseChange.dbCoh_iff_of_isNoetherian hW k).1 hk.1
  obtain ⟨I, u, hI, hu, h⟩ := exists_isPerfect_comp_tensor_eq_zero_of_cohomologySupportedOn
    B S hS W hW.1 hW.2.1 T hT (TopologicalSpace.NoetherianSpace.isCompact _) hk.1.1.2 δ
    ((cohomologySupportedOn_iff_supp_subset W T k).2 hk.2) (.inr ⟨ha.1.2, m, hm⟩)
  obtain ⟨C, v, w, hC⟩ := distinguished_cocone_triangle u
  have hCp : Perf W C := (Perf W).ext_of_isTriangulatedClosed₃ _ hC hI (isPerfect_unit W)
  -- the cone is supported in `T`
  have hCs : supp W C ⊆ T := by
    have h₀ := cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS _ _ C
      ((Triangle.isZero₃_iff_isIso₁ _ (Functor.map_distinguished _ _ hC)).2 hu)
    have h₁ := range_pointsMap_openSubspacesOrderIso_symm (X := W) T hT
    exact (cohomologySupportedOn_iff_supp_subset W T C).1
      (compl_compl T ▸ congrArg compl h₁ ▸ h₀)
  let P := (smallEtaleDerivedTensorProduct B S hS W).tensor.flip.obj a
  let : P.CommShift ℤ := (smallEtaleDerivedTensorProduct B S hS W).commShiftLeft a
  have : P.IsTriangulated := (smallEtaleDerivedTensorProduct B S hS W).exact_left a
  have hR := P.map_distinguished _ hC
  let l := smallEtaleDerivedTensorUnitLeftIso B S hS W a
  obtain ⟨d, hd⟩ := Triangle.yoneda_exact₂ _ hR (l.hom ≫ δ) h
  refine ⟨tensorObj C a, l.inv ≫ ((tensor W).map v).app a, d,
    ⟨dbCoh_tensorObj_of_perf hW.1 hCp ha.1, ?_⟩, ?_⟩
  · have hs := (supp_tensorObj_and_supAt_tensorObj hW.2.2
      (dminusCoh_of_dbCoh hW (Perfectness.perf_le_dbCoh hW.1 _ hCp))
      (dminusCoh_of_dbCoh hW ha.1)).2.1
    exact hs.subset.trans fun x hx ↦ ⟨ha.2 hx.2, hCs hx.1⟩
  · exact (Category.assoc _ _ _).trans ((congrArg (l.inv ≫ ·) hd.symm).trans (l.inv_hom_id_assoc δ))

/-- Let `Z` be a closed subset of `|W|`, `i : U ⟶ V` an open immersion, and `m : V ⟶ W` a morphism,
injective on points, with image in `|U| ∪ (|W| ∖ Z)`.  Then the open subspace `V ∖ |m|⁻¹(Z)` and `i`
form an elementary distinguished square. -/
theorem isElementaryDistinguishedSquare_openSubspaceOfPoints_compl {V : AlgebraicSpaces B S hS}
    (i : U ⟶ V) (hi : IsOpenImmersion B S hS i.hom) (m : V ⟶ W)
    (hm : Function.Injective (ptsMap m)) {Z : Set (Pts W)} (hZ : IsClosed Z)
    (h : Set.range (ptsMap m) ⊆ Set.range (ptsMap (i ≫ m)) ∪ Zᶜ) :
    IsElementaryDistinguishedSquare B S hS V.2
      (openSubspaceOfPoints B S hS V.1 (ptsMap m ⁻¹' Z)ᶜ) i.hom := by
  refine isElementaryDistinguishedSquare_of_isOpenImmersion (isOpenSubspace_openSubspaceOfPoints
    B S hS V.2 _ (hZ.preimage (continuous_pointsMap B S hS m.hom)).isOpen_compl) hi ?_
  rw [range_pointsMap_ι_openSubspaceOfPoints]
  refine Set.eq_univ_of_forall fun y ↦ or_iff_not_imp_left.2 fun hy ↦ ?_
  obtain ⟨z, hz⟩ := (h ⟨y, rfl⟩).resolve_right fun h ↦ hy h
  exact ⟨z, hm ((BaseChange.ptsMap_comp_apply i m z).symm.trans hz)⟩

/-- An object of `D(W)` is supported in a closed subset `Z` if and only if it restricts to zero on
the open subspace with points `|W| ∖ Z`. -/
theorem supp_subset_iff_isZero_pull_openPointsSubspaceHom {Z : Set (Pts W)} (hZ : IsClosed Z)
    (G : D B S hS W) :
    supp W G ⊆ Z ↔ IsZero ((pull (openPointsSubspaceHom B S hS W Zᶜ hZ.isOpen_compl)).obj G) := by
  rw [isZero_pull_obj_iff_cohomologySupportedOn _ (isEtale_of_isOpenImmersion B S hS
      (Openness.isOpenImmersion_openPointsSubspaceHom _ _)),
    Openness.range_ptsMap_openPointsSubspaceHom, compl_compl,
    cohomologySupportedOn_iff_supp_subset]

/-- A complex is supported in the closed subset `Z` if its restriction to an open neighbourhood of
the complement of `Z` is. -/
private lemma supp_subset_of_pull_openPointsSubspaceHom_iso {W : AlgebraicSpaces B S hS}
    {R Z : Set (Pts W)} (hr : IsOpen R) (hZ : IsClosed Z) {G : D B S hS W}
    {F : D B S hS (openPointsSubspace B S hS W (R ∪ Zᶜ) (hr.union hZ.isOpen_compl))}
    (e : (pull (openPointsSubspaceHom B S hS W _ (hr.union hZ.isOpen_compl))).obj G ≅ F)
    (hF : supp _ F ⊆ ptsMap (openPointsSubspaceHom B S hS W _ (hr.union hZ.isOpen_compl)) ⁻¹' Z) :
    supp W G ⊆ Z := by
  refine (supp_subset_iff_isZero_pull_openPointsSubspaceHom hZ G).2 ?_
  set k := openPointsSubspaceHom B S hS W Zᶜ hZ.isOpen_compl
  have hk : Set.range (ptsMap k) = Zᶜ := Openness.range_ptsMap_openPointsSubspaceHom _ _
  have hkV := hk.subset.trans (Set.subset_union_right (s := R))
  let m := openPointsSubspaceHom B S hS W (R ∪ Zᶜ) (hr.union hZ.isOpen_compl)
  let l := Openness.openPointsSubspaceLift _ (hr.union hZ.isOpen_compl) k hkV
  have hlm : l ≫ m = k := Openness.openPointsSubspaceLift_ι _ _ k hkV
  have hz : IsZero ((pull l).obj (F)) := by
    refine Openness.isZero_of_supp_eq_empty (Set.subset_empty_iff.1 fun x hx ↦ ?_)
    have h₁ : ptsMap m (ptsMap l x) ∈ Z := hF (supp_pull_subset l subset_rfl hx)
    rw [← BaseChange.ptsMap_comp_apply, hlm] at h₁
    exact hk.subset ⟨x, rfl⟩ h₁
  exact hlm ▸ (hz.of_iso ((pull l).mapIso e)).of_iso ((BaseChange.pullComp B S hS l m).app G)

/-- For an open immersion `j : U ⟶ W` to a Noetherian algebraic space and a closed subset `Z` of
`|W|`, every object of `D^b_{coh,|j|⁻¹(Z)}(U)` is the restriction of an object of `D^b_{coh,Z}(W)`:
it is extended by the direct image to the open subspace `V` with `|V| = |U| ∪ (|W| ∖ Z)`, and from
there to `W`. -/
theorem exists_dbCohSupported_nonempty_pull_iso (hW : IsNoetherianSpace W) (j : U ⟶ W)
    (hj : IsOpenImmersion B S hS j.hom) {Z : Set (Pts W)} (hZ : IsClosed Z) {E : D B S hS U}
    (hE : DbCohSupported U (ptsMap j ⁻¹' Z) E) :
    ∃ G, DbCohSupported W Z G ∧ Nonempty ((pull j).obj G ≅ E) := by
  have hr : IsOpen (Set.range (ptsMap j)) :=
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hj).isOpen_range
  let V := openPointsSubspace B S hS W (Set.range (ptsMap j) ∪ Zᶜ) (hr.union hZ.isOpen_compl)
  let m : V ⟶ W := openPointsSubspaceHom B S hS W _ (hr.union hZ.isOpen_compl)
  let i : U ⟶ V := Openness.openPointsSubspaceLift _ _ j Set.subset_union_left
  have him : i ≫ m = j := Openness.openPointsSubspaceLift_ι _ _ j Set.subset_union_left
  have him' : i.hom ≫ m.hom = j.hom := congrArg InducedCategory.Hom.hom him
  have hm : IsOpenImmersion B S hS m.hom := Openness.isOpenImmersion_openPointsSubspaceHom _ _
  have hV : IsNoetherianSpace V := isNoetherianSpace_of_isOpenImmersion hW m hm
  have hU : IsNoetherianSpace U := isNoetherianSpace_of_isOpenImmersion hW j hj
  have hi : IsOpenImmersion B S hS i.hom :=
    have : Mono m.hom := mono_of_isOpenImmersion B S hS _ hm
    isOpenImmersion_of_comp_mono B S hS i.hom m.hom (him' ▸ hj)
  have hij (z : Pts U) : ptsMap m (ptsMap i z) = ptsMap j z := by
    rw [← BaseChange.ptsMap_comp_apply, him]
  have hsq := isElementaryDistinguishedSquare_openSubspaceOfPoints_compl i hi m
    (Openness.isOpenEmbedding_ptsMap_openPointsSubspaceHom _ _).injective hZ
    (him.symm ▸ (Openness.range_ptsMap_openPointsSubspaceHom _ _).subset)
  have hc : edsComplementPoints B S hS (openSubspaceOfPoints B S hS V.1 (ptsMap m ⁻¹' Z)ᶜ) =
      ptsMap m ⁻¹' Z := by
    rw [edsComplementPoints, range_pointsMap_ι_openSubspaceOfPoints, compl_compl]
  have hE' : DbCohSupported U (ptsMap i ⁻¹' (ptsMap m ⁻¹' Z)) E :=
    ⟨hE.1, fun z hz ↦ (congrArg (· ∈ Z) (hij z)).mpr (hE.2 hz)⟩
  have hP := dbCohSupported_push_obj hsq hV hU
    (hZ.preimage (continuous_pointsMap B S hS m.hom)) hc.ge hE'
  obtain ⟨G, -, hG, -, ⟨e⟩⟩ := exists_dbCoh_nonempty_pull_iso hW m hm hP.1
  refine ⟨G, ⟨hG, supp_subset_of_pull_openPointsSubspaceHom_iso hr hZ e hP.2⟩,
    ⟨eqToIso (by rw [him]) ≪≫ (BaseChange.pullComp B S hS i m).app G ≪≫ (pull i).mapIso e ≪≫
      @asIso _ _ _ _ ((pullPushAdj i).counit.app E)
        (isIso_counit_app_pullPushAdj hV i hi hE.1.1.2)⟩⟩

/-- The objects of `D^b_{coh,Z}(W)` supported in `Z ∩ (|W| ∖ |U|)` are those that restrict to zero
on `U`. -/
theorem inverseImage_kernel_pull_eq (j : U ⟶ W) (hj : IsEtale B S hS j.hom) (Z : Set (Pts W)) :
    (DbCohSupported W (Z ∩ (Set.range (ptsMap j))ᶜ)).inverseImage (DbCohSupported W Z).ι =
      (pull j).kernel.inverseImage (DbCohSupported W Z).ι := by
  ext E
  refine Iff.trans ?_ (isZero_pull_obj_iff_cohomologySupportedOn j hj E.obj).symm
  rw [cohomologySupportedOn_iff_supp_subset]
  exact ⟨fun h ↦ h.2.trans Set.inter_subset_right,
    fun h ↦ ⟨E.property.1, Set.subset_inter E.property.2 h⟩⟩

/-- The restriction to `U` kills the objects of `D^b_{coh,Z}(W)` supported in `Z ∩ (|W| ∖ |U|)`. -/
theorem le_kernel_supportedPull (j : U ⟶ W) (hj : IsEtale B S hS j.hom) (Z : Set (Pts W)) :
    (DbCohSupported W (Z ∩ (Set.range (ptsMap j))ᶜ)).inverseImage (DbCohSupported W Z).ι ≤
      (supportedPull j (isFlat_of_isEtale B S hS hj) (subset_refl (ptsMap j ⁻¹' Z))).kernel :=
  fun E hE ↦ IsZero.of_full_of_faithful_of_isZero (DbCohSupported U _).ι _
    ((inverseImage_kernel_pull_eq j hj Z).le E hE)

/-- For an open immersion `j : U ⟶ W` to a Noetherian algebraic space and a closed subset `Z` of
`|W|`, the restriction `D^b_{coh,Z}(W) ⥤ D^b_{coh,|j|⁻¹(Z)}(U)` is the Verdier localization at the
complexes supported in `Z ∩ (|W| ∖ |U|)`. -/
theorem isLocalization_supportedPull (hW : IsNoetherianSpace W) (j : U ⟶ W)
    (hj : IsOpenImmersion B S hS j.hom) {Z : Set (Pts W)} (hZ : IsClosed Z) :
    (supportedPull j (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hj))
      (subset_refl (ptsMap j ⁻¹' Z))).IsLocalization
        ((DbCohSupported W (Z ∩ (Set.range (ptsMap j))ᶜ)).inverseImage
          (DbCohSupported W Z).ι).trW := by
  have hj' := isEtale_of_isOpenImmersion B S hS hj
  have hr : IsClosed (Set.range (ptsMap j))ᶜ :=
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hj).isOpen_range.isClosed_compl
  rw [inverseImage_kernel_pull_eq j hj' Z]
  refine (pull j).isLocalization_lift_ι_comp_of_le (A₂ := DbCoh W) (A₂' := DbCoh U)
    (fun _ h ↦ h.1) (fun _ h ↦ h.1) (dbCoh_ι_comp_pull_obj hW j hj) ?_ _ (fun a k δ ha hk hk' ↦ ?_)
      fun E hE ↦ exists_dbCohSupported_nonempty_pull_iso hW j hj hZ hE
  · have hk : (pull j).kernel = Space.CohomologySupportedOn.{u, u} B S hS W.1 W.2
        (Set.range (pointsMap B S hS U.1 j.hom))ᶜ :=
      funext fun E ↦ propext (isZero_pull_obj_iff_cohomologySupportedOn j hj' E)
    rw [hk]
    exact isLocalization_lift_ι_comp_pull hW j hj
  · obtain ⟨a', c, d, h, hcd⟩ := exists_dbCohSupported_inter_fac hW hr ha ⟨hk,
      (cohomologySupportedOn_iff_supp_subset W _ k).1
        ((isZero_pull_obj_iff_cohomologySupportedOn j hj' k).1 hk')⟩ δ
    exact ⟨a', c, d, ⟨h.1, h.2.trans Set.inter_subset_left⟩,
      (isZero_pull_obj_iff_cohomologySupportedOn j hj' a').2
        ((cohomologySupportedOn_iff_supp_subset W _ a').2 (h.2.trans Set.inter_subset_right)), hcd⟩

/-- **Lemma 4.8** (`lem:spaces-base-quotient`): for an open immersion `j : U ⟶ W` to a Noetherian
algebraic space and a closed subset `Z` of `|W|`, the restriction to `U` induces an equivalence from
the Verdier quotient of `D^b_{coh,Z}(W)` by `D^b_{coh,Z ∩ (|W| ∖ |U|)}(W)` to
`D^b_{coh,|j|⁻¹(Z)}(U)`.

Source statement: "Let $W$ be a Noetherian algebraic space and $U \subseteq W$ an open subspace. Set
$T := |W| \setminus |U|$. Suppose that $Z \subseteq |W|$ is a closed subset. Then the restriction to
$U$ induces an equivalence $D^b_{\operatorname{coh},Z}(W)/D^b_{\operatorname{coh},Z \cap T}(W) \to
D^b_{\operatorname{coh},Z \cap |U|}(U)$."  The case
`Z = |W|` is [Lan26c, Lemma A.4], `isLocalization_lift_ι_comp_pull` of this library. -/
@[paper Lan26m "lem:spaces-base-quotient"]
theorem isEquivalence_liftVerdierQuotient_supportedPull (hW : IsNoetherianSpace W) (j : U ⟶ W)
    (hj : IsOpenImmersion B S hS j.hom) {Z : Set (Pts W)} (hZ : IsClosed Z) :
    let K := (DbCohSupported W (Z ∩ (Set.range (ptsMap j))ᶜ)).inverseImage (DbCohSupported W Z).ι
    ((supportedPull j (isFlat_of_isEtale B S hS (isEtale_of_isOpenImmersion B S hS hj))
      (subset_refl (ptsMap j ⁻¹' Z))).liftVerdierQuotient (A := K)
        (le_kernel_supportedPull j (isEtale_of_isOpenImmersion B S hS hj) Z)
          K.trW.Q).IsEquivalence :=
  have := isLocalization_supportedPull hW j hj hZ
  Functor.isEquivalence_liftVerdierQuotient _ _ _

end DCAG.DirectImageLocalization
