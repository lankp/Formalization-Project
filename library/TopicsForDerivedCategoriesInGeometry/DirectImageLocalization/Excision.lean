/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
public import Preliminaries.Categories.ObjectProperty.RetractDense
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SupportedRestriction
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.IsoOverOpen
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.SubspacePreimage
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.OpenRestriction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ElementaryDistinguishedSquareCover
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplementClauses
import Preliminaries.Categories.Adjunction.CounitIsoHomBijective
import Preliminaries.Categories.Adjunction.UnitIso
import SchemeTheory.Descent.AssociatedModule.FullyFaithful
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatBaseChange
import TopicsForDerivedCategoriesInGeometry.Duality.RepresentedCoherent
import TriangulatedCategories.VerdierLocalization.VerdierQuotientEquivalence

/-!
# Excision for elementary distinguished squares

Let `W` be a Noetherian algebraic space and `(U ⊆ W, j : V ⟶ W)` an elementary distinguished square
(Stacks, Tag 08GM) with `V` Noetherian and closed complement `T = |W| ∖ |U|`.  The restriction to
`V` does not change the morphisms in `D(W)` from or to an object supported in `T`, and it is an
equivalence between the bounded coherent complexes supported in a closed subset `Z ⊆ T` and those
supported in `|j|⁻¹(Z)`.  For a proper morphism `f : Y ⟶ W` it induces an equivalence of the Verdier
quotients by the kernels of the direct images, which identifies `Φ^Z_f` with the functor `Φ` of the
base change of `f` to `V`.

## Main results

* `DCAG.DirectImageLocalization.mem_range_or_mem_range`,
  `DCAG.DirectImageLocalization.isElementaryDistinguishedSquare_pullback_fst`,
  `DCAG.DirectImageLocalization.isElementaryDistinguishedSquare_of_isOpenImmersion`:
  the covering, the base change, and the squares of open subspaces.
* `DCAG.DirectImageLocalization.bijective_pull_map_of_supp_subset_source`,
  `DCAG.DirectImageLocalization.bijective_pull_map_of_supp_subset_target`: the morphisms.
* `DCAG.DirectImageLocalization.excisionEquivalence`: the bounded coherent
  complexes.
* `DCAG.DirectImageLocalization.isEquivalence_quotientPull`,
  `DCAG.DirectImageLocalization.quotientPush_iff_quotientPush_pullback_snd`: the Verdier
  quotients and the functors `Φ`.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 4.4 and
  Lemma 4.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08FJ, 08GG, 08GM and 08GN.

## Tags

excision, elementary distinguished square, Verdier quotient, support
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback isClosedUnderIsomorphisms_dbCohSupported

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {W V : AlgebraicSpaces B S hS} {j : V ⟶ W} {U : Subfunctor W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 U j.hom)

/-! ### Elementary distinguished squares -/

include hsq in
/-- **Reminder 4.4** (`remind:pointwise-ed-square`), (1): for an elementary distinguished square
`(U ⊆ W, j : V ⟶ W)`, every point of `W` lies in `|U|` or in the image of `|j|`.  The two morphisms
are étale (AxiomMath's `isEtale_edsOpenHom` and `isEtale_edsEtaleHom`).  It is AxiomMath's
`mem_range_edsOpenHom_or_mem_range_edsEtaleHom`.

Source statement: "Let $(U \subseteq W, j\colon V \to W)$ be an elementary distinguished square.
Since $|T|$ lies in the image of $|j|$, the morphisms $U \to W$ and $V \to W$ form an \'{e}tale
covering." -/
@[paper Lan26m "remind:pointwise-ed-square-covering"]
theorem mem_range_or_mem_range (x : Pts W) :
    x ∈ Set.range (pointsMap B S hS U.toFunctor U.ι) ∨ x ∈ Set.range (ptsMap j) :=
  mem_range_edsOpenHom_or_mem_range_edsEtaleHom B S hS hsq x

include hsq in
/-- **Reminder 4.4** (`remind:pointwise-ed-square`), (2): for an elementary distinguished square
`(U ⊆ W, j : V ⟶ W)` and a morphism `h : W' ⟶ W`, the preimage of `U` in `W'` and the projection
`W' ×_W V ⟶ W'` form an elementary distinguished square (Stacks, Tag 08GN, AxiomMath's
`isElementaryDistinguishedSquare_preimage`).  Its closed complement is
`edsComplementPoints_preimage`.

Source statement: "Let $(U \subseteq W, j\colon V \to W)$ be an elementary distinguished square and
$h\colon W^\prime \to W$ a morphism of algebraic spaces. By [Tag 08GN], the open subspace of
$W^\prime$ with underlying set $|h|^{-1}(|U|)$ and the projection $V \times_W W^\prime \to W^\prime$
form an elementary distinguished square." -/
@[paper Lan26m "remind:pointwise-ed-square-base-change"]
theorem isElementaryDistinguishedSquare_pullback_fst {W' : AlgebraicSpaces B S hS} (h : W' ⟶ W) :
    IsElementaryDistinguishedSquare B S hS W'.2 (U.preimage h.hom) (pullback.fst h j).hom := by
  have h₀ := isElementaryDistinguishedSquare_preimage B S hS W.2 W'.2 U j.hom hsq h.hom
  have sq := (AlgebraicSpaces.isPullback_hom _ _ _ (IsPullback.of_hasPullback h j)).flip
  have he := sq.isoPullback_hom_snd
  refine ⟨(pullback h j).2, h₀.isOpenSubspace,
    isEtale_of_isPullback B S hS _ _ _ _ (IsPullback.of_hasPullback h j).flip hsq.isEtale,
    h₀.isClosedComplement, ?_⟩
  have := h₀.isIsoOverComplement
  exact he ▸ CategoryTheory.Subfunctor.isIso_fromPreimage_comp _ sq.isoPullback.hom _

/-- **Reminder 4.4** (`remind:pointwise-ed-square`), (2), the closed complement: the points of `W'`
outside the preimage of `U` under `h : W' ⟶ W` are the preimage of `|W| ∖ |U|`.

Source statement: "Its closed complement is $|h|^{-1}(|W| \setminus |U|)$." -/
@[paper Lan26m "remind:pointwise-ed-square-base-change" "(complement)"]
theorem edsComplementPoints_preimage {W' : AlgebraicSpaces B S hS} (h : W' ⟶ W)
    (U : Subfunctor W.1) :
    edsComplementPoints B S hS (U.preimage h.hom) = ptsMap h ⁻¹' edsComplementPoints B S hS U :=
  congrArg compl (range_pointsMap_preimage_ι h U)

/-- **Reminder 4.4** (`remind:pointwise-ed-square`), (3): an open subspace `U` of `W` and an open
immersion `j : V ⟶ W` with `|U| ∪ |V| = |W|` form an elementary distinguished square (AxiomMath's
`isElementaryDistinguishedSquare_of_compl_subset`).

Source statement: "Let $V$ be an open subspace of $W$ with $|U| \cup |V| = |W|$. Then $U$ and the
inclusion $V \to W$ form an elementary distinguished square because $V \times_W T \to T$ is a
surjective open immersion." -/
@[paper Lan26m "remind:pointwise-ed-square-open"]
theorem isElementaryDistinguishedSquare_of_isOpenImmersion (hU : IsOpenSubspace B S hS U)
    (hj : IsOpenImmersion B S hS j.hom)
    (h : Set.range (pointsMap B S hS U.toFunctor U.ι) ∪ Set.range (ptsMap j) = Set.univ) :
    IsElementaryDistinguishedSquare B S hS W.2 U j.hom :=
  isElementaryDistinguishedSquare_of_compl_subset B S hS W.2 U hU V.2 j.hom hj
    (Set.compl_subset_iff_union.2 h)

/-! ### Morphisms -/

include hsq in
/-- For `E` in `D(W)` supported in the closed complement of an elementary distinguished square, the
unit `E ⟶ Rj_*(E|_V)` is an isomorphism (Stacks, Tag 08GG, AxiomMath's
`isIso_unit_derivedRestrict_of_cohomologySupportedOn`). -/
theorem isIso_unit_app_of_supp_subset {E : D B S hS W}
    (hE : supp W E ⊆ edsComplementPoints B S hS U) : IsIso ((pullPushAdj j).unit.app E) := by
  have h := isIso_unit_derivedRestrict_of_cohomologySupportedOn B S hS hsq
    (((pullPushAdj j).ofNatIsoLeft (smallEtaleDerivedModulePullbackIsoEtale B S hS j
      hsq.isEtale)).ofNatIsoRight (Iso.refl _)) E
        ((cohomologySupportedOn_iff_supp_subset W _ E).2 hE)
  exact (Adjunction.isIso_unit_ofNatIso_iff (pullPushAdj j) _ _ E).1 h

include hsq in
/-- For `F` in `D(V)` supported in the preimage of the closed complement of an elementary
distinguished square, the counit `(Rj_*F)|_V ⟶ F` is an isomorphism (Stacks, Tag 08GG, AxiomMath's
`isIso_counit_derivedPushforward_of_cohomologySupportedOn`). -/
theorem isIso_counit_app_of_supp_subset {F : D B S hS V}
    (hF : supp V F ⊆ ptsMap j ⁻¹' edsComplementPoints B S hS U) :
    IsIso ((pullPushAdj j).counit.app F) := by
  have h := isIso_counit_derivedPushforward_of_cohomologySupportedOn B S hS hsq
    (((pullPushAdj j).ofNatIsoLeft (smallEtaleDerivedModulePullbackIsoEtale B S hS j
      hsq.isEtale)).ofNatIsoRight (Iso.refl _)) F
        ((cohomologySupportedOn_iff_supp_subset V _ F).2 hF)
  exact (Adjunction.isIso_counit_ofNatIso_iff (pullPushAdj j) _ _ F).1 h

include hsq in
/-- **Lemma 4.7** (`lem:excision`), (1), the first bijection: for an elementary distinguished square
`(U ⊆ W, j : V ⟶ W)` and `E` in `D(W)` supported in `|W| ∖ |U|`, the restriction to `V` is bijective
on the morphisms from `E`.  It rests on the counit `j_!(E|_V) ⟶ E` (Stacks, Tag 08GG, AxiomMath's
`isIso_counit_derivedRestrict_of_cohomologySupportedOn`).

Source statement: "Let $W$ be a Noetherian algebraic space. Suppose $(U \subseteq W, j\colon V \to
W)$ is an elementary distinguished square with $V$ quasi-compact quasi-separated. Set $T := |W|
\setminus |U|$. [...] Let $E, A \in D(W)$ with $E$ supported in $T$. Then the restriction to $V$
gives bijections $\operatorname{Hom}_{D(W)}(E, A) \to \operatorname{Hom}_{D(V)}(E|_V, A|_V)$ [...]."
The finiteness conditions on `W` and `V` are not needed. -/
@[paper Lan26m "lem:excision-hom" "(source)"]
theorem bijective_pull_map_of_supp_subset_source {E : D B S hS W}
    (hE : supp W E ⊆ edsComplementPoints B S hS U) (A : D B S hS W) :
    Function.Bijective fun φ : E ⟶ A ↦ (pull j).map φ := by
  let adj₀ := (etaleModuleLowerShriekAdjunction B S hS j hsq.isEtale).mapDerivedCategory
  let adj := (adj₀.ofNatIsoLeft (Iso.refl _)).ofNatIsoRight
    (smallEtaleDerivedModulePullbackIsoEtale B S hS j hsq.isEtale).symm
  have : IsIso (adj.counit.app E) := (adj₀.isIso_counit_ofNatIso_iff _ _ E).2
    (isIso_counit_derivedRestrict_of_cohomologySupportedOn B S hS hsq adj₀ E
      ((cohomologySupportedOn_iff_supp_subset W _ E).2 hE))
  exact adj.bijective_map_of_isIso_counit_app E A

include hsq in
/-- **Lemma 4.7** (`lem:excision`), (1), the second bijection: for an elementary distinguished
square `(U ⊆ W, j : V ⟶ W)` and `E` in `D(W)` supported in `|W| ∖ |U|`, the restriction to `V` is
bijective on the morphisms to `E`.

Source statement: "Let $E, A \in D(W)$ with $E$ supported in $T$. Then the restriction to $V$ gives
bijections [...] $\operatorname{Hom}_{D(W)}(A, E) \to \operatorname{Hom}_{D(V)}(A|_V, E|_V)$."  The
finiteness conditions on `W` and `V` are not needed. -/
@[paper Lan26m "lem:excision-hom" "(target)"]
theorem bijective_pull_map_of_supp_subset_target {E : D B S hS W}
    (hE : supp W E ⊆ edsComplementPoints B S hS U) (A : D B S hS W) :
    Function.Bijective fun φ : A ⟶ E ↦ (pull j).map φ :=
  (pullPushAdj j).bijective_map_of_isIso_unit_app A (isIso_unit_app_of_supp_subset hsq hE)

/-! ### Bounded coherent complexes -/

include hsq in
/-- An object of `D(V)` supported in the preimage of `|W| ∖ |U|` restricts to zero on `U ×_W V`. -/
theorem isZero_edsDerivedRestrictSnd_of_supp_subset {M : D B S hS V}
    (hM : supp V M ⊆ ptsMap j ⁻¹' edsComplementPoints B S hS U) :
    IsZero ((edsDerivedRestrictSnd B S hS hsq).obj M) :=
  isZero_edsRestrictSnd_of_cohomologySupportedOn B S hS hsq M
    ((cohomologySupportedOn_iff_supp_subset V _ M).2 hM)

include hsq in
/-- The direct image of an object supported in the preimage of `|W| ∖ |U|` restricts to zero on
`U`. -/
private lemma isZero_pull_edsOpenHom_push {M : D B S hS V}
    (hM : supp V M ⊆ ptsMap j ⁻¹' edsComplementPoints B S hS U) :
    IsZero ((pull (edsOpenHom B S hS hsq)).obj ((push j).obj M)) :=
  (isZero_restrictOpen_derivedPushforwardEtale B S hS hsq M
    (isZero_edsDerivedRestrictSnd_of_supp_subset hsq hM)).of_iso
      ((smallEtaleDerivedModulePullbackIsoEtale B S hS _ (isEtale_edsOpenHom B S hS hsq)).app _)

include hsq in
/-- For an elementary distinguished square `(U ⊆ W, j : V ⟶ W)` of Noetherian algebraic spaces and a
closed subset `Z` of `|W| ∖ |U|`, the functor `Rj_*` sends `D^b_{coh,|j|⁻¹(Z)}(V)` to
`D^b_{coh,Z}(W)`: the direct image restricts to zero on `U` and to the given object on `V`. -/
theorem dbCohSupported_push_obj (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V)
    {Z : Set (Pts W)} (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) {M : D B S hS V}
    (hM : DbCohSupported V (ptsMap j ⁻¹' Z) M) : DbCohSupported W Z ((push j).obj M) := by
  have hε := isIso_counit_app_of_supp_subset hsq (hM.2.trans (Set.preimage_mono hZT))
  let e : (pull j).obj ((push j).obj M) ≅ M := asIso ((pullPushAdj j).counit.app M)
  have h₀ := isZero_pull_edsOpenHom_push hsq (hM.2.trans (Set.preimage_mono hZT))
  -- the étale covering of `W` by `U` and `V`
  let O (b : Bool) : AlgebraicSpaces B S hS := b.rec V (edsOpen B S hS hsq)
  let φ (b : Bool) : O b ⟶ W := b.rec j (edsOpenHom B S hS hsq)
  have hφ (b : Bool) : IsEtale B S hS (φ b).hom :=
    b.rec hsq.isEtale (isEtale_edsOpenHom B S hS hsq)
  have hcov (x : Pts W) : ∃ b, x ∈ Set.range (ptsMap (φ b)) :=
    (mem_range_or_mem_range hsq x).elim (fun h ↦ ⟨true, h⟩) fun h ↦ ⟨false, h⟩
  -- the restrictions of the direct image are bounded, coherent and supported in the preimages
  have h (b : Bool) :
      DbCohSupported (O b) (ptsMap (φ b) ⁻¹' Z) ((pull (φ b)).obj ((push j).obj M)) :=
    b.rec ((DbCohSupported V _).prop_of_iso e.symm hM) ((DbCohSupported _ _).prop_of_isZero h₀)
  have hO (b : Bool) : IsNoetherianSpace (O b) :=
    b.rec hV (isNoetherianSpace_of_isOpenImmersion hW (edsOpenHom B S hS hsq) hsq.isOpenSubspace.2)
  have hc (b : Bool) := (BaseChange.dbCoh_iff_of_isNoetherian (hO b) _).1 (h b).1
  have hz (n : ℤ) (hn : IsZero ((DerivedCategory.homologyFunctor _ n).obj M)) :
      IsZero ((DerivedCategory.homologyFunctor _ n).obj ((push j).obj M)) :=
    isZero_homology_of_forall_isZero_homology_pull hφ hcov _ n fun b ↦ b.rec
      (hn.of_iso ((DerivedCategory.homologyFunctor _ n).mapIso e))
      ((DerivedCategory.homologyFunctor _ n).map_isZero h₀)
  have hq : Dqc W ((push j).obj M) :=
    (dqc_iff_and_isLE_iff_and_isGE_iff_forall_pull hφ hcov _ 0).1.2 fun b ↦ (h b).1.1.2
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, -⟩ := (BaseChange.dbCoh_iff_of_isNoetherian hV M).1 hM.1
  exact ⟨(BaseChange.dbCoh_iff_of_isNoetherian hW _).2
    ⟨⟨⟨a, fun n hn ↦ hz n (ha n hn)⟩, b, fun n hn ↦ hz n (hb n hn)⟩, fun n ↦
      (Duality.coh_iff_isCoherent W _).1 ((forall_coh_homology_iff_forall_pull hW.2.2 hφ hcov hq).2
        (fun b n ↦ (Duality.coh_iff_isCoherent _ _).2 ((hc b).2 n)) n)⟩,
    (supp_subset_iff_forall_supp_pull_subset hφ hcov hZ _).2 fun b ↦ (h b).2⟩

/-- The functor `Rj_* : D^b_{coh,|j|⁻¹(Z)}(V) ⥤ D^b_{coh,Z}(W)` for an elementary distinguished
square `(U ⊆ W, j : V ⟶ W)` of Noetherian algebraic spaces and a closed subset `Z` of `|W| ∖ |U|`.
An abbreviation, so that what holds for the restriction of a functor to full subcategories applies.
-/
abbrev excisionPush (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V) {Z : Set (Pts W)}
    (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) :
    (DbCohSupported V (ptsMap j ⁻¹' Z)).FullSubcategory ⥤ (DbCohSupported W Z).FullSubcategory :=
  (DbCohSupported W Z).lift ((DbCohSupported V (ptsMap j ⁻¹' Z)).ι ⋙ push j)
    fun M ↦ dbCohSupported_push_obj hsq hW hV hZ hZT M.property

/-- **Lemma 4.7** (`lem:excision`), (2): for an elementary distinguished square `(U ⊆ W, j : V ⟶ W)`
of Noetherian algebraic spaces and a closed subset `Z` of `|W| ∖ |U|`, the restriction to `V` is an
equivalence from `D^b_{coh,Z}(W)` to `D^b_{coh,|j|⁻¹(Z)}(V)` with quasi-inverse `Rj_*`.

Source statement: "Let $Z \subseteq T$ be a closed subset. Then the restriction to $V$ is an
equivalence $D^b_{\operatorname{coh},Z}(W) \to D^b_{\operatorname{coh},|j|^{-1}(Z)}(V)$ with
quasi-inverse $\mathbf{R}j_\ast$."  A quasi-compact quasi-separated algebraic space étale over a
Noetherian one is Noetherian (`isNoetherianSpace_of_isEtale_of_isQuasiCompactSpace`), so that the
condition on `V` is the printed one. -/
@[paper Lan26m "lem:excision-equivalence"]
def excisionEquivalence (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V) {Z : Set (Pts W)}
    (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) :
    (DbCohSupported W Z).FullSubcategory ≌ (DbCohSupported V (ptsMap j ⁻¹' Z)).FullSubcategory where
  functor := supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale) subset_rfl
  inverse := excisionPush hsq hW hV hZ hZT
  unitIso := NatIso.ofComponents (fun E ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ ((pullPushAdj j).unit.app E.obj)
        (isIso_unit_app_of_supp_subset hsq (E.property.2.trans hZT))))
    fun φ ↦ ObjectProperty.hom_ext _ ((pullPushAdj j).unit.naturality φ.hom)
  counitIso := NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _
      (@asIso _ _ _ _ ((pullPushAdj j).counit.app M.obj)
        (isIso_counit_app_of_supp_subset hsq (M.property.2.trans (Set.preimage_mono hZT)))))
    fun φ ↦ ObjectProperty.hom_ext _ ((pullPushAdj j).counit.naturality φ.hom)
  functor_unitIso_comp E := ObjectProperty.hom_ext _
    ((pullPushAdj j).left_triangle_components E.obj)

include hsq in
/-- The restriction from `D^b_{coh,Z}(W)` to `D^b_{coh,Z'}(V)` with `Z' = |j|⁻¹(Z)` is an
equivalence (`excisionEquivalence`). -/
theorem isEquivalence_supportedPull (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V)
    {Z : Set (Pts W)} (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U)
    {Z' : Set (Pts V)} (h : ptsMap j ⁻¹' Z = Z') :
    (supportedPull j (isFlat_of_isEtale B S hS hsq.isEtale) h.subset).IsEquivalence := by
  subst h
  exact (excisionEquivalence hsq hW hV hZ hZT).isEquivalence_functor

/-! ### The Verdier quotients -/

section Quotient

variable {Y : AlgebraicSpaces B S hS} {f : Y ⟶ W} (hf : IsProperHom f)

/-- The preimage of a subset of `|W| ∖ |U|` under `f : Y ⟶ W` lies in the closed complement of the
preimage of `U`. -/
theorem preimage_subset_edsComplementPoints_preimage {Z : Set (Pts W)}
    (hZT : Z ⊆ edsComplementPoints B S hS U) :
    ptsMap f ⁻¹' Z ⊆ edsComplementPoints B S hS (U.preimage f.hom) := by
  rw [edsComplementPoints_preimage]
  exact Set.preimage_mono hZT

include hsq hf in
/-- **Lemma 4.7** (`lem:excision`), (3), the equivalence on `Y`: for an elementary distinguished
square `(U ⊆ W, j : V ⟶ W)` of Noetherian algebraic spaces, a proper morphism `f : Y ⟶ W` and a
closed subset `Z` of `|W| ∖ |U|`, the restriction to `Y ×_W V` is an equivalence from
`D^b_{coh,|f|⁻¹(Z)}(Y)` to `D^b_{coh,|p|⁻¹(|j|⁻¹(Z))}(Y ×_W V)`, where `p` is the projection to
`V`.  It is (2) for the base change of the square to `Y`
(`isElementaryDistinguishedSquare_pullback_fst`), to which (1) applies as well.

Source statement: "Then [(1)] and [(2)] hold for the elementary distinguished square formed by the
open subspace $Y \times_X U$ of $Y$ and $q$. Its closed complement is $|f|^{-1}(T)$. Moreover, the
restriction to $Y \times_X V$ is an equivalence $D^b_{\operatorname{coh},|f|^{-1}(Z)}(Y) \to
D^b_{\operatorname{coh},|p|^{-1}(|j|^{-1}(Z))}(Y \times_X V)$."  The isomorphism
$\mathcal{O}_X \cong \mathbf{R}f_\ast\mathcal{O}_Y$ is not needed. -/
@[paper Lan26m "lem:excision-source" "(complexes)"]
theorem isEquivalence_supportedPull_pullback_fst (hW : IsNoetherianSpace W)
    (hV : IsNoetherianSpace V) {Z : Set (Pts W)} (hZ : IsClosed Z)
    (hZT : Z ⊆ edsComplementPoints B S hS U) :
    (supportedPull (pullback.fst f j) (isFlatHom_fst (isFlat_of_isEtale B S hS hsq.isEtale))
      (preimage_ptsMap_fst_eq f j Z).subset).IsEquivalence :=
  isEquivalence_supportedPull (isElementaryDistinguishedSquare_pullback_fst hsq f)
    (BaseChange.isNoetherianSpace_of_isProperHom _ hW hf)
    (BaseChange.isNoetherianSpace_of_isProperHom _ hV (BaseChange.isProperHom_snd hf))
    (hZ.preimage (continuous_pointsMap B S hS f.hom))
    (preimage_subset_edsComplementPoints_preimage hZT) (preimage_ptsMap_fst_eq f j Z)

include hsq hf in
/-- **Lemma 4.7** (`lem:excision`), (3), the kernels: under the restriction to `Y ×_W V`, the
objects of `D^b_{coh,|f|⁻¹(Z)}(Y)` killed by `Rf_*` are those whose restriction is killed by the
direct image to `V`.

Source statement: "Under this equivalence, the objects killed by $\mathbf{R}f_\ast$ correspond to
the objects killed by $\mathbf{R}p_\ast$." -/
@[paper Lan26m "lem:excision-source" "(kernels)"]
theorem supportedKernel_eq_inverseImage (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V)
    {Z : Set (Pts W)} (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) :
    supportedKernel f Z = (supportedKernel (pullback.snd f j) (ptsMap j ⁻¹' Z)).inverseImage
      (supportedPull (pullback.fst f j) (isFlatHom_fst (isFlat_of_isEtale B S hS hsq.isEtale))
        (preimage_ptsMap_fst_eq f j Z).subset) := by
  have := isEquivalence_supportedPull hsq hW hV hZ hZT rfl
  rw [← kernel_supportedPush f hW hf hZ, ← kernel_supportedPush _ hV (BaseChange.isProperHom_snd hf)
    (hZ.preimage (continuous_pointsMap B S hS j.hom))]
  exact Functor.kernel_eq_inverseImage_kernel_of_iso
    (supportedPushCompSupportedPullIso hW hV hf (isFlat_of_isEtale B S hS hsq.isEtale) hZ)

include hsq in
/-- **Lemma 4.7** (`lem:excision`), (3), the quotients: the restriction to `Y ×_W V` induces an
equivalence from the Verdier quotient of `D^b_{coh,|f|⁻¹(Z)}(Y)` by the kernel of `Rf_*` to that for
the projection `Y ×_W V ⟶ V` and `|j|⁻¹(Z)`.  It is compatible with the functors `Φ` by the
isomorphism `quotientPushCompSupportedPullIso`, which is induced by the base change isomorphism.

Source statement: "The restriction induces an equivalence $\mathcal{Q}_Z \to
D^b_{\operatorname{coh},|p|^{-1}(|j|^{-1}(Z))}(Y \times_X V)/\ker(\mathbf{R}p_\ast)$. The
isomorphism [of Remark 4.2 (2)] for $g = j$ induces an isomorphism between the composite of this
equivalence with $\Phi^{|j|^{-1}(Z)}_p$ and the composite of $\Phi^Z_f$ with the restriction to
$V$." -/
@[paper Lan26m "lem:excision-source" "(quotients)"]
theorem isEquivalence_quotientPull (hW : IsNoetherianSpace W) (hV : IsNoetherianSpace V)
    {Z : Set (Pts W)} (hZ : IsClosed Z) (hZT : Z ⊆ edsComplementPoints B S hS U) :
    (quotientPull hf (isFlat_of_isEtale B S hS hsq.isEtale) Z).IsEquivalence := by
  have := isEquivalence_supportedPull_pullback_fst hsq hf hW hV hZ hZT
  exact Functor.isEquivalence_mapVerdierQuotient _
    (supportedKernel_eq_inverseImage hsq hf hW hV hZ hZT) _ _

include hsq in
/-- **Lemma 4.7** (`lem:excision`), (3), the functors: for an elementary distinguished square `(U ⊆
W, j : V ⟶ W)` of Noetherian algebraic spaces, a proper morphism `f : Y ⟶ W` and a closed subset `Z`
of `|W| ∖ |U|`, the functor `Φ^Z_f` is full, faithful, essentially surjective, or has dense image,
if and only if the functor `Φ` of the projection `Y ×_W V ⟶ V` for `|j|⁻¹(Z)` has the same property.

Source statement: "In particular, $\Phi^Z_f$ is fully faithful (resp.\ an equivalence) if, and only
if, $\Phi^{|j|^{-1}(Z)}_p$ is such." -/
@[paper Lan26m "lem:excision-source"]
theorem quotientPush_iff_quotientPush_pullback_snd (hW : IsNoetherianSpace W)
    (hV : IsNoetherianSpace V) {Z : Set (Pts W)} (hZ : IsClosed Z)
    (hZT : Z ⊆ edsComplementPoints B S hS U) :
    let Φ := quotientPush f hW hf hZ
    let Φ' := quotientPush (pullback.snd f j) hV (BaseChange.isProperHom_snd hf)
      (hZ.preimage (continuous_pointsMap B S hS j.hom))
    (Φ.Full ↔ Φ'.Full) ∧ (Φ.Faithful ↔ Φ'.Faithful) ∧ (Φ.EssSurj ↔ Φ'.EssSurj) ∧
      (Φ.HasRetractDenseImage ↔ Φ'.HasRetractDenseImage) := by
  intro Φ Φ'
  have := isEquivalence_supportedPull hsq hW hV hZ hZT rfl
  have := isEquivalence_quotientPull hsq hf hW hV hZ hZT
  exact Functor.full_and_faithful_and_essSurj_and_hasRetractDenseImage_iff _ _
    (quotientPushCompSupportedPullIso hW hV hf (isFlat_of_isEtale B S hS hsq.isEtale) hZ)

end Quotient

end DCAG.DirectImageLocalization
