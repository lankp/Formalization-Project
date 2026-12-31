/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSupportSeparation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeCartesian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPointsInjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionRange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedSupport
public import Preliminaries.DerivedCategories.Triangulated.Generators

/-!
# Classical generators from a finite closed cover

If a Noetherian algebraic space $X$ is covered, as a set of points, by finitely many closed
subspaces $i_r : Z_r \to X$ and each $D^b_{coh}(Z_r)$ has a classical generator $G_r$, then
$\bigoplus_r \mathbf{R}(i_r)_* G_r$ is a classical generator of $D^b_{coh}(X)$.

## Main results

* `DCAG.AlgebraicSpace.dbCohSupported_range_le_triangEnvelope_push`: for one closed
  immersion $i : Z \to X$ and a classical generator $G$ of $D^b_{coh}(Z)$, the objects of
  $D^b_{coh}(X)$ supported on $|i|(|Z|)$ lie in $\langle \mathbf{R}i_* G \rangle$.
* `DCAG.AlgebraicSpace.triangEnvelope_biproduct_push_eq_dbCoh`: the statement above.

## References

* [Lan26g, Lemma 3.3]
* [Stacks Project](https://stacks.math.columbia.edu), Tags 07UP, 0CYZ, 0CZ1.

## Tags

classical generator, bounded coherent, closed cover
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If `P` finitely builds $D^b_{coh}(Z)$, then the images of `P` under $\mathbf{R}i_*$ finitely
build everything that $\mathbf{R}i_* D^b_{coh}(Z)$ does. -/
theorem triangEnvelope_map_push_dbCoh_le_of_le {Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X)
    (P : ObjectProperty (D B S hS Z)) [P.Nonempty] (hP : DbCoh Z ≤ P.triangEnvelope) :
    ((DbCoh Z).map (push i)).triangEnvelope ≤ (P.map (push i)).triangEnvelope := by
  have := nonempty_map_push_dbCoh i
  obtain ⟨E, hE⟩ := P.exists_prop_of_nonempty
  have : (P.map (push i)).Nonempty := ObjectProperty.nonempty_of_prop (P.prop_map_obj (push i) hE)
  rw [ObjectProperty.triangEnvelope_le_iff]
  rintro _ ⟨F, hF, ⟨e⟩⟩
  exact P.triangEnvelope_map_le (push i) _ ⟨F, hP _ hF, ⟨e⟩⟩

/-- For a closed immersion $i : Z \to X$ into a Noetherian algebraic space, if `P` finitely builds
$D^b_{coh}(Z)$, then $\mathbf{R}i_*$ of `P` finitely builds the bounded coherent objects of $X$
supported on $|i|(|Z|)$. -/
theorem dbCohSupported_range_le_triangEnvelope_push
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (P : ObjectProperty (D B S hS Z)) [P.Nonempty]
    (hP : DbCoh Z ≤ P.triangEnvelope) :
    DbCohSupported X (Set.range (ptsMap i)) ≤ (P.map (push i)).triangEnvelope :=
  (dbCohSupported_range_eq_triangEnvelope hX i hi).le.trans
    (triangEnvelope_map_push_dbCoh_le_of_le i P hP)

/-- **Two closed subsets covering a Noetherian algebraic space.**  If $|X| = |i|(|Y|) \cup |k|(|W|)$
for closed immersions $i$ and $k$, then a triangulated subcategory of $D(\mathcal{O}_X)$ containing
$\langle \mathbf{R}i_* D^b_{coh}(Y) \rangle$ and $\langle \mathbf{R}k_* D^b_{coh}(W) \rangle$
contains $D^b_{coh}(X)$: a coherent module is an extension of a coherent module supported on
$|k|(|W|)$ by one supported on $|i|(|Y|)$ (Stacks 07UP). -/
theorem dbCoh_le_of_range_union_eq_univ
    {Y W X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Y ⟶ X) (k : W ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (hk : IsClosedImmersion B S hS k.hom)
    (hcov : Set.range (ptsMap i) ∪ Set.range (ptsMap k) = Set.univ)
    (P : ObjectProperty (D B S hS X)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    (hPi : ((DbCoh Y).map (push i)).triangEnvelope ≤ P)
    (hPk : ((DbCoh W).map (push k)).triangEnvelope ≤ P) : DbCoh X ≤ P := by
  intro E hE
  refine prop_of_forall_prop_single_homology P hE.1.1 fun n ↦ ?_
  have hM := ((dbCoh_iff_of_isNoetherian hX E).1 hE).2 n
  let M := (DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E
  let T := supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj M)
  have : SheafOfModules.IsFiniteTypeOnSite M := hM.toIsCoherentOnSite.toIsFiniteTypeOnSite
  have hT : IsClosed T := isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2 M
  have hc {V : AlgebraicSpaces B S hS} (j : V ⟶ X) (hj : IsClosedImmersion B S hS j.hom) :
      IsClosed (T ∩ Set.range (ptsMap j)) :=
    hT.inter (isClosedMap_ptsMap_of_isProperHom j
      (isProper_of_isClosedImmersion B S hS V.2 X.2 j.hom hj)).isClosed_range
  obtain ⟨M₁, M₂, a, p, w, hex, hM₁, hM₂, hs₁, hs₂⟩ :=
    exists_shortExact_coherent_supportOfSheaf_subset B S hS X hX M hM _ _
      (hc k hk) (hc i hi)
      (by rw [← Set.inter_union_distrib_left, Set.union_comm, hcov, Set.inter_univ]; rfl)
  exact P.ext_of_isTriangulatedClosed₂ _ hex.singleTriangle_distinguished
    (hPi _ (prop_single_of_isCoherent_of_supportOfSheaf_subset hX i hi hM₁
      (hs₁.trans Set.inter_subset_right)))
    (hPk _ (prop_single_of_isCoherent_of_supportOfSheaf_subset hX k hk hM₂
      (hs₂.trans Set.inter_subset_right)))

/-- **A finite union of closed subspaces**: for closed immersions $i_0, \ldots, i_n$ into $X$ there
is a closed immersion $i' : Z' \to X$ whose image is the union of the images of the $i_r$, and
through which every $i_r$ factors, by closed immersions covering $|Z'|$. -/
theorem exists_closedImmersion_factorization {X : AlgebraicSpaces B S hS} {n : ℕ}
    {Z : Fin (n + 1) → AlgebraicSpaces B S hS} (i : ∀ r, Z r ⟶ X)
    (hi : ∀ r, IsClosedImmersion B S hS (i r).hom) :
    ∃ (Z' : AlgebraicSpaces B S hS) (i' : Z' ⟶ X) (k : ∀ r, Z r ⟶ Z'),
      IsClosedImmersion B S hS i'.hom ∧ (∀ r, IsClosedImmersion B S hS (k r).hom) ∧
        (∀ r, k r ≫ i' = i r) ∧ ⋃ r, Set.range (ptsMap (k r)) = Set.univ ∧
        Set.range (ptsMap i') = ⋃ r, Set.range (ptsMap (i r)) := by
  obtain ⟨Y, hY, hYr⟩ := exists_closedSubspace_range_eq_iUnion B S hS X n
    fun r ↦ closedSubspaceOfIsClosedImmersion B S hS (i r) (hi r)
  simp only [range_pointsMap_ι_closedSubspaceOfIsClosedImmersion] at hYr
  let Z' : AlgebraicSpaces B S hS := ⟨Y.1.toFunctor, Y.2.1⟩
  let i' : Z' ⟶ X := ObjectProperty.homMk Y.1.ι
  let k (r) : Z r ⟶ Z' :=
    ObjectProperty.homMk (Subfunctor.toRange (i r).hom ≫ Subfunctor.homOfLe (hY r))
  have hk (r) : k r ≫ i' = i r := ObjectProperty.hom_ext _ rfl
  refine ⟨Z', i', k, Y.2.2, fun r ↦ isClosedImmersion_of_comp_mono B S hS (k r).hom Y.1.ι (hi r),
    hk, Set.eq_univ_of_forall fun z ↦ ?_, hYr⟩
  obtain ⟨r, w, hw⟩ := Set.mem_iUnion.1 (hYr.le ⟨z, rfl⟩)
  refine Set.mem_iUnion.2 ⟨r, w, pointsMap_hom_injective_of_isClosedImmersion B S hS i' Y.2.2 ?_⟩
  exact (pointsMap_comp_apply B S hS (k r).hom i'.hom w).symm.trans hw

/-- If $G_r$ generates $D^b_{coh}(Z_r)$, then the objects $\mathbf{R}(i_r)_* G_r$ generate the image
of $D^b_{coh}(Z_r)$ under $\mathbf{R}(i_r)_*$. -/
private lemma triangEnvelope_map_push_dbCoh_le_ofObj {m : ℕ} {X : AlgebraicSpaces B S hS}
    {Z : Fin (m + 1) → AlgebraicSpaces B S hS} (i : ∀ r, Z r ⟶ X) (G : ∀ r, D B S hS (Z r))
    (r : Fin (m + 1)) (hG : DbCoh (Z r) ≤ (ObjectProperty.singleton (G r)).triangEnvelope) :
    ((DbCoh (Z r)).map (push (i r))).triangEnvelope ≤
      (ObjectProperty.ofObj fun r ↦ (push (i r)).obj (G r)).triangEnvelope := by
  refine (triangEnvelope_map_push_dbCoh_le_of_le (i r) _ hG).trans ?_
  have : ((ObjectProperty.singleton (G r)).map (push (i r))).Nonempty :=
    ObjectProperty.nonempty_of_prop (ObjectProperty.prop_map_obj _ (push (i r))
      ((ObjectProperty.singleton_iff _ _).2 rfl))
  have : (ObjectProperty.ofObj fun r ↦ (push (i r)).obj (G r)).Nonempty :=
    ObjectProperty.nonempty_of_prop (ObjectProperty.ofObj_apply _ r)
  rw [ObjectProperty.triangEnvelope_le_iff]
  rintro _ ⟨F, hF, ⟨e⟩⟩
  obtain rfl := (ObjectProperty.singleton_iff _ _).1 hF
  exact ObjectProperty.prop_of_iso _ e
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.ofObj_apply _ r))

/-- Let the closed cover $i_r$ factor, except for its last member, as $i_r = i' \circ k_r$.  Then
the objects $\mathbf{R}(i_r)_* G_r$ generate the image under $\mathbf{R}i'_*$ of the objects
$\mathbf{R}(k_r)_* G_r$. -/
private lemma triangEnvelope_map_push_ofObj_le {n : ℕ} {X Z' : AlgebraicSpaces B S hS}
    {Z : Fin (n + 1 + 1) → AlgebraicSpaces B S hS} (i : ∀ r, Z r ⟶ X) (i' : Z' ⟶ X)
    (k : ∀ r : Fin (n + 1), Z r.castSucc ⟶ Z') (hki : ∀ r, k r ≫ i' = i r.castSucc)
    (G : ∀ r, D B S hS (Z r)) :
    ((ObjectProperty.ofObj fun r ↦ (push (k r)).obj (G r.castSucc)).map (push i')).triangEnvelope ≤
      (ObjectProperty.ofObj fun r ↦ (push (i r)).obj (G r)).triangEnvelope := by
  have : (ObjectProperty.ofObj fun r ↦ (push (i r)).obj (G r)).Nonempty :=
    ObjectProperty.nonempty_of_prop (ObjectProperty.ofObj_apply _ 0)
  have : ((ObjectProperty.ofObj fun r ↦ (push (k r)).obj (G r.castSucc)).map (push i')).Nonempty :=
    ObjectProperty.nonempty_of_prop
      (ObjectProperty.prop_map_obj _ (push i') (ObjectProperty.ofObj_apply _ 0))
  rw [ObjectProperty.triangEnvelope_le_iff]
  rintro _ ⟨_, ⟨r⟩, ⟨e⟩⟩
  refine ObjectProperty.prop_of_iso _ (Iso.trans ?_ e)
    (ObjectProperty.le_triangEnvelope _ _ (ObjectProperty.ofObj_apply _ r.castSucc))
  exact (eqToIso (by rw [hki]) : _ ≅ (push (k r ≫ i')).obj (G r.castSucc)) ≪≫
    ((smallEtaleDerivedPushforwardCompIso B S hS (k r) i').app _).symm

/-- A family of objects, each of which generates $D^b_{coh}$ of one member of a finite closed cover
of a Noetherian algebraic space $X$, generates $D^b_{coh}(X)$ after direct image. -/
theorem dbCoh_le_triangEnvelope_ofObj_push (n : ℕ) :
    ∀ {X : AlgebraicSpaces B S hS} (_ : IsNoetherianSpace X)
      {Z : Fin (n + 1) → AlgebraicSpaces B S hS} (i : ∀ r, Z r ⟶ X)
      (_ : ∀ r, IsClosedImmersion B S hS (i r).hom)
      (_ : ⋃ r, Set.range (ptsMap (i r)) = Set.univ) (G : ∀ r, D B S hS (Z r))
      (_ : ∀ r, DbCoh (Z r) ≤ (ObjectProperty.singleton (G r)).triangEnvelope),
      DbCoh X ≤ (ObjectProperty.ofObj fun r ↦ (push (i r)).obj (G r)).triangEnvelope := by
  induction n with
  | zero =>
    intro X hX Z i hi hcov G hG E hE
    have h : supp X E ⊆ Set.range (ptsMap (i 0)) := by
      intro x _
      obtain ⟨r, hr⟩ := Set.mem_iUnion.1 (hcov.ge (Set.mem_univ x))
      rwa [Fin.fin_one_eq_zero r] at hr
    exact triangEnvelope_map_push_dbCoh_le_ofObj i G 0 (hG 0) _
      ((dbCohSupported_range_eq_triangEnvelope hX (i 0) (hi 0)).le _ ⟨hE, h⟩)
  | succ n ih =>
    intro X hX Z i hi hcov G hG
    obtain ⟨Z', i', k, hi', hk, hki, hkcov, hr⟩ :=
      exists_closedImmersion_factorization (fun r ↦ i (Fin.castSucc r)) fun r ↦ hi _
    have hZ' := isNoetherianSpace_of_isProperHom i' hX
      (isProper_of_isClosedImmersion B S hS Z'.2 X.2 i'.hom hi')
    have : (ObjectProperty.ofObj fun r ↦ (push (i r)).obj (G r)).Nonempty :=
      ObjectProperty.nonempty_of_prop (ObjectProperty.ofObj_apply _ 0)
    let P' := ObjectProperty.ofObj fun r ↦ (push (k r)).obj (G r.castSucc)
    have hP' : P'.Nonempty := ObjectProperty.nonempty_of_prop (ObjectProperty.ofObj_apply _ 0)
    refine dbCoh_le_of_range_union_eq_univ hX i' (i (Fin.last _)) hi' (hi _) ?_ _
      ((triangEnvelope_map_push_dbCoh_le_of_le i' P'
        (ih hZ' k hk hkcov (fun r ↦ G r.castSucc) fun r ↦ hG _)).trans
          (triangEnvelope_map_push_ofObj_le i i' k hki G))
      (triangEnvelope_map_push_dbCoh_le_ofObj i G _ (hG _))
    rw [hr, ← hcov]
    ext x
    simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ']

/-- **Lemma 3.3** (`lem:classical_generation_from_irreducible_components`).  Let $X$ be a
Noetherian algebraic space and $i_r : Z_r \to X$, $r = 1, \ldots, n$ with $n \geq 1$, closed
immersions covering $|X|$ such that each $D^b_{coh}(Z_r)$ has a classical generator $G_r$.  Then
$\bigoplus_r \mathbf{R}(i_r)_* G_r$ is a classical generator of $D^b_{coh}(X)$.

Source statement: Let $X$ be a Noetherian algebraic space.  Suppose $|X| = \cup_{r=1}^n
|i_r|(|Z_r|)$ where $i_r\colon Z_r \hookrightarrow X$ are closed immersions such that each
$D^b_{\operatorname{coh}}(Z_r)$ admits a classical generator $G_r$.  Then
$D^b_{\operatorname{coh}}(X)$ is classically generated by $G:=\oplus_{r=1}^n \mathbf{R}
(i_r)_\ast G_r$. -/
@[paper Lan26g "lem:classical_generation_from_irreducible_components"]
theorem triangEnvelope_biproduct_push_eq_dbCoh {n : ℕ}
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    {Z : Fin (n + 1) → AlgebraicSpaces B S hS} (i : ∀ r, Z r ⟶ X)
    (hi : ∀ r, IsClosedImmersion B S hS (i r).hom)
    (hcov : ⋃ r, Set.range (ptsMap (i r)) = Set.univ) (G : ∀ r, D B S hS (Z r))
    (hG : ∀ r, (ObjectProperty.singleton (G r)).triangEnvelope = DbCoh (Z r)) :
    (ObjectProperty.singleton (⨁ fun r ↦ (push (i r)).obj (G r))).triangEnvelope = DbCoh X := by
  rw [ObjectProperty.triangEnvelope_singleton_biproduct]
  refine le_antisymm ?_ (dbCoh_le_triangEnvelope_ofObj_push n hX i hi hcov G fun r ↦ (hG r).ge)
  have := isStableUnderRetracts_dbCoh hX
  have : (ObjectProperty.ofObj fun r ↦ (push (i r)).obj (G r)).Nonempty :=
    ObjectProperty.nonempty_of_prop (ObjectProperty.ofObj_apply _ 0)
  rw [ObjectProperty.triangEnvelope_le_iff, ObjectProperty.ofObj_le_iff]
  exact fun r ↦ BaseChange.dbCoh_push_of_isProper (i r) hX
    (isProper_of_isClosedImmersion B S hS (Z r).2 X.2 (i r).hom (hi r))
    ((hG r).le _ (ObjectProperty.le_triangEnvelope _ _ ((ObjectProperty.singleton_iff _ _).2 rfl)))

end DCAG.AlgebraicSpace
