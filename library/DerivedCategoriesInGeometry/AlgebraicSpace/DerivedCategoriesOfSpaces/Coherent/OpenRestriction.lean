/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.CountablyGeneratedPushforward
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteTypeQuotient
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactOpenSubspace
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.SequentialColimit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.ClopenSplit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.NoetherianDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.OpenPushforward
public import Preliminaries.DerivedCategories.HomotopyColimitHomology
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.VerdierLocalization.AdjunctionLocalization
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded

/-!
# Restriction of bounded coherent complexes to an open subspace

Let `j : U ⟶ X` be an open immersion into a Noetherian algebraic space.  The restriction
$D^b_{coh}(X) \to D^b_{coh}(U)$ is the Verdier localization at the complexes supported on the
complement of `U`.

## Main results

* `DCAG.AlgebraicSpace.isLocalization_lift_ι_comp_pull`: the statement above.
* `DCAG.AlgebraicSpace.isLocalization_lift_ι_comp_pull_of_isClosed`: the version for the
  complexes supported on a closed subset of `|U|` and on its closure in `|X|`.
* `DCAG.AlgebraicSpace.exists_dbCoh_nonempty_pull_iso`: a bounded coherent complex on `U` is
  the restriction of one on `X`.

## References

* [Lan26c, Lemmas A.4, A.5]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
open AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

open DerivedCategoryB (derivedCategoryB derivedCategoryBBounded IsBounded)

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] isGrothendieckAbelian_modules hasExactColimitsOfShape_nat_modules
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U X : AlgebraicSpaces B S hS}

/-! ### Cohomology of the restriction -/

/-- The cohomology of the restriction of a complex along an étale morphism is the restriction of
its cohomology. -/
def pullCompHomologyFunctorIso (j : U ⟶ X) (hj : IsEtale B S hS j.hom) (n : ℤ) :
    pull j ⋙ DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS U.1 U.2) n ≅
      DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n ⋙
        etaleModulePullback B S hS j hj :=
  Functor.isoWhiskerRight (smallEtaleDerivedModulePullbackIsoEtale B S hS j hj) _ ≪≫
    (etaleModulePullback B S hS j hj).mapDerivedCategoryHomologyIso n

/-- If a morphism of complexes is injective on the `n`-th cohomology, so is its restriction along an
étale morphism. -/
theorem mono_homologyFunctor_map_pull_map (j : U ⟶ X) (hj : IsEtale B S hS j.hom) {E F : D B S hS X}
    (f : E ⟶ F) (n : ℤ)
    (h : Mono ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).map f)) :
    Mono ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS U.1 U.2) n).map
      ((pull j).map f)) := by
  have hf := (pullCompHomologyFunctorIso j hj n).hom.naturality f
  have hE : Mono ((pullCompHomologyFunctorIso j hj n).hom.app E) :=
    (Iso.isIso_hom ((pullCompHomologyFunctorIso j hj n).app E)).mono_of_iso
  have : Mono ((pullCompHomologyFunctorIso j hj n).hom.app E ≫
      (etaleModulePullback B S hS j hj).map
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).map f)) :=
    mono_comp' hE inferInstance
  exact @mono_of_mono _ _ _ _ _ _ ((pullCompHomologyFunctorIso j hj n).hom.app F) (hf ▸ this)

/-- The restriction of a bounded complex along an étale morphism is bounded. -/
theorem isBounded_pull_obj (j : U ⟶ X) (hj : IsEtale B S hS j.hom) {E : D B S hS X}
    (hE : IsBounded E) : IsBounded ((pull j).obj E) := by
  have h (n : ℤ) (h : IsZero ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E)) :=
    ((etaleModulePullback B S hS j hj).map_isZero h).of_iso
      ((pullCompHomologyFunctorIso j hj n).app E)
  obtain ⟨⟨a, ha⟩, b, hb⟩ := hE
  exact ⟨⟨a, fun n hn ↦ h n (ha n hn)⟩, b, fun n hn ↦ h n (hb n hn)⟩

/-- Restriction along an étale morphism preserves the bounded complexes with countably generated
cohomology. -/
theorem derivedCategoryBBounded_isCountablyGenerated_pull (j : U ⟶ X)
    (hj : IsEtale B S hS j.hom) {E : D B S hS X}
    (hE : derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2) E) :
    derivedCategoryBBounded (isCountablyGenerated B S hS U.1 U.2) ((pull j).obj E) :=
  ⟨isBounded_pull_obj j hj hE.1, fun n ↦ IsCountablyGenerated.of_iso
    ((hE.2 n).etaleModulePullback j hj) ((pullCompHomologyFunctorIso j hj n).app E).symm⟩

/-- A complex restricts to zero on an open subspace if and only if it is supported on the
complement. -/
theorem isZero_pull_obj_iff_cohomologySupportedOn (j : U ⟶ X) (hj : IsEtale B S hS j.hom)
    (E : D B S hS X) : IsZero ((pull j).obj E) ↔
      Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2
        (Set.range (pointsMap B S hS U.1 j.hom))ᶜ E := by
  let e := (smallEtaleDerivedModulePullbackIsoEtale B S hS j hj).app E
  exact ⟨fun h ↦ cohomologySupportedOn_compl_range_of_isZero_etaleModulePullback B S hS j hj E
      (h.of_iso e.symm),
    fun h ↦ (isZero_etaleModulePullback_mapDerivedCategory_of_disjoint B S hS j hj _ E h
      disjoint_compl_right).of_iso e⟩

/-- Restriction preserves homotopy colimits. -/
theorem isHomotopyColimitWith_pull (j : U ⟶ X)
    [HasColimitsOfShape (Discrete ℕ) (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))]
    [HasColimitsOfShape (Discrete ℕ) (DerivedCategory (Space.Modules.{u, u} B S hS U.1 U.2))]
    {F : ℕ ⥤ DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)}
    {E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)} {c : ∀ s, F.obj s ⟶ E}
    (h : IsHomotopyColimitWith F E c) :
    let P : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2) ⥤
      DerivedCategory (Space.Modules.{u, u} B S hS U.1 U.2) := pull j
    IsHomotopyColimitWith (F ⋙ P) (P.obj E) fun s ↦ P.map (c s) := by
  intro P
  let : P.CommShift ℤ := commShift_smallEtaleDerivedModulePullback B S hS j
  have : P.IsTriangulated := isTriangulated_smallEtaleDerivedModulePullback B S hS j
  have : P.IsLeftAdjoint := (pullPushAdj j).isLeftAdjoint
  exact h.map P

/-! ### Open subspaces of a Noetherian space -/

/-- **Reminder 4.3** (`remind:pointwise-etale-noetherian`): an open subspace of a Noetherian
algebraic space is Noetherian.

Source statement: "Let $X$ be a Noetherian algebraic space. Note that every quasi-compact
quasi-separated algebraic space \'{e}tale over $X$ is Noetherian. Moreover, every open subspace of
$X$ is such a space."  The first sentence is Lemma 2.4 (5),
`isNoetherianSpace_of_isEtale_of_isQuasiCompactSpace`. -/
@[paper Lan26m "remind:pointwise-etale-noetherian"]
theorem isNoetherianSpace_of_isOpenImmersion
    (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) :
    IsNoetherianSpace U :=
  isNoetherian_of_isOpenImmersion_of_isQuasiCompactSpace B S hS B.contains_terminal U.2 X.2 j.hom hj
    (isQuasiCompactSpace_of_isImmersion_of_isNoetherian B S hS B.contains_terminal X.2 U.2 hX j.hom
      (isImmersion_of_isOpenImmersion B S hS hj)) hX

/-- A bounded coherent complex on a Noetherian algebraic space has countably generated
cohomology. -/
theorem derivedCategoryBBounded_isCountablyGenerated_of_dbCoh
    (hX : IsNoetherianSpace X) {E : D B S hS X} (hE : DbCoh X E) :
    derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2) E := by
  obtain ⟨hb, hc⟩ := (BaseChange.dbCoh_iff_of_isNoetherian hX E).1 hE
  exact ⟨hb, fun n ↦ .of_isCoherent (hc n)⟩

/-- Restriction along an étale morphism of Noetherian algebraic spaces preserves the bounded
coherent complexes. -/
theorem dbCoh_pull_obj_of_isEtale (hX : IsNoetherianSpace X)
    (hU : IsNoetherianSpace U) (j : U ⟶ X) (hj : IsEtale B S hS j.hom) {E : D B S hS X}
    (hE : DbCoh X E) : DbCoh U ((pull j).obj E) := by
  obtain ⟨hb, hc⟩ := (BaseChange.dbCoh_iff_of_isNoetherian hX E).1 hE
  have : Fact (HasEtaleLocalProperty B S hS U.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hU.2.2⟩
  exact (BaseChange.dbCoh_iff_of_isNoetherian hU _).2
    ⟨isBounded_pull_obj j hj hb, fun n ↦ isCoherent_of_iso B S hS U.2
      (homologyPullIsoOfIsFlat j (isFlat_of_isEtale B S hS hj) n E).symm
        (isCoherent_modulePullback B S hS j _ (hc n))⟩

/-- Restriction to an open subspace of a Noetherian algebraic space, on $D^b_{coh}(X)$, takes values
in $D^b_{coh}(U)$. -/
theorem dbCoh_ι_comp_pull_obj (hX : IsNoetherianSpace X)
    (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) (E : (DbCoh X).FullSubcategory) :
    DbCoh U (((DbCoh X).ι ⋙ pull j).obj E) :=
  dbCoh_pull_obj_of_isEtale hX (isNoetherianSpace_of_isOpenImmersion hX j hj) j
    (isEtale_of_isOpenImmersion B S hS hj) E.property

/-- The derived direct image along an open immersion into a Noetherian algebraic space preserves the
bounded complexes with countably generated cohomology. -/
theorem derivedCategoryBBounded_isCountablyGenerated_push
    (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) {E : D B S hS U}
    (hE : derivedCategoryBBounded (isCountablyGenerated B S hS U.1 U.2) E) :
    derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2) ((push j).obj E) := by
  have hU := isNoetherianSpace_of_isOpenImmersion hX j hj
  have hq : Dqc U E := fun n ↦ (hE.2 n).isQuasicoherentOnSite
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ := (Perfectness.dbqc_iff E).1 ⟨hE.1, hq⟩
  obtain ⟨N, hN⟩ := exists_isLE_derivedModulePushforward_obj j
    (isQuasiCompact_of_isImmersion_of_isNoetherian B S hS B.contains_terminal X.2 U.2 hX j.hom
      (isImmersion_of_isOpenImmersion B S hS hj))
    (WeakApproximability.isQuasiSeparated_of_isOpenImmersion j hj) hX.1
  have hc : derivedCategoryB (isCountablyGenerated B S hS X.1 X.2) ((push j).obj E) := fun n ↦
    IsCountablyGenerated.of_iso (derivedCategoryB_isCountablyGenerated_derivedPushforward hU hX j
      (isLocallyOfFiniteType_of_isEtale' B S hS _ (isEtale_of_isOpenImmersion B S hS hj))
      (DCAG.DerivedFunctor.totalRightDerived (modulePushforward B S hS j))
      ((DCAG.DerivedFunctor.homotopyMap (modulePushforward B S hS j)).totalRightDerivedUnit
        DerivedCategory.Qh (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ))) hE.2 n)
      ((DerivedCategory.homologyFunctor _ n).mapIso
        ((smallEtaleDerivedModulePushforwardIso B S hS j).app E)).symm
  exact ⟨((Perfectness.dbqc_iff _).2 ⟨⟨a, b + N, Perfectness.isGE_push j E a ha, hN E hq b hb⟩,
    fun n ↦ (hc n).isQuasicoherentOnSite⟩).1, hc⟩

/-- For an open immersion `j` into a Noetherian algebraic space, the counit `Lj^*Rj_*M ⟶ M` is an
isomorphism for `M` in $D_{qc}(U)$. -/
theorem isIso_counit_app_pullPushAdj (hX : IsNoetherianSpace X)
    (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) {M : D B S hS U} (hM : Dqc U M) :
    IsIso ((pullPushAdj j).counit.app M) := by
  have : Mono j.hom := mono_of_isOpenImmersion B S hS j.hom hj
  have : Mono j := (ObjectProperty.ι _).mono_of_mono_map this
  exact Mates.isIso_counit_app_of_mono j (isFlat_of_isEtale B S hS
    (isEtale_of_isOpenImmersion B S hS hj)) (isQuasiCompact_of_isImmersion_of_isNoetherian B S hS
      B.contains_terminal
      X.2 U.2 hX j.hom (isImmersion_of_isOpenImmersion B S hS hj))
        (WeakApproximability.isQuasiSeparated_of_isOpenImmersion j hj) M hM

/-! ### The localization -/

/-- Let `E` be a complex on a Noetherian algebraic space `X` with bounded and countably generated
cohomology.  Then `E` is the homotopy colimit of a sequence of bounded coherent complexes `Fₛ`, all
in degrees `≥ a` as `E` is, whose cohomology injects into that of `E`. -/
theorem exists_isHomotopyColimitWith_dbCoh
    (hX : IsNoetherianSpace X) {E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)}
    (hE : derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2) E) :
    ∃ (F : ℕ ⥤ DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))
      (c : ∀ s, F.obj s ⟶ E) (a : ℤ), IsHomotopyColimitWith F E c ∧
      E.IsGE a ∧ ∀ s, (F.obj s).IsGE a ∧ DbCoh X (F.obj s) ∧ ∀ n, Mono
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).map (c s)) := by
  obtain ⟨⟨a, b, ha, hb⟩, -⟩ :=
    (Perfectness.dbqc_iff E).1 ⟨hE.1, fun n ↦ (hE.2 n).isQuasicoherentOnSite⟩
  obtain ⟨L, c, h, hL⟩ := exists_isHomotopyColimitWith_of_isCountablyGenerated hX E a b hE.2
  refine ⟨L ⋙ DerivedCategory.Q, c, a, h, ha, fun s ↦ ⟨(hL s).1, ?_, fun n ↦ ((hL s).2.2 n).2⟩⟩
  exact (BaseChange.dbCoh_iff_of_isNoetherian hX _).2
    ⟨((Perfectness.dbqc_iff (DerivedCategory.Q.obj (L.obj s))).2 ⟨⟨a, b, (hL s).1, (hL s).2.1⟩,
      fun n ↦ ((hL s).2.2 n).1.toIsQuasicoherentOnSite⟩).1, fun n ↦ ((hL s).2.2 n).1⟩

/-- **A morphism from a bounded coherent complex to a complex which vanishes on `U` factors through
a bounded coherent complex which vanishes on `U` and whose cohomology injects into that of the
target**, if the target is bounded with countably generated cohomology. -/
theorem exists_dbCoh_kernel_pull_fac (hX : IsNoetherianSpace X)
    (j : U ⟶ X) (hj : IsEtale B S hS j.hom) {E G : D B S hS X} (f : E ⟶ G) (hE : DbCoh X E)
    (hG : derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2) G)
    (hG' : IsZero ((pull j).obj G)) :
    ∃ (Z : D B S hS X) (a : E ⟶ Z) (b : Z ⟶ G), DbCoh X Z ∧ IsZero ((pull j).obj Z) ∧
      (∀ n, Mono
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).map b)) ∧
        a ≫ b = f := by
  have := hasColimitsOfShape_discrete_nat X
  obtain ⟨F, c, a, h, ha, hF⟩ := exists_isHomotopyColimitWith_dbCoh hX hG
  obtain ⟨⟨_, n, -, hn⟩, -⟩ := (Perfectness.dbqc_iff E).1 hE.1
  obtain ⟨s, -, w, hw⟩ := (exists_comp_eq_and_exists_comp_map_eq_zero_of_isCoherent hX h ha
    (fun s ↦ (hF s).1) (fun s ↦ (hF s).2.1.1.2) hn
    ((BaseChange.dbCoh_iff_of_isNoetherian hX E).1 hE).2 0).1 f
  refine ⟨F.obj s, w, c s, (hF s).2.1, ?_, (hF s).2.2, hw⟩
  rw [DerivedCategory.isZero_iff_forall_isZero_homology]
  intro n
  have := (hF s).2.2 n
  have hz : IsZero ((etaleModulePullback B S hS j hj).obj ((DerivedCategory.homologyFunctor
      (Space.Modules.{u, u} B S hS X.1 X.2) n).obj G)) :=
    ((DerivedCategory.homologyFunctor _ n).map_isZero hG').of_iso
      ((pullCompHomologyFunctorIso j hj n).app G).symm
  let H := DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n
  exact (IsZero.of_mono ((etaleModulePullback B S hS j hj).map (H.map (c s))) hz).of_iso
    ((pullCompHomologyFunctorIso j hj n).app (F.obj s))

/-- **A sequence with injective cohomology and bounded coherent homotopy colimit is stationary.**
Let `E` in $D^b_{coh}(X)$ be the homotopy colimit of a sequence `Fₛ` whose cohomology injects into
that of `E`, on a Noetherian algebraic space.  Then `Fₛ ⟶ E` is an isomorphism for some `s`. -/
theorem exists_isIso_of_isHomotopyColimitWith
    (hX : IsNoetherianSpace X)
    [HasColimitsOfShape (Discrete ℕ) (DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2))]
    {F : ℕ ⥤ DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)}
    {E : DerivedCategory (Space.Modules.{u, u} B S hS X.1 X.2)} {c : ∀ s, F.obj s ⟶ E}
    (h : IsHomotopyColimitWith F E c) (hE : DbCoh X E)
    (hF : ∀ s n, Mono
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).map (c s))) :
    ∃ s, IsIso (c s) := by
  let H (n : ℤ) := DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n
  obtain ⟨⟨⟨a, ha⟩, b, hb⟩, hc⟩ := (BaseChange.dbCoh_iff_of_isNoetherian hX E).1 hE
  -- in each degree the cohomology is an increasing union of submodules, which is stationary
  have hs (n : ℤ) : ∃ s, ∀ m, s ≤ m → IsIso ((H n).map (c m)) := by
    obtain ⟨t, ⟨ht⟩, htc⟩ :=
      DerivedCategory.exists_isColimit_homologyFunctor_of_isHomotopyColimitWith.{u} h n
    obtain ⟨s, hs⟩ := exists_forall_isIso_of_isColimit_of_mono ht
      (fun m ↦ (htc m).symm ▸ hF m n) hX.1 (SheafOfModules.isFiniteType_of_presheaf_isFiniteType _
        (hc n).toIsCoherentOnSite.isFiniteType)
    exact ⟨s, fun m hm ↦ htc m ▸ hs m hm⟩
  choose s hs using hs
  -- only finitely many degrees matter
  refine ⟨(Finset.Icc a b).sup s, (DerivedCategory.isIso_iff _ _).2 fun n ↦ ?_⟩
  by_cases hn : n ∈ Finset.Icc a b
  · exact hs n _ (Finset.le_sup hn)
  · have hz : IsZero ((H n).obj E) := by
      rcases lt_or_ge n a with h | h
      · exact ha n h
      · exact hb n (not_le.1 fun h' ↦ hn (Finset.mem_Icc.2 ⟨h, h'⟩))
    have := hF ((Finset.Icc a b).sup s) n
    exact (IsZero.of_mono ((H n).map (c _)) hz).isIso hz _

/-- For `j : U ⟶ X` étale, the kernel of `Lj^*` consists of the objects with cohomology supported on
the complement of the image of `j`. -/
private lemma kernel_pull_eq_cohomologySupportedOn (j : U ⟶ X) (hj : IsEtale B S hS j.hom) :
    (pull j).kernel = Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2
      (Set.range (pointsMap B S hS U.1 j.hom))ᶜ :=
  funext fun E ↦ propext (isZero_pull_obj_iff_cohomologySupportedOn j hj E)

/-- On a Noetherian algebraic space, the bounded objects with countably generated cohomology form a
triangulated subcategory, closed under isomorphisms. -/
private lemma isTriangulated_derivedCategoryBBounded_isCountablyGenerated
    (hX : IsNoetherianSpace X) :
    (derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2) :
      ObjectProperty (D B S hS X)).IsTriangulated ∧
    (derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2) :
      ObjectProperty (D B S hS X)).IsClosedUnderIsomorphisms := by
  have := isWeakSerreClass_isCountablyGenerated (hX := X.2) hX.2.2
  exact ⟨DerivedCategoryB.derivedCategoryBBounded_isTriangulated
      (isCountablyGenerated B S hS X.1 X.2) (WeakSerre.isWeakSerre_of_isWeakSerreClass _),
    DerivedCategoryB.derivedCategoryBBounded_isClosedUnderIsomorphisms
      (isCountablyGenerated B S hS X.1 X.2) (WeakSerre.isWeakSerre_of_isWeakSerreClass _)⟩

/-- **A bounded coherent complex on an open subspace extends**: for an open immersion `j : U ⟶ X`
into a Noetherian algebraic space and `M` in $D^b_{coh}(U)$ there is `E` in $D^b_{coh}(X)$ with
`Lj^*E ≅ M`, whose cohomology injects into that of `Rj_*M`. -/
theorem exists_dbCoh_nonempty_pull_iso
    (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) {M : D B S hS U}
    (hM : DbCoh U M) : ∃ (E : D B S hS X) (c : E ⟶ (push j).obj M), DbCoh X E ∧
      (∀ n, Mono
        ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).map c)) ∧
        Nonempty ((pull j).obj E ≅ M) := by
  have hj' := isEtale_of_isOpenImmersion B S hS hj
  have hU := isNoetherianSpace_of_isOpenImmersion hX j hj
  have := hasColimitsOfShape_discrete_nat X
  have := hasColimitsOfShape_discrete_nat U
  have hε : IsIso ((pullPushAdj j).counit.app M) := isIso_counit_app_pullPushAdj hX j hj hM.1.2
  let ε : (pull j).obj ((push j).obj M) ≅ M := asIso ((pullPushAdj j).counit.app M)
  obtain ⟨F, c, a, h, -, hF⟩ := exists_isHomotopyColimitWith_dbCoh hX
    (derivedCategoryBBounded_isCountablyGenerated_push hX j hj
      (derivedCategoryBBounded_isCountablyGenerated_of_dbCoh hU hM))
  -- `M` is the homotopy colimit of the restrictions, whose cohomology injects into that of `M`
  obtain ⟨s, hs⟩ := exists_isIso_of_isHomotopyColimitWith hU (isHomotopyColimitWith_pull j h)
    ((DbCoh U).prop_of_iso ε.symm hM)
      fun s n ↦ mono_homologyFunctor_map_pull_map j hj' (c s) n ((hF s).2.2 n)
  replace hs : IsIso ((pull j).map (c s)) := hs
  exact ⟨F.obj s, c s, (hF s).2.1, (hF s).2.2, ⟨asIso ((pull j).map (c s)) ≪≫ ε⟩⟩

/-- **Lemma A.4** ([Lan26c]).  Let `j : U ⟶ X` be an open immersion into a Noetherian algebraic
space.  The functor `Lj^*` restricts to a functor $D^b_{coh}(X) \to D^b_{coh}(U)$, which is the
Verdier localization at the bounded coherent complexes supported on the complement of `U`. -/
theorem isLocalization_lift_ι_comp_pull
    (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) :
    ((DbCoh U).lift ((DbCoh X).ι ⋙ pull j) (dbCoh_ι_comp_pull_obj hX j hj)).IsLocalization
      (ObjectProperty.inverseImage (Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2
        (Set.range (pointsMap B S hS U.1 j.hom))ᶜ) (DbCoh X).ι).trW := by
  have hj' := isEtale_of_isOpenImmersion B S hS hj
  have hU := isNoetherianSpace_of_isOpenImmersion hX j hj
  obtain ⟨_, _⟩ := isTriangulated_derivedCategoryBBounded_isCountablyGenerated hX
  rw [← kernel_pull_eq_cohomologySupportedOn j hj']
  exact (pullPushAdj j).isLocalization_lift_ι_comp_of_le
    (A₂ := derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2))
    (A₂' := derivedCategoryBBounded (isCountablyGenerated B S hS U.1 U.2))
    (fun _ h ↦ derivedCategoryBBounded_isCountablyGenerated_of_dbCoh hX h)
    (fun _ h ↦ derivedCategoryBBounded_isCountablyGenerated_of_dbCoh hU h)
    (fun E ↦ derivedCategoryBBounded_isCountablyGenerated_pull j hj' E.property)
    (fun M ↦ derivedCategoryBBounded_isCountablyGenerated_push hX j hj M.property)
    (fun M hM ↦ isIso_counit_app_pullPushAdj hX j hj fun n ↦ (hM.2 n).isQuasicoherentOnSite)
    (dbCoh_ι_comp_pull_obj hX j hj)
    (fun _ _ f hE hG hG' ↦
      have ⟨Z, a, b, h₁, h₂, _, h⟩ := exists_dbCoh_kernel_pull_fac hX j hj' f hE hG hG'
      ⟨Z, a, b, h₁, h₂, h⟩)
    fun M hM ↦
      have ⟨E, _, hE, _, e⟩ := exists_dbCoh_nonempty_pull_iso hX j hj hM
      ⟨E, hE, e⟩

/-! ### Complexes with supports -/

/-- If a morphism is injective on cohomology, its source is supported where its target is. -/
theorem supp_subset_of_mono_homologyFunctor_map {E F : D B S hS X} (f : E ⟶ F)
    (h : ∀ n, Mono
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).map f)) :
    supp X E ⊆ supp X F :=
  Set.iUnion_mono fun n ↦
    have := h n
    supportOfSheaf_toSheaf_subset_of_mono B S hS X
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).map f)

/-- If `M` is supported on `Z ⊆ |U|`, then `Rj_*M` is supported on the closure of `Z` in `|X|`. -/
theorem supp_push_subset_closure (hX : IsNoetherianSpace X)
    (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) {Z : Set (Pts U)} {M : D B S hS U}
    (hM : Dqc U M) (h : supp U M ⊆ Z) : supp X ((push j).obj M) ⊆ closure (ptsMap j '' Z) :=
  (cohomologySupportedOn_iff_supp_subset X _ _).1 (push_mem_dqc_supportedOn j
    (isQuasiCompact_of_isImmersion_of_isNoetherian B S hS B.contains_terminal X.2 U.2 hX j.hom
      (isImmersion_of_isOpenImmersion B S hS hj))
        (WeakApproximability.isQuasiSeparated_of_isOpenImmersion j hj)
    _ isClosed_closure M hM ((cohomologySupportedOn_iff_supp_subset U _ M).2
      (h.trans (Set.image_subset_iff.1 subset_closure)))).2

/-- If `E` is supported on the closure in `|X|` of a closed subset `Z` of `|U|`, then its
restriction to `U` is supported on `Z`. -/
theorem supp_pull_subset_of_isOpenImmersion (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)
    {Z : Set (Pts U)} (hZc : IsClosed Z) {E : D B S hS X}
    (h : supp X E ⊆ closure (ptsMap j '' Z)) : supp U ((pull j).obj E) ⊆ Z := by
  have hj' := isEtale_of_isOpenImmersion B S hS hj
  have hi := (isEmbedding_pointsMap_of_isImmersion B S hS X.2 j.hom
    (isImmersion_of_isOpenImmersion B S hS hj)).isInducing
  have hs := cohomologySupportedOn_etaleModulePullback B S hS j hj' _ E
    ((cohomologySupportedOn_iff_supp_subset X _ E).2 h)
  refine Set.iUnion_subset fun n ↦ ?_
  refine (supportOfSheaf_toSheaf_eq_of_iso B S hS ((DerivedCategory.homologyFunctor
    (Space.Modules.{u, u} B S hS U.1 U.2) n).mapIso
      ((smallEtaleDerivedModulePullbackIsoEtale B S hS j hj').app E))).le.trans ?_
  exact (hs n).trans ((hi.closure_eq_preimage_closure_image Z).symm.trans hZc.closure_eq).le

/-- The objects supported on a subset `T` of `|X|` form a triangulated subcategory. -/
private lemma isTriangulated_setOf_supp_subset (X : AlgebraicSpaces B S hS) (T : Set (Pts X)) :
    ObjectProperty.IsTriangulated (C := D B S hS X) fun E ↦ supp X E ⊆ T := by
  have h : (fun E ↦ supp X E ⊆ T : ObjectProperty (D B S hS X)) =
      Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2 T :=
    funext fun E ↦ propext (cohomologySupportedOn_iff_supp_subset X _ E).symm
  exact h ▸ isTriangulated_cohomologySupportedOn X _

/-- $D^b_{coh,T}(X)$ is closed under isomorphisms. -/
theorem isClosedUnderIsomorphisms_dbCohSupported (X : AlgebraicSpaces B S hS) (T : Set (Pts X)) :
    (DbCohSupported X T).IsClosedUnderIsomorphisms :=
  ⟨fun e h ↦ ⟨(DbCoh X).prop_of_iso e h.1, (cohomologySupportedOn_iff_supp_subset X T _).1
    (ObjectProperty.prop_of_iso (CohomologySupportedOn B S hS X.1 X.2 T) e
      ((cohomologySupportedOn_iff_supp_subset X T _).2 h.2))⟩⟩

/-- Restriction to an open subspace of a Noetherian algebraic space, on the bounded coherent
complexes supported on the closure in `|X|` of a closed subset `Z` of `|U|`, takes values in
$D^b_{coh,Z}(U)$. -/
theorem dbCohSupported_ι_comp_pull_obj
    (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) {Z : Set (Pts U)}
    (hZc : IsClosed Z) (E : (DbCohSupported X (closure (ptsMap j '' Z))).FullSubcategory) :
    DbCohSupported U Z (((DbCohSupported X (closure (ptsMap j '' Z))).ι ⋙ pull j).obj E) :=
  ⟨dbCoh_ι_comp_pull_obj hX j hj ⟨_, E.property.1⟩,
    supp_pull_subset_of_isOpenImmersion j hj hZc E.property.2⟩

attribute [local instance] isTriangulated_dbCohSupported

/-- **Lemma A.5** ([Lan26c], `lem:relative_denseness_open_immersion`).  Let `j : U ⟶ X` be an open
immersion into a Noetherian algebraic space, `Z` a closed subset of `|U|` and `Z'` the closure of
`Z` in `|X|`.  The functor `Lj^*` restricts to a functor $D^b_{coh,Z'}(X) \to D^b_{coh,Z}(U)$, which
is the Verdier localization at the complexes of $D^b_{coh,Z'}(X)$ supported on the complement of
`U`, that is, on $Z' \cap (|X| \setminus |U|)$. -/
theorem isLocalization_lift_ι_comp_pull_of_isClosed
    (hX : IsNoetherianSpace X) (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) {Z : Set (Pts U)}
    (hZc : IsClosed Z) :
    ((DbCohSupported U Z).lift ((DbCohSupported X (closure (ptsMap j '' Z))).ι ⋙ pull j)
      (dbCohSupported_ι_comp_pull_obj hX j hj hZc)).IsLocalization
        (ObjectProperty.inverseImage (Space.CohomologySupportedOn.{u, u} B S hS X.1 X.2
          (Set.range (pointsMap B S hS U.1 j.hom))ᶜ)
            (DbCohSupported X (closure (ptsMap j '' Z))).ι).trW := by
  have hj' := isEtale_of_isOpenImmersion B S hS hj
  have hU := isNoetherianSpace_of_isOpenImmersion hX j hj
  let C : ObjectProperty (D B S hS X) :=
    derivedCategoryBBounded (isCountablyGenerated B S hS X.1 X.2)
  let C' : ObjectProperty (D B S hS U) :=
    derivedCategoryBBounded (isCountablyGenerated B S hS U.1 U.2)
  let P : ObjectProperty (D B S hS X) := fun E ↦ supp X E ⊆ closure (ptsMap j '' Z)
  let P' : ObjectProperty (D B S hS U) := fun E ↦ supp U E ⊆ Z
  obtain ⟨_, _⟩ : C.IsTriangulated ∧ C.IsClosedUnderIsomorphisms :=
    isTriangulated_derivedCategoryBBounded_isCountablyGenerated hX
  have : P.IsTriangulated := isTriangulated_setOf_supp_subset X _
  have : (DbCohSupported X (closure (ptsMap j '' Z))).IsClosedUnderIsomorphisms :=
    isClosedUnderIsomorphisms_dbCohSupported X _
  rw [← kernel_pull_eq_cohomologySupportedOn j hj']
  refine (pullPushAdj j).isLocalization_lift_ι_comp_of_le (A₂ := C ⊓ P) (A₂' := C' ⊓ P')
    (fun _ h ↦ ⟨derivedCategoryBBounded_isCountablyGenerated_of_dbCoh hX h.1, h.2⟩)
    (fun _ h ↦ ⟨derivedCategoryBBounded_isCountablyGenerated_of_dbCoh hU h.1, h.2⟩)
    (fun E ↦ ⟨derivedCategoryBBounded_isCountablyGenerated_pull j hj' E.property.1,
      supp_pull_subset_of_isOpenImmersion j hj hZc E.property.2⟩)
    (fun M ↦ ⟨derivedCategoryBBounded_isCountablyGenerated_push hX j hj M.property.1,
      supp_push_subset_closure hX j hj (fun n ↦ (M.property.1.2 n).isQuasicoherentOnSite)
        M.property.2⟩)
    (fun M hM ↦ isIso_counit_app_pullPushAdj hX j hj fun n ↦ (hM.1.2 n).isQuasicoherentOnSite)
    (dbCohSupported_ι_comp_pull_obj hX j hj hZc)
    (fun E G f hE hG hG' ↦ ?_) fun M hM ↦ ?_
  · obtain ⟨F, a, b, hF, hF', hb, h⟩ := exists_dbCoh_kernel_pull_fac hX j hj' f hE.1 hG.1 hG'
    exact ⟨F, a, b, ⟨hF, (supp_subset_of_mono_homologyFunctor_map b hb).trans hG.2⟩, hF', h⟩
  · obtain ⟨E, c, hE, hc, e⟩ := exists_dbCoh_nonempty_pull_iso hX j hj hM.1
    exact ⟨E, ⟨hE, (supp_subset_of_mono_homologyFunctor_map c hc).trans
      (supp_push_subset_closure hX j hj hM.1.1.2 hM.2)⟩, e⟩

end DCAG.AlgebraicSpace
