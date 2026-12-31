/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.AffineDerivedModulePushforwardSingle
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ClosedImmersionCoherentEquivalence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.IdealPowerGradedFamily
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedSubspacePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.IdealPowerTwist
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.SingleModule
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import Preliminaries.DerivedCategories.FinitelyBuilt
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Bounded

/-!
# Bounded coherent objects supported on a closed subspace

For a closed immersion $i : Z \to X$ into a Noetherian algebraic space, the bounded coherent
objects of $X$ supported on $|i|(|Z|)$ are finitely built from the direct images of the bounded
coherent objects of $Z$.

## Main results

* `DCAG.AlgebraicSpace.isTriangulated_dbCohSupported`,
  `DCAG.AlgebraicSpace.isStableUnderRetracts_dbCohSupported`: $D^b_{coh,T}(X)$ is a thick
  subcategory of $D(\mathcal{O}_X)$.
* `DCAG.AlgebraicSpace.prop_single_of_idealPowSubmodule_eq_bot`: a coherent module killed by
  a power of the ideal of $Z$ is finitely built from coherent modules killed by the ideal.
* `DCAG.AlgebraicSpace.prop_of_forall_prop_single_homology`: a bounded coherent object is
  finitely built from its cohomology sheaves.
* `DCAG.AlgebraicSpace.dbCohSupported_range_eq_triangEnvelope`:
  $D^b_{coh,|i|(|Z|)}(X) = \langle \mathbf{R}i_* D^b_{coh}(Z) \rangle$.

## References

* [Lan26g, Lemma 3.2]
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03MB, 04CJ, 07UK, 08AM.

## Tags

bounded coherent, support, closed immersion, dévissage, thick subcategory
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

open DCAG.BaseChange

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- $D^b_{coh,T}(X)$ is a triangulated subcategory of $D(\mathcal{O}_X)$. -/
theorem isTriangulated_dbCohSupported (X : AlgebraicSpaces B S hS) (T : Set (Pts X)) :
    (DbCohSupported X T).IsTriangulated := by
  have : (DbCoh X).IsClosedUnderIsomorphisms := ⟨fun e h ↦
    ⟨Perfectness.dbqc_of_iso e h.1, isPseudoCoherent_of_iso e h.2⟩⟩
  let P : ObjectProperty (D B S hS X) := CohomologySupportedOn B S hS X.1 X.2 T
  have : P.IsTriangulated := isTriangulated_cohomologySupportedOn X T
  have h : DbCohSupported X T = DbCoh X ⊓ P := funext fun E ↦ propext <|
    and_congr_right fun _ ↦ (cohomologySupportedOn_iff_supp_subset X T E).symm
  rw [h]
  infer_instance

/-- The complexes whose cohomology sheaves are supported on `T` are closed under direct
summands. -/
theorem isStableUnderRetracts_cohomologySupportedOn (X : AlgebraicSpaces B S hS) (T : Set (Pts X)) :
    ObjectProperty.IsStableUnderRetracts (C := D B S hS X)
      (CohomologySupportedOn B S hS X.1 X.2 T) :=
  have := supportedModules_isSerreClass B S hS X T
  DerivedCategoryB.derivedCategoryB_isStableUnderRetracts (supportedModules B S hS X T)
    (WeakSerre.isWeakSerre_of_isWeakSerreClass _)

/-- On a Noetherian algebraic space, $D^b_{coh,T}(X)$ is closed under direct summands. -/
theorem isStableUnderRetracts_dbCohSupported
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (T : Set (Pts X)) :
    (DbCohSupported X T).IsStableUnderRetracts where
  of_retract {E F} r hF := by
    have hc := (dbCoh_iff_of_isNoetherian hX F).1 hF.1
    have h₁ := (DerivedCategoryB.derivedCategoryBBounded_isStableUnderRetracts _
      (isWeakSerre_isCoherent B S hS X.1 X.2)).of_retract r hc
    have h₂ := (isStableUnderRetracts_cohomologySupportedOn X T).of_retract r
      ((cohomologySupportedOn_iff_supp_subset X T F).2 hF.2)
    exact ⟨(dbCoh_iff_of_isNoetherian hX E).2 h₁,
      (cohomologySupportedOn_iff_supp_subset X T E).1 h₂⟩

/-- On a Noetherian algebraic space, $D^b_{coh}(X)$ is closed under direct summands. -/
theorem isStableUnderRetracts_dbCoh
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) :
    (DbCoh X).IsStableUnderRetracts where
  of_retract r hF := ((isStableUnderRetracts_dbCohSupported hX Set.univ).of_retract r
    ⟨hF, Set.subset_univ _⟩).1

/-- **A bounded object is finitely built from its cohomology sheaves**: a thick subcategory
of $D(\mathcal{O}_X)$ containing the sheaves $H^n(E)$, placed in degree zero, contains the bounded
object $E$ ([GVLMRP25, Lemma 2.5], `DerivedCategory.triangEnvelope_singleFunctor_homology`). -/
theorem prop_of_forall_prop_single_homology {X : AlgebraicSpaces B S hS}
    (P : ObjectProperty (D B S hS X)) [P.IsTriangulated] [P.IsStableUnderRetracts]
    {E : D B S hS X} (hE : DerivedCategoryB.IsBounded E)
    (h : ∀ n, P ((DerivedCategory.singleFunctor _ 0).obj
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E))) :
    P E := by
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_ E
    (DerivedCategory.triangEnvelope_singleFunctor_homology hE)
  rintro _ ⟨n⟩
  exact h n

section Devissage

variable {Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X)
  (P : ObjectProperty (D B S hS X)) [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]

/-- **Dévissage along the powers of the ideal of a closed subspace.**  Let $\mathcal{I}$ be the
ideal of a closed immersion $i : Z \to X$ and `P` a triangulated subcategory of
$D(\mathcal{O}_X)$ containing the coherent modules killed by $\mathcal{I}$, placed in degree zero.
If $E$ is coherent and $\mathcal{I}^n E = 0$, then every $\mathcal{I}^j E$ lies in `P`: the
filtration $0 = \mathcal{I}^n E \subseteq \cdots \subseteq \mathcal{I} E \subseteq E$ has
subquotients killed by $\mathcal{I}$. -/
theorem prop_single_of_idealPowSubmodule_eq_bot (hi : IsClosedImmersion B S hS i.hom)
    (hX : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (hP : ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, IsCoherent B S hS X.1 X.2 M →
      AnnihilatedByKerIdeal B S hS i M → P ((DerivedCategory.singleFunctor _ 0).obj M))
    {E : Space.Modules.{u, u} B S hS X.1 X.2} (hE : IsCoherent B S hS X.1 X.2 E) {n : ℕ}
    (hn : idealPowSubmodule (SheafOfModules.kerIdeal (structureSharp B S hS i)) n E = ⊥)
    {j : ℕ} (hj : j ≤ n) :
    P ((DerivedCategory.singleFunctor _ 0).obj
      (idealPowModule (SheafOfModules.kerIdeal (structureSharp B S hS i)) j E)) := by
  let I : IdealSheaves B S hS X.1 X.2 := SheafOfModules.kerIdeal (structureSharp B S hS i)
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :=
    ⟨hX⟩
  have hc (k : ℕ) : IsCoherent B S hS X.1 X.2 (idealPowModule I k E) :=
    isCoherent_idealPowModule_of_isQuasicoherentOnSite B S hS X.1 X.2 I k E hE
      (isQuasicoherentOnSite_kerIdeal_structureSharp B S hS i hi)
  induction hj using Nat.decreasingInduction with
  | self =>
    exact P.prop_of_isZero ((DerivedCategory.singleFunctor _ 0).map_isZero
      (SheafOfModules.Submodule.isZero_toSheafOfModules_of_eq_bot hn))
  | of_succ k _ ih =>
    let g := DCAG.SheafOfModules.Submodule.homOfLE (idealPowSubmodule_succ_le I k E)
    have hg : Mono g := inferInstance
    let T : ShortComplex (Space.Modules.{u, u} B S hS X.1 X.2) :=
      .mk g (cokernel.π g) (cokernel.condition g)
    have hT : T.ShortExact := .mk' (ShortComplex.exact_cokernel g) hg inferInstance
    refine P.ext_of_isTriangulatedClosed₂ _ hT.singleTriangle_distinguished ih
      (hP _ (isCoherent_cokernel B S hS X.1 X.2 (hc (k + 1)) (hc k) g) ?_)
    exact fun U a ha m ↦ smul_idealPowGradedPiece_eq_zero I E k U a ha m

end Devissage

/-- $\mathbf{R}i_* D^b_{coh}(Z)$ contains the zero object. -/
theorem nonempty_map_push_dbCoh {Z X : AlgebraicSpaces B S hS} (i : Z ⟶ X) :
    ((DbCoh Z).map (push i)).Nonempty :=
  ObjectProperty.nonempty_of_prop
    ((DbCoh Z).prop_map_obj (push i) (DbCoh_of_isZero (isZero_zero _)))

/-- A coherent module on a Noetherian algebraic space $X$ that is annihilated by the ideal of a
closed immersion $i \colon Z \to X$, placed in degree zero, is finitely built from
$\mathbf{R}i_* D^b_{coh}(Z)$: it is $i_*$ of a coherent module on $Z$. -/
theorem triangEnvelope_map_push_single_of_annihilatedByKerIdeal
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) {M : Space.Modules.{u, u} B S hS X.1 X.2}
    (hM : IsCoherent B S hS X.1 X.2 M) (hann : AnnihilatedByKerIdeal B S hS i M) :
    ((DbCoh Z).map (push i)).triangEnvelope ((DerivedCategory.singleFunctor _ 0).obj M) := by
  have hZn : IsNoetherianSpace Z := isNoetherianSpace_of_isProperHom i hX
    (isProper_of_isClosedImmersion B S hS Z.2 X.2 i.hom hi)
  obtain ⟨G, hG, ⟨e⟩⟩ :=
    exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal B S hS hZn.2.2 i hi M hM hann
  let N := (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS Z.1 Z.2) 0).obj G
  let e' : (push i).obj N ≅ (DerivedCategory.singleFunctor _ 0).obj M :=
    derivedModulePushforwardSingleIsoOfIsAffineHom B S hS i
        (isAffineHom_of_isClosedImmersion B S hS i.hom hi) G hG.toIsQuasicoherentOnSite ≪≫
      (DerivedCategory.singleFunctor _ 0).mapIso e
  refine ObjectProperty.le_triangEnvelope _ _ ⟨N, ?_, ⟨e'⟩⟩
  exact (dbCoh_iff_of_isNoetherian hZn _).2 (dbCohC_singleFunctor_obj hG)

/-- $\langle \mathbf{R}i_* D^b_{coh}(Z) \rangle \subseteq D^b_{coh,|i|(|Z|)}(X)$ for a closed
immersion $i : Z \to X$ into a Noetherian algebraic space: $\mathbf{R}i_*$ preserves bounded
coherent objects and sends them to objects supported on the image, and the right hand side is a
thick subcategory. -/
theorem triangEnvelope_map_push_dbCoh_le
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    ((DbCoh Z).map (push i)).triangEnvelope ≤ DbCohSupported X (Set.range (ptsMap i)) := by
  have := isTriangulated_dbCohSupported X (Set.range (ptsMap i))
  have := isStableUnderRetracts_dbCohSupported hX (Set.range (ptsMap i))
  have : ((DbCoh Z).map (push i)).Nonempty :=
    nonempty_map_push_dbCoh i
  rw [ObjectProperty.triangEnvelope_le_iff]
  rintro _ ⟨G, hG, ⟨e⟩⟩
  refine (DbCohSupported X (Set.range (ptsMap i))).prop_of_iso e ?_
  rw [← Set.image_univ]
  exact dbCohSupported_push_of_isProper i hX
    (isProper_of_isClosedImmersion B S hS Z.2 X.2 i.hom hi) isClosed_univ ⟨hG, Set.subset_univ _⟩

/-- A coherent module supported on the closed subspace $|i|(|Z|)$, placed in degree zero, is
finitely built from $\mathbf{R}i_* D^b_{coh}(Z)$. -/
theorem prop_single_of_isCoherent_of_supportOfSheaf_subset
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) {M : Space.Modules.{u, u} B S hS X.1 X.2}
    (hM : IsCoherent B S hS X.1 X.2 M)
    (hs : supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj M) ⊆
      Set.range (ptsMap i)) :
    ((DbCoh Z).map (push i)).triangEnvelope ((DerivedCategory.singleFunctor _ 0).obj M) := by
  have : ((DbCoh Z).map (push i)).Nonempty :=
    nonempty_map_push_dbCoh i
  obtain ⟨n, hn⟩ := (exists_idealPowSmul_eq_bot_iff_supportOfSheaf_subset_idealZeroLocus B S hS X
    hX M hM (SheafOfModules.kerIdeal (structureSharp B S hS i))
    (isQuasicoherentOnSite_kerIdeal_structureSharp B S hS i hi)).2
      (hs.trans (range_pointsMap_subset_idealZeroLocus_kerIdeal B S hS i hi))
  let I : IdealSheaves B S hS X.1 X.2 := SheafOfModules.kerIdeal (structureSharp B S hS i)
  let e : idealPowModule I 0 M ≅ M :=
    ⟨(idealPowSubmodule I 0 M).ι, idealPowZeroSection I M, ι_idealPowZeroSection I M,
      idealPowZeroSection_ι I M⟩
  refine ObjectProperty.prop_of_iso _ ((DerivedCategory.singleFunctor _ 0).mapIso e) ?_
  exact prop_single_of_idealPowSubmodule_eq_bot i ((DbCoh Z).map (push i)).triangEnvelope hi
    hX.2.2 (fun N hN hann ↦
      triangEnvelope_map_push_single_of_annihilatedByKerIdeal hX i hi hN hann) hM
      (n := n) hn (Nat.zero_le n)

/-- **Lemma 3.2** (`lem:reduced_subscheme_generation`).  For a closed immersion $i : Z \to X$ into
a Noetherian algebraic space, the bounded coherent objects of $X$ supported on $|i|(|Z|)$ are the
objects finitely built from the $\mathbf{R}i_* G$ with $G \in D^b_{coh}(Z)$.

Source statement: Let $X$ be a Noetherian algebraic space.  Suppose $i\colon Z \to X$ is a closed
immersion.  Then $D^b_{\operatorname{coh},|i|(|Z|)}(X) = \langle \mathbf{R}i_\ast
D^b_{\operatorname{coh}}(Z) \rangle$.

An object of the left hand side is finitely built by its cohomology sheaves
(`DerivedCategory.triangEnvelope_singleFunctor_homology`, [GVLMRP25, Lemma 2.5]),
a coherent module supported on $|i|(|Z|)$ is killed by a power of the ideal of $Z$
(`AlgebraicGeometry.Space.exists_idealPowSmul_eq_bot_iff_supportOfSheaf_subset_idealZeroLocus`,
Stacks 07UK), and a coherent module killed by the ideal is $i_*$ of a coherent module on $Z$
(`AlgebraicGeometry.Space.exists_isCoherent_modulePushforward_iso_of_annihilatedByKerIdeal`,
Stacks 08AM and 04CJ). -/
@[paper Lan26g "lem:reduced_subscheme_generation"]
theorem dbCohSupported_range_eq_triangEnvelope
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    DbCohSupported X (Set.range (ptsMap i)) = ((DbCoh Z).map (push i)).triangEnvelope := by
  refine le_antisymm ?_ (triangEnvelope_map_push_dbCoh_le hX i hi)
  rintro E ⟨hE, hs⟩
  have := nonempty_map_push_dbCoh i
  exact prop_of_forall_prop_single_homology _ hE.1.1 fun n ↦
    prop_single_of_isCoherent_of_supportOfSheaf_subset hX i hi
      (((dbCoh_iff_of_isNoetherian hX E).1 hE).2 n)
      ((cohomologySupportedOn_iff_supp_subset X _ E).2 hs n)

end DCAG.AlgebraicSpace
