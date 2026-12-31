/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TorIndependence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.TensorPullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Functors
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BetaPasting
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Qcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperFlatSingleDegreeRankLocus
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHom
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceComp
public import Preliminaries.Categories.Adjunction.PullbackInternalHomPushforward
public import Preliminaries.CohomologyOnSites.DerivedTensor.AssociativityGeneral

/-!
# Base change morphisms of `D_qc`: étale base change, Tor independence and pasting

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §7.2
(`sec:base_change_morphisms`), for `D_qc` of quasi-compact quasi-separated algebraic spaces: the
functors, adjunctions and pseudofunctoriality are those of `dqcPullPushData`
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/Qcqs.lean`),
the base change maps `θ_□`, `ξ_□`, `β_□` are those of
`library/TriangulatedCategories/Mates/BaseChange.lean` (`PullPushData.theta`, `.xi`, `.beta`)
for it, and `f^×` is the right adjoint `Mates.upperTimes` of `Rf_*` ([Stacks, Tag 0E55]).

## Main results

* **Lemma 7.19** (`lem:etale_presen_bc`, étale base change): `isIso_theta_of_isEtale`;
  the same for `q` flat: `isIso_theta_of_isFlat`.
* **Lemma 7.20** (`lem:characterize_tor-independence`): (1) ⇔ (2)
  `isIso_theta_iff_isIso_upperTimesXi`;
  (3) ⟹ (1) `isIso_theta_of_torIndep`; (3) ⟹ (2) `isIso_upperTimesXi_of_torIndep`; (1) ⟹ (3) is
  `torIndep_of_isIso_theta_of_chartData`
  (`library/TopicsForDerivedCategoriesInGeometry/Reflexivity/EssentiallyDenseCharts.lean`).
* **Lemma 7.21** (`lem:tor-independence_and_beta_pasting`): `beta_vert_comp_qc`; (1), and (1) and
  (2) together, use Lemma 7.20, (1) ⟹ (3) and are `isPullback_and_torIndep_vert_comp` and
  `isPullback_and_torIndep_and_beta_vert_comp`
  (`library/TopicsForDerivedCategoriesInGeometry/Reflexivity/EssentiallyDenseCharts.lean`).
* **Remark 7.22 (2)** (`rem:hor_pasting_beta2`): `beta_horiz_comp_qc`, `β` is compatible with
  vertical pasting ([Stacks, Tag 0E5E]).

`isIso_theta_app_of_torIndep` and `isIso_theta_app_of_isFlat` say that the base change map
`Lq^*Rp_*E ⟶ Rp'_*L(q')^*E` of a Tor independent square, or of one with `q` flat, is an isomorphism
for `E ∈ D_qc` ([Stacks, Tag 08IR]).  They are stated in `D(𝒪)`, without quasi-compactness of the
spaces.

## Implementation notes

### Formal statements

* **Fibered squares.**  The square of Lemmas 7.19 and 7.20 is fibered: `IsPullback q'.hom p'.hom
  p.hom q.hom` in AxiomMath's category of algebraic spaces.
* **Tor independence** of the square `p : X → Z`, `q : Z' → Z` is AxiomMath's
  `TorIndependent X.2 Z'.2 Z.2 p.hom q.hom` (Stacks 08IP: the étale local rings at compatible
  geometric points are Tor independent), written `TorIndep p.hom q.hom`.
* **`D_qc`.**  All 2-cells are natural transformations of functors between the categories
  `D_qc(X) = (Dqc X.obj).FullSubcategory`, as in GL26.  Componentwise `θ_□` is the base change map
  of `D(𝒪)` (`PullPseudofunctor.Restriction.theta_app_hom`), which is AxiomMath's
  `smallEtaleDerivedModuleBaseChangeMap` (`BaseChange.theta_app_eq_baseChangeMap`); see
  `isIso_theta_of_forall_app`.
* **`β_□`** is description (1) of Lemma-Definition 7.15, the right mate of `θ_□⁻¹`; by
  `PullPushData.betaLeftMate_eq_beta` it is also the left mate of `ξ_□⁻¹`, the form of [Stacks, Tag
  0E5D].
* Mathlib conventions as in `library/TriangulatedCategories/Mates/BaseChange.lean`
  (diagrammatic composition, `CommSq` orientation, explicit associators).

The proofs use four facts.  `Lf^*` and `Rf_*` preserve quasi-coherent cohomology ([Stacks, Tag
08F4], [Stacks, Tag 08FA]); `Rf_*` has a right adjoint on `D_qc`
(`isLeftAdjoint_quasicoherentDerivedPushforward`); the base change map of a Tor independent square
is an isomorphism; a flat morphism is Tor independent of every morphism, and Tor independence is
symmetric (`TorIndependent.symm`).  Étale morphisms are flat (`isFlat_of_isEtale`).

### Non-vacuity

`AlgebraicSpace/DerivedCategoriesOfSpaces/Mates/NonVacuity.lean`.

## References

* [GL26] Lemmas 7.19, 7.20 and 7.21, Remark 7.22, Lemma-Definitions 7.13 and 7.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08F4, 08FA, 08IP, 08IR, 0E55, 0E5D,
  0E5E, 0E5F.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space DCAG.CategoricalPreliminaries

namespace DCAG.Mates

open DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Tor independence** (Stacks 08IP) of `p : X ⟶ Z` and `q : Z' ⟶ Z`, i.e. of a square of
algebraic spaces with these two edges (GL26 §7.2): AxiomMath's `Space.TorIndependent`. -/
def TorIndep {X Z' Z : AlgebraicSpaces B S hS} (p : X ⟶ Z) (q : Z' ⟶ Z) : Prop :=
  TorIndependent X.2 Z'.2 Z.2 p.hom q.hom

/-- Two morphisms `p : X ⟶ Z` and `q : Z' ⟶ Z` of algebraic spaces are Tor independent if and only
if their underlying morphisms are Tor independent in AxiomMath's sense (Stacks 08IP). -/
lemma torIndep_iff {X Z' Z : AlgebraicSpaces B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} :
    TorIndep p q ↔ TorIndependent X.2 Z'.2 Z.2 p.hom q.hom :=
  Iff.rfl

/-! ### Tor independent base change on `D(𝒪)`, objectwise on `D_qc` -/

section Objectwise

variable {X' X Z' Z : AlgebraicSpaces B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'}
  {q' : X' ⟶ X}

/-- The base change maps of the two spellings of the data of algebraic spaces
(`pullPseudofunctor`, `tensorPullPushData`) are the same natural transformation. -/
theorem theta_spelling (sq : CommSq p' q' q p) :
    (pullPseudofunctor B S hS).toPullPushData.theta sq =
      (tensorPullPushData B S hS).toPullPushData.theta sq := rfl

/-- **Base change for the direct image under Tor independence** ([Stacks, Tag 08IR]): for a fibered
square of algebraic spaces with `p` quasi-compact and quasi-separated and `X`, `Z'` Tor independent
over `Z`, the base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of `tensorPullPushData B S hS` is
invertible at every object of `D_qc(X)`.  By `theta_app_eq_baseChangeMap` it is the map of
`isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`. -/
theorem isIso_theta_app_of_torIndep
    (sq : IsPullback q' p' p q)
    (hqc : IsQuasiCompact B S hS p.hom) (hqs : IsQuasiSeparated B S hS p.hom)
    (hTor : TorIndep p q) (E : D B S hS X) (hE : Dqc X E) :
    IsIso (((tensorPullPushData B S hS).theta sq.toCommSq.flip).app E) :=
  (congrArg IsIso (theta_app_eq_baseChangeMap sq.toCommSq.flip sq.w E)).mpr
    (isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq hqc hqs
      (torIndep_iff.1 hTor) E hE)

/-- **Flat base change**: as `isIso_theta_app_of_torIndep`, for `q` flat (in particular étale); `X`
and `Z'` are then Tor independent over `Z`. -/
theorem isIso_theta_app_of_isFlat
    (sq : IsPullback q' p' p q) (hqc : IsQuasiCompact B S hS p.hom)
    (hqs : IsQuasiSeparated B S hS p.hom) (hfl : IsFlat B S hS q.hom) (E : D B S hS X)
    (hE : Dqc X E) : IsIso (((tensorPullPushData B S hS).theta sq.toCommSq.flip).app E) :=
  isIso_theta_app_of_torIndep sq hqc hqs
    (torIndep_iff.2 (Space.TorIndependent.symm B S hS
      (Space.torIndependent_of_isFlat_left q p hfl))) E hE

end Objectwise

/-! ### The base change maps of `D_qc` on quasi-compact quasi-separated spaces -/

section Square

variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The commutative square of `Sp`, in the orientation of `PullPushData` (`p' ≫ q = q' ≫ p`),
under a fibered square of algebraic spaces. -/
lemma commSq_of_isPullback (sq : IsPullback q'.hom p'.hom p.hom q.hom) : CommSq p' q' q p :=
  ⟨ObjectProperty.hom_ext _ sq.w.symm⟩

/-- **`θ_□` on `D_qc` is invertible as soon as `θ_□` on `D(𝒪)` is invertible at the objects of
`D_qc`**: for a commutative square of `Sp`, the base change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of
functors `D_qc(X) ⥤ D_qc(Z')` (GL26 Lemma-Definition 7.13, for `dqcPullPushData`) is componentwise
the base change map of `D(𝒪)` (`PullPseudofunctor.Restriction.theta_app_hom`), which is AxiomMath's
`smallEtaleDerivedModuleBaseChangeMap` (`BaseChange.theta_app_eq_baseChangeMap`).  (The two
spellings of `θ_□` on `D(𝒪)` are compared as natural transformations, `theta_spelling`; comparing
components makes the kernel unfold AxiomMath's derived functors.) -/
theorem isIso_theta_of_forall_app (sq : CommSq p' q' q p)
    (h : ∀ E : D B S hS X.obj, Dqc X.obj E → IsIso (((tensorPullPushData B S hS).theta
      (PullPseudofunctor.Restriction.commSq_hom sq)).app E)) :
    IsIso (dqcPullPushData.theta sq) :=
  (dqcRestriction.isIso_theta_iff sq).2
    fun (E : (pullPseudofunctor B S hS).obj X.obj)
      (hE : dqcRestriction.prop X.obj E) ↦
      (congrArg (fun t ↦ IsIso (NatTrans.app t E))
        (theta_spelling (PullPseudofunctor.Restriction.commSq_hom sq))).mpr (h E hE)

/-- **Lemma 7.20, (3) ⟹ (1)** (`lem:characterize_tor-independence`; Stacks 08IR): for a fibered
square of quasi-compact quasi-separated algebraic spaces that is Tor independent, the `^*`-`_*` base
change map `θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an isomorphism.
By `isIso_theta_app_of_torIndep` it is so at every object of `D_qc(X)`.

The source statement is quoted at `tfae_isIso_theta_isIso_upperTimesXi_torIndep`. -/
@[paper GL26 "lem:characterize_tor-independence" "(3) ⇒ (1)"]
theorem isIso_theta_of_torIndep
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (hTor : TorIndep p.hom q.hom) :
    IsIso (dqcPullPushData.theta (commSq_of_isPullback sq)) :=
  isIso_theta_of_forall_app _ fun E hE ↦
    (congrArg IsIso (theta_app_eq_baseChangeMap _ sq.w E)).mpr
      (isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS _ _ _ _ sq (isQcqsHom p).qc
        (isQcqsHom p).qs (torIndep_iff.1 hTor) E hE)

/-- **Lemma 7.19** (`lem:etale_presen_bc`, étale base change): for a fibered square of
quasi-compact quasi-separated algebraic spaces with `q` étale, the `^*`-`_*` base change map
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` of functors `D_qc(X) ⥤ D_qc(Z')` is an isomorphism.

An étale morphism is flat, a flat morphism is Tor independent of every morphism
(`torIndependent_of_isFlat_left`), and for a Tor independent square `θ_□` is an isomorphism
(`isIso_theta_of_torIndep`).

Source statement: Assume \eqref{diag:abstract_base_change} is fibered. The base change morphism
\eqref{eq:upper_star_lower_star} is an isomorphism if $q$ is \'{e}tale. -/
@[paper GL26 "lem:etale_presen_bc"]
theorem isIso_theta_of_isEtale
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (hq : IsEtale B S hS q.hom.hom) :
    IsIso (dqcPullPushData.theta (commSq_of_isPullback sq)) :=
  isIso_theta_of_torIndep sq
    (torIndep_iff.2 (Space.TorIndependent.symm B S hS
      (Space.torIndependent_of_isFlat_left q.hom p.hom (isFlat_of_isEtale B S hS hq))))

/-- Flat base change on `D_qc`: for a fibered square with `q` flat, `θ_□` is an isomorphism
([Stacks, Tag 08IR]).  Lemma 7.19 is the case `q` étale. -/
@[paper GL26 "lem:etale_presen_bc" "q flat"]
theorem isIso_theta_of_isFlat
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (hq : IsFlat B S hS q.hom.hom) :
    IsIso (dqcPullPushData.theta (commSq_of_isPullback sq)) :=
  isIso_theta_of_torIndep sq
    (torIndep_iff.2 (Space.TorIndependent.symm B S hS
      (Space.torIndependent_of_isFlat_left q.hom p.hom hq)))

/-- **Lemma 7.20, (1) ⇔ (2)** (`lem:characterize_tor-independence`): for a commutative square of
quasi-compact quasi-separated algebraic spaces, the `^*`-`_*` base change map
`θ_□ : Lq^* Rp_* ⟶ Rp'_* L(q')^*` is an isomorphism if and only if the `_*`-`^×` base change map
`ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*` is, the right conjugate of `θ_□` for the adjunctions `Rp_* ⊣ p^×`
(Definition 7.14).  A natural transformation is an isomorphism if and only if its conjugate is
(Lemma 7.11 (1)), so the square need be neither fibered nor Tor independent.

The source statement is quoted at `tfae_isIso_theta_isIso_upperTimesXi_torIndep`. -/
@[paper GL26 "lem:characterize_tor-independence" "(1) ⇔ (2) for any commutative square"]
theorem isIso_theta_iff_isIso_upperTimesXi (sq : CommSq p' q' q p) :
    IsIso (dqcPullPushData.theta sq) ↔
      IsIso (dqcPullPushData.xi sq (upperTimesAdj p)
        (upperTimesAdj p')) :=
  ⟨fun h ↦ @PullPushData.instIsIsoXi _ _ dqcPullPushData _ _ _ _ _ _ _ _ _ _ sq _ _
      h,
    fun h ↦ @PullPushData.isIso_theta_of_isIso_xi _ _ dqcPullPushData _ _ _ _ _ _
        _ _
      _ _ sq _ _ h⟩

/-- **Lemma 7.20, (3) ⟹ (2)** (`lem:characterize_tor-independence`): for a fibered, Tor
independent square of quasi-compact quasi-separated algebraic spaces, the `_*`-`^×` base change
map `ξ_□ : Rq'_* (p')^× ⟶ p^× Rq_*` is an isomorphism.

The source statement is quoted at `tfae_isIso_theta_isIso_upperTimesXi_torIndep`. -/
@[paper GL26 "lem:characterize_tor-independence" "(3) ⇒ (2)"]
theorem isIso_upperTimesXi_of_torIndep
    (sq : IsPullback q'.hom p'.hom p.hom q.hom) (hTor : TorIndep p.hom q.hom) :
    IsIso (dqcPullPushData.xi (commSq_of_isPullback sq)
      (upperTimesAdj p) (upperTimesAdj p')) :=
  (isIso_theta_iff_isIso_upperTimesXi _).1
    (isIso_theta_of_torIndep sq hTor)

end Square

/-! ### Horizontal pasting of `β` -/

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.21 (2)** (`lem:upper_star_upper_cross_pastes_horizontally`), for commutative
squares of quasi-compact quasi-separated algebraic spaces with invertible `^*`-`_*` base change
maps: the `^*`-`^×` base change map `β_rect : L(g' ≫ g)^* f^× ⟶ (f'')^× L(h' ≫ h)^*` of the outer
rectangle is, under `L(g' ≫ g)^* ≅ L(g')^* Lg^*` and `L(h' ≫ h)^* ≅ L(h')^* Lh^*`, the composite
`(β_l Lh^*) ∘ (L(g')^* β_r)` (GL26 `eq:upper_star_upper_cross_hor_paste`).  The hypotheses hold for
fibered Tor independent squares (`isPullback_and_torIndep_and_beta_vert_comp`).  This is also
**Remark 7.22 (1)** (`rem:hor_pasting_beta1`): the compatibility of Stacks 0E5F, proved here by
mates.

Source statement (Remark 7.22 (1)): \Cref{lem:upper_star_upper_cross_pastes_horizontally} is the
compatibility proven in
\cite[\href{https://stacks.math.columbia.edu/tag/0E5F}{Tag 0E5F}]{StacksProject}, whose proof
strategy is our second proof. The proof above makes explicit the mate operations
entering the construction, building each subsequent pair of mates upon the previous one. -/
@[paper GL26 "lem:upper_star_upper_cross_pastes_horizontally" "for squares with invertible θ",
  paper GL26 "rem:hor_pasting_beta1" "(Lemma 7.21 (2): Stacks 0E5F)"]
theorem beta_vert_comp_qc (sl : CommSq f'' g' h' f') (sr : CommSq f' g h f)
    [IsIso (dqcPullPushData.theta sl)] [IsIso (dqcPullPushData.theta sr)]
    [IsIso (dqcPullPushData.theta (sl.vert_comp sr))] :
    dqcPullPushData.beta (sl.vert_comp sr) (upperTimesAdj f)
        (upperTimesAdj f'') =
      whiskerLeft (upperTimes f) (dqcPullPushData.pullComp g' g).hom ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight (dqcPullPushData.beta sr (upperTimesAdj f)
          (upperTimesAdj f')) (dqcPullPushData.pull g') ≫
        (Functor.associator _ _ _).hom ≫
        whiskerLeft (dqcPullPushData.pull h)
          (dqcPullPushData.beta sl (upperTimesAdj f')
            (upperTimesAdj f'')) ≫
        (Functor.associator _ _ _).inv ≫
        whiskerRight (dqcPullPushData.pullComp h' h).inv
          (upperTimes f'') :=
  dqcPullPushData.beta_vert_comp sl sr _ _ _

end Pasting

/-! ### Pasting in the `p`-direction (GL26's vertical pasting) -/

section PushPasting

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : Sp B S hS} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁}
  {q₁ : Z₁' ⟶ Z₁} {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

/-- **Remark 7.22 (2)** (`rem:hor_pasting_beta2`).  For two commutative squares of quasi-compact
quasi-separated algebraic spaces with invertible `^*`-`_*` base change maps `θ_s`, `θ_t`,
`θ_{s ⊞ t}`, pasted along the direction of `Rp_*` (GL26's vertical pasting), the `^*`-`^×` base
change morphism on `D_qc` of the composite is, under `(p₁ ≫ p₂)^× ≅ p₁^× p₂^×` and
`(p'₁ ≫ p'₂)^× ≅ (p'₁)^× (p'₂)^×` (the conjugates of `R(p₁ ≫ p₂)_* ≅ Rp₂_* Rp₁_*` and
`R(p'₁ ≫ p'₂)_* ≅ Rp'₂_* Rp'₁_*` for the adjunctions `Rf_* ⊣ f^×`), the pasting
`((p'₁)^× β_t) ∘ (β_s p₂^×)`: Stacks 0E5E.  The instance on `D_qc` of
`PullPushData.beta_horiz_comp`.

Source statement: The analogous statement to \Cref{lem:upper_star_upper_cross_pastes_horizontally}
for vertical pasting of fibered squares holds
\cite[\href{https://stacks.math.columbia.edu/tag/0E5E}{Tag 0E5E}]{StacksProject}. -/
@[paper GL26 "rem:hor_pasting_beta2"]
theorem beta_horiz_comp_qc (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    [IsIso (dqcPullPushData.theta s)] [IsIso (dqcPullPushData.theta t)]
    [IsIso (dqcPullPushData.theta (s.horiz_comp t))] :
    dqcPullPushData.beta (s.horiz_comp t) (upperTimesAdj (p₁ ≫ p₂))
        (upperTimesAdj (p'₁ ≫ p'₂)) =
      whiskerRight (conjugateIsoEquiv ((upperTimesAdj p₁).comp (upperTimesAdj p₂))
          (upperTimesAdj (p₁ ≫ p₂)) (dqcPullPushData.pushComp p₁ p₂)).inv
          (dqcPullPushData.pull q'₁) ≫
        TwoSquare.hComp (dqcPullPushData.beta t (upperTimesAdj p₂) (upperTimesAdj p'₂))
          (dqcPullPushData.beta s (upperTimesAdj p₁) (upperTimesAdj p'₁)) ≫
          whiskerLeft (dqcPullPushData.pull q₂)
            (conjugateIsoEquiv ((upperTimesAdj p'₁).comp (upperTimesAdj p'₂))
              (upperTimesAdj (p'₁ ≫ p'₂)) (dqcPullPushData.pushComp p'₁ p'₂)).hom :=
  dqcPullPushData.beta_horiz_comp s t _ _ _ _ _ _

end PushPasting

end DCAG.Mates
