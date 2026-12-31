/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportFlatPullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Points.Maps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocalRingDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Support
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.PullPush
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullback
public import Preliminaries.DerivedCategories.Sup

/-!
# The pointwise supremum of a complex on an algebraic space

Let $X$ be an algebraic space, $K$ an object of $D(\mathcal{O}_X)$ with quasi-coherent cohomology
and $x \in |X|$.  For an étale morphism $a : U \to X$ from a scheme and a point $u$ of $U$ above
$x$, the degrees $i$ with $\mathcal{H}^i(\mathbf{L}a^*K)_u \neq 0$ do not depend on $(U, u)$, and
they do not change under flat pullback.  Their maximum is the pointwise supremum of $K$ at $x$.
The definitions are in
`library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/Points/Defs.lean`.

## Main results

* `DCAG.AlgebraicSpace.isZero_cohomologyStalk_pull_iff_of_isFlat`: the vanishing of
  $\mathcal{H}^i(\mathbf{L}a^*K)_u$ does not depend on the étale germ and is invariant under flat
  pullback.
* `DCAG.AlgebraicSpace.mem_cohomologyDegrees_iff`: `cohomologyDegrees` is computed on every
  étale germ.
* `DCAG.AlgebraicSpace.isGreatest_supAt`: on the support the pointwise supremum is a
  maximum.
* `DCAG.AlgebraicSpace.supAt_pull_of_isFlat`: flat pullback preserves it.
* `DCAG.AlgebraicSpace.isGreatest_sup`: the supremum of a nonzero bounded above object is
  the largest of its pointwise suprema.

## Implementation notes

An étale morphism from a scheme is a morphism `a : yonedaSpace B S hS U ⟶ X`, and a point `u` of the
scheme lies above `x` if AxiomMath's `AlgebraicGeometry.Space.ChartPoint` holds.  A module on the
small étale site of `U` is read on the scheme through AxiomMath's
`AlgebraicGeometry.Space.representedZariskiRestriction`.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, 3.5 to 3.7.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03H4, 04K7, 07TY.

## Tags

algebraic space, support, stalk, flat pullback
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The degrees of nonzero cohomology at a point -/

section Degrees

variable {X : AlgebraicSpaces B S hS}

/-- A point is in the support of `K` exactly when a cohomology sheaf of `K` is nonzero there. -/
theorem mem_supp_iff_nonempty_cohomologyDegrees (K : D B S hS X) (x : Pts X) :
    x ∈ supp X K ↔ (cohomologyDegrees K x).Nonempty :=
  Set.mem_iUnion

/-- Isomorphic objects have the same degrees of nonzero cohomology at every point. -/
theorem cohomologyDegrees_eq_of_iso {K L : D B S hS X} (e : K ≅ L) (x : Pts X) :
    cohomologyDegrees K x = cohomologyDegrees L x :=
  Set.ext fun i ↦ Set.ext_iff.1 (Affine.supportOfSheaf_eq_of_iso
    ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).mapIso e)) x

/-- The degrees of nonzero cohomology at a point of an object of $D^{\le n}$ are at most `n`. -/
theorem le_of_mem_cohomologyDegrees {K : D B S hS X} {n : ℤ} [K.IsLE n] {x : Pts X} {i : ℤ}
    (hi : i ∈ cohomologyDegrees K x) : i ≤ n := by
  refine not_lt.1 fun h ↦ ?_
  have h0 := (supportOfSheaf_eq_empty_iff_isZero B S hS X _).2 (K.isZero_of_isLE n i h)
  exact Set.notMem_empty x (h0 ▸ hi)

/-- **Flat pullback and the support of the cohomology sheaves.**  For `g` flat and `K` with
quasi-coherent cohomology, $\mathcal{H}^i(\mathbf{L}g^*K) \cong g^*\mathcal{H}^i(K)$, and
$g^*$ of a quasi-coherent module has as support the inverse image of the support (AxiomMath's
`AlgebraicGeometry.Space.supportOfSheaf_modulePullback_eq_of_isFlat`): the homomorphisms of local
rings are faithfully flat. -/
theorem cohomologyDegrees_pull_of_isFlat {X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (hg : IsFlatHom g) {K : D B S hS X} (hK : Dqc X K) (x' : Pts X') :
    cohomologyDegrees ((pull g).obj K) x' = cohomologyDegrees K (ptsMap g x') :=
  Set.ext fun i ↦ (Set.ext_iff.1 (Affine.supportOfSheaf_eq_of_iso
    (homologyPullIsoOfIsFlat g hg i K)) x').trans
      (Set.ext_iff.1 (supportOfSheaf_modulePullback_eq_of_isFlat B S hS g hg _ (hK i)) x')

end Degrees

/-! ### Stalks on étale germs -/

section Stalk

/-- The stalk $\mathcal{H}^i(E)_u$ is nonzero exactly when the point `u` of the algebraic space `U`
is in the support of $\mathcal{H}^i(E)$, for quasi-coherent $\mathcal{H}^i(E)$ (Stacks 07TY,
AxiomMath's
`AlgebraicGeometry.Space.supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent`). -/
theorem isZero_cohomologyStalk_iff {U : BigFppfOver B S hS} {E : D B S hS (yonedaSpace B S hS U)}
    (hE : Dqc _ E) (i : ℤ) (u : (BigFppfOver.toScheme B S hS).obj U) :
    IsZero (cohomologyStalk E i u) ↔
      i ∉ cohomologyDegrees E ((pointsEquivScheme B S hS U).symm u) := by
  have : ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (yonedaSpace B S hS U).1
      (yonedaSpace B S hS U).2) i).obj E).IsQuasicoherentOnSite := hE i
  have h := Set.ext_iff.1 (supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent B S hS
    (yonedaSpace B S hS U) (selfChart B S hS U)
    ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (yonedaSpace B S hS U).1
      (yonedaSpace B S hS U).2) i).obj E)) u
  refine (AddCommGrpCat.isZero_iff_subsingleton.trans not_nontrivial_iff_subsingleton.symm).trans
    (not_congr (((SheafOfModules.mem_supp_iff_nontrivial_stalk
      (representedZariskiRestriction B S hS U (yonedaSpace B S hS U).2 _)
        u).symm.trans h).trans ?_))
  exact iff_of_eq (congrArg (i ∈ cohomologyDegrees E ·)
    (congrFun (pointsMap_id B S hS (yoneda.obj U)) _))

/-- Two flat morphisms to the same algebraic space: at points with the same image, the pullbacks
of an object with quasi-coherent cohomology have nonzero cohomology in the same degrees.

The fibre product `W` of the two morphisms has a point above both (Stacks 03H4), its projections
are flat, and the pullbacks of `K` to `W` along the two sides agree. -/
theorem cohomologyDegrees_pull_eq_of_isFlat {X V V' : AlgebraicSpaces B S hS} {a : V ⟶ X}
    {b : V' ⟶ X} (ha : IsFlatHom a) (hb : IsFlatHom b) {K : D B S hS X}
    (hV : Dqc V ((pull a).obj K)) (hV' : Dqc V' ((pull b).obj K)) {v : Pts V} {v' : Pts V'}
    (h : ptsMap a v = ptsMap b v') :
    cohomologyDegrees ((pull a).obj K) v = cohomologyDegrees ((pull b).obj K) v' := by
  have sq := IsPullback.of_hasPullback a b
  obtain ⟨w, rfl, rfl⟩ := exists_points_of_isPullback B S hS
    (sq.map (ObjectProperty.ι _)) v v' h
  have hp : IsFlatHom (pullback.fst a b) :=
    (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip hb
  have hq : IsFlatHom (pullback.snd a b) :=
    (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq ha
  refine (cohomologyDegrees_pull_of_isFlat _ hp hV w).symm.trans
    (Eq.trans (cohomologyDegrees_eq_of_iso ?_ w) (cohomologyDegrees_pull_of_isFlat _ hq hV' w))
  exact ((BaseChange.pullComp B S hS _ a).app K).symm ≪≫
    eqToIso (by rw [pullback.condition]) ≪≫ (BaseChange.pullComp B S hS _ b).app K

/-- **Lemma 3.5** (`lem:local-sup-space`).  Let `g : X' ⟶ X` be a flat morphism of algebraic
spaces, and let `x'` be a point of `X'` with image `x`.  For étale morphisms `a : U ⟶ X` and
`a' : U' ⟶ X'` from schemes, points `u` above `x` and `u'` above `x'`, and `K` with quasi-coherent
cohomology, $\mathcal{H}^i(\mathbf{L}a^*K)_u = 0$ if and only if
$\mathcal{H}^i(\mathbf{L}(a')^*\mathbf{L}g^*K)_{u'} = 0$.

Source statement: Let $g\colon X^\prime\to X$ be a flat morphism of quasi-separated locally
Noetherian algebraic spaces.  Choose $x^\prime\in|X^\prime|$ with image $x\in|X|$.  Consider étale
germs $a\colon(U,u)\to(X,x)$ and $a^\prime\colon(U^\prime,u^\prime)\to(X^\prime,x^\prime)$.  Pick
$K\in D^-_{\operatorname{coh}}(X)$ and $i\in\mathbb{Z}$.  Then
$\mathcal{H}^i(\mathbf{L}a^{\ast}K)_u=0$ if, and only if,
$\mathcal{H}^i(\mathbf{L}(a^\prime)^{\ast}\mathbf{L}g^{\ast}K)_{u^\prime}=0$.

The spaces are arbitrary, and `K` only has quasi-coherent cohomology, so the statement implies the
printed one. -/
@[paper Lan26k "lem:local-sup-space"]
theorem isZero_cohomologyStalk_pull_iff_of_isFlat {X X' : AlgebraicSpaces B S hS} {g : X' ⟶ X}
    (hg : IsFlatHom g) {x : Pts X} {x' : Pts X'} (hx : ptsMap g x' = x) {U U' : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a.hom u x)
    {a' : yonedaSpace B S hS U' ⟶ X'} (ha' : Space.IsEtale B S hS a'.hom)
    {u' : (BigFppfOver.toScheme B S hS).obj U'} (hu' : ChartPoint B S hS U' a'.hom u' x')
    {K : D B S hS X} (hK : Dqc X K) (i : ℤ) :
    IsZero (cohomologyStalk ((pull a).obj K) i u) ↔
      IsZero (cohomologyStalk ((pull a').obj ((pull g).obj K)) i u') := by
  have hU := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS a K hK
  have hU' := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS a' _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS g K hK)
  have hga : IsFlatHom (a' ≫ g) :=
    isFlat_comp B S hS (yonedaSpace B S hS U').2 X'.2 X.2 _ _ (isFlat_of_isEtale B S hS ha') hg
  rw [isZero_cohomologyStalk_iff hU, isZero_cohomologyStalk_iff hU',
    cohomologyDegrees_pull_eq_of_isFlat (isFlat_of_isEtale B S hS ha) hga hU
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (a' ≫ g) K hK)
      (v' := (pointsEquivScheme B S hS U').symm u') ?_,
    cohomologyDegrees_eq_of_iso ((BaseChange.pullComp B S hS a' g).app K)]
  · rfl
  · rw [ptsMap_symm_eq_of_chartPoint hu, ← hx, ← ptsMap_symm_eq_of_chartPoint hu']
    exact (pointsMap_comp_apply B S hS a'.hom g.hom _).symm

end Stalk

/-! ### The pointwise supremum -/

section Sup

variable {X : AlgebraicSpaces B S hS}

/-- **The degrees of nonzero cohomology at a point are computed on every étale germ**: for `K` with
quasi-coherent cohomology, an étale morphism `a : U ⟶ X` from a scheme and a point `u` above `x`,
they are the `i` with $\mathcal{H}^i(\mathbf{L}a^*K)_u \neq 0$. -/
theorem mem_cohomologyDegrees_iff {x : Pts X} {U : BigFppfOver B S hS}
    {a : yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (hu : ChartPoint B S hS U a.hom u x)
    {K : D B S hS X} (hK : Dqc X K) (i : ℤ) :
    i ∈ cohomologyDegrees K x ↔ ¬ IsZero (cohomologyStalk ((pull a).obj K) i u) := by
  rw [isZero_cohomologyStalk_iff
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS a K hK), not_not,
    cohomologyDegrees_pull_of_isFlat a (isFlat_of_isEtale B S hS ha) hK,
    ptsMap_symm_eq_of_chartPoint hu]

/-- On the support of a bounded above object the pointwise supremum is a maximum. -/
theorem isGreatest_supAt {K : D B S hS X} (hK : DerivedCategory.TStructure.t.minus K) {x : Pts X}
    (hx : x ∈ supp X K) : IsGreatest (cohomologyDegrees K x) (supAt K x) := by
  obtain ⟨n, hn⟩ := hK
  have : K.IsLE n := hn
  have hb : BddAbove (cohomologyDegrees K x) := ⟨n, fun _ hi ↦ le_of_mem_cohomologyDegrees hi⟩
  exact ⟨Int.csSup_mem ((mem_supp_iff_nonempty_cohomologyDegrees K x).1 hx) hb,
    fun _ hi ↦ le_csSup hb hi⟩

/-- **Corollary 3.7** (`cor:flat_pullback_sup`), flat pullback.  Let `g : X' ⟶ X` be a flat morphism
of algebraic spaces, `K` an object of $D(\mathcal{O}_X)$ with quasi-coherent cohomology and `x'` a
point of `X'` with image `x`.  Then `x'` is in the support of $\mathbf{L}g^*K$ if and only if `x` is
in the support of `K`, and $\operatorname{sup}_{x'}(\mathbf{L}g^*K) = \operatorname{sup}_x(K)$.

Source statement: Let $X$ be a Noetherian algebraic space and
$K\in D^-_{\operatorname{coh}}(X)$.  Suppose $g\colon X^\prime\to X$ is a flat morphism from a
Noetherian algebraic space.  Choose $x^\prime\in|X^\prime|$ which maps to $x\in|X|$.  Then
$x^\prime\in\operatorname{Supp}(\mathbf{L}g^{\ast}K)$ if, and only if,
$x\in\operatorname{Supp}(K)$.  If these conditions hold, then
$\operatorname{sup}_{x^\prime}(\mathbf{L}g^{\ast}K)=\operatorname{sup}_x(K)$. -/
@[paper Lan26k "cor:flat_pullback_sup" "(flat pullback)"]
theorem supAt_pull_of_isFlat {X' : AlgebraicSpaces B S hS} {g : X' ⟶ X} (hg : IsFlatHom g)
    {K : D B S hS X} (hK : Dqc X K) {x : Pts X} {x' : Pts X'} (hx : ptsMap g x' = x) :
    (x' ∈ supp X' ((pull g).obj K) ↔ x ∈ supp X K) ∧ supAt ((pull g).obj K) x' = supAt K x := by
  subst hx
  have h := cohomologyDegrees_pull_of_isFlat g hg hK x'
  exact ⟨by rw [mem_supp_iff_nonempty_cohomologyDegrees, h,
    mem_supp_iff_nonempty_cohomologyDegrees], congrArg sSup h⟩

/-- **Corollary 3.7** (`cor:flat_pullback_sup`), the last claim.  For a nonzero bounded above object
`K` of $D(\mathcal{O}_X)$, the supremum of `K` is the largest of the pointwise suprema of `K` at the
points of its support.

Source statement: Let $X$ be a Noetherian algebraic space and $K\in D^-_{\operatorname{coh}}(X)$.
Suppose $g\colon X^\prime\to X$ is a flat morphism from a Noetherian algebraic space. Choose
$x^\prime\in|X^\prime|$ which maps to $x\in|X|$. [...] Moreover, if $K\in
D^b_{\operatorname{coh}}(X)$ is nonzero, then
$\operatorname{sup}(K)=\max\{\operatorname{sup}_x(K):x\in\operatorname{Supp}(K)\}$. (Note that
$D^-_{\operatorname{coh}}(X) \subseteq D^-(\mathcal{O}_X)$, and so we are applying Definition 3.1.)

A module on the small étale site is zero exactly when its support is empty (AxiomMath's
`AlgebraicGeometry.Space.supportOfSheaf_eq_empty_iff_isZero`), so no coherence is needed. -/
@[paper Lan26k "cor:flat_pullback_sup" "(last claim)"]
theorem isGreatest_sup {K : D B S hS X} (hK : ¬ IsZero K)
    (hK' : DerivedCategory.TStructure.t.minus K) :
    IsGreatest (supAt K '' supp X K) (DerivedCategory.sup K) := by
  have := DerivedCategory.isLE_sup hK hK'
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.2 fun h ↦
    DerivedCategory.not_isZero_homology_sup hK hK'
      ((supportOfSheaf_eq_empty_iff_isZero B S hS X _).1 h)
  have hxK : x ∈ supp X K := (mem_supp_iff_nonempty_cohomologyDegrees K x).2 ⟨_, hx⟩
  refine ⟨⟨x, hxK, le_antisymm ?_ ((isGreatest_supAt hK' hxK).2 hx)⟩, ?_⟩
  · exact le_of_mem_cohomologyDegrees (isGreatest_supAt hK' hxK).1
  · rintro _ ⟨y, hy, rfl⟩
    exact le_of_mem_cohomologyDegrees (isGreatest_supAt hK' hy).1

end Sup

end DCAG.AlgebraicSpace
