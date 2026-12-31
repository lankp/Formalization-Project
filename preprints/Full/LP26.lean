/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietoris
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ProperClosedSubsetUnion

/-!
# The numbered results of [LP26] proved in the third tier

Each numbered result of [LP26] whose tagged declaration needs the modules of
`DerivedCategoriesAndAlgebraicGeometryFull`,
stated against the vocabulary of the `Defs.lean` files it imports and proved by `sorry`: the
challenge of Lake's comparator `comparator/Full/LP26.json`, whose solution is
`test/Comparator/Full/LP26.lean`.  A theorem is named after the label of its result.
The results proved in the lower tiers are stated in `preprints/LP26.lean` and
`preprints/Spaces/LP26.lean`.

## Implementation notes

* The closed subset of `|X|`, `S` in [LP26], is `T` here; `S` is the base scheme of the site.
* Direct sums are indexed by `Type u`, the universe of the modules: weak approximability is
  `IsWeaklyApproximable.{u}`, and a compact object is AxiomMath's `IsCompactObject.{u}`.
* `E.IsLE n` and `E.IsGE n` say that `H^i(E) = 0` for `i > n`, respectively for `i < n`.

## References

* [LP26] P. Lank, B. Pauwels, *Gluing weak approximability along recollements*.
-/

namespace LP26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space
open DCAG.AlgebraicSpace
open DCAG.WeakApproximability

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify
  AlgebraicGeometry.Space.smallEtaleRingedSite_wEqualsLocallyBijective
attribute [local instance] pointTopology

-- AxiomMath has several proofs of these properties; one is chosen here, so that the statements are
-- the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000]
  AlgebraicGeometry.Space.derivedCategoryB_isQuasicoherentOnSite_isStableUnderShift
  AlgebraicGeometry.Space.quasicoherentDerivedProperty_isTriangulated
  AlgebraicGeometry.Space.smallEtaleRingedSite_hasSheafify_over
  DerivedCategory.instAdditiveShiftFunctorInt DerivedCategory.instPretriangulated

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Corollary 1.2** (`cor:weak_approx_spaces`): let `X` be a quasi-compact quasi-separated
algebraic space.  Then $D_{\mathrm{qc},T}(X)$ is weakly approximable for every closed `T ⊆ |X|`
with quasi-compact complement, and $D_{\mathrm{qc}}(X)$ is weakly approximable.  If `X` is
Noetherian, $D_{\mathrm{qc},T}(X)$ is coherent for every such `T`.

The statement includes that $D_{\mathrm{qc},T}(X)$ and $D_{\mathrm{qc}}(X)$ have small coproducts,
which belongs to weak approximability by the convention of [LP26] after Definition 2.1.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Suppose
$S\subseteq |X|$ is a closed subset with quasi-compact complement.  Then
$D_{\operatorname{qc},S}(X)$ is weakly approximable.  In particular, $D_{\operatorname{qc}}(X)$ is
weakly approximable.  If $X$ is Noetherian, then $D_{\operatorname{qc},S}(X)$ is coherent. -/
theorem cor_weak_approx_spaces (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) :
    (∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
        HasCoproducts.{u} (quasicoherentDerivedSupportedOn X T).FullSubcategory ∧
          IsWeaklyApproximable.{u}
            (quasicoherentDerivedSupportedOn X T).FullSubcategory) ∧
      (HasCoproducts.{u} (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) ∧
        IsWeaklyApproximable.{u}
          (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)) ∧
      (IsNoetherian B S hS B.contains_terminal X.1 →
        ∀ T : Set (points B S hS X.1), IsClosed T → _root_.IsCompact Tᶜ →
          DCAG.WeakApproximability.IsCoherent.{u}
            (quasicoherentDerivedSupportedOn X T).FullSubcategory) := by
  sorry

/-- **Remark 5.2**: for an algebraic space `X` and `T ⊆ |X|`, the standard `t`-structure of `D(X)`
induces one on $D_{\mathrm{qc},T}(X)$: there is a `t`-structure whose aisles are the objects `E`
with `H^i(E) = 0` for `i > n`, and whose coaisles are the objects `E` with `H^i(E) = 0` for `i < n`.

The printed statement is the case in which `X` is quasi-compact and quasi-separated and `T` is
closed with quasi-compact complement.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Pick a closed subset
$S\subseteq |X|$ with quasi-compact complement.  [...] $D^{\leq 0}(X)$ consists of objects
$E\in D(X)$ such that $\mathcal{H}^j (E)=0$ for $j >0$ [...] $D^{\geq 0}(X)$ consists of objects
$E\in D(X)$ such that $\mathcal{H}^j (E)=0$ for $j <0$.  [...]  Hence, the standard $t$-structure
induces a $t$-structure on $D_{\operatorname{qc},S}(X)$, which is denoted by
$(D^{\leq 0}_{\operatorname{qc},S}(X), D^{\geq 0}_{\operatorname{qc},S}(X))$. -/
theorem remark_5_2 (X : AlgebraicSpaces B S hS) (T : Set (points B S hS X.1)) :
    ∃ t : Triangulated.TStructure (quasicoherentDerivedSupportedOn X T).FullSubcategory,
      (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧ ∀ n E, t.ge n E ↔ E.obj.obj.IsGE n := by
  sorry

/-- **Remark 5.4**: standard W.A. implies W.A.

Source statement: It is easy to see that standard W.A. implies W.A. in the sense of
[Definition 5.3]. -/
theorem remark_5_4 (X : AlgebraicSpaces B S hS) (h : SatisfiesStandardWA X) : SatisfiesWA X := by
  sorry

/-- **Lemma 5.5** (`lem:compact_ext_vanishing`): let `X` be a quasi-compact quasi-separated
algebraic space and `G` a compact object of $D_{\mathrm{qc}}(X)$.  There is an integer `N` such that
`Hom(G, G[n]) = 0` for every `n > N`.

Source statement: Let $X$ be a quasi-compact and quasi-separated algebraic space.  If $G$ is a
compact object of $D_{\operatorname{qc}}(X)$, then there exists an integer $N$ such that
$\operatorname{Hom}(G,G[n])=0$ for every $n>N$. -/
theorem lem_compact_ext_vanishing (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (G : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) (hG : IsCompactObject.{u} G) :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G ⟶ G⟦n⟧, f = 0 := by
  sorry

/-- **Lemma 5.6** (`lem:perf_vanishing`): let `X` be a quasi-compact quasi-separated algebraic
space, `T ⊆ |X|` closed with quasi-compact complement, and `G'` a compact object of
$D_{\mathrm{qc},T}(X)$.  Then `Hom(G', G'[n]) = 0` for all `n ≫ 0`.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space.  Choose
$S\subseteq |X|$ closed with quasi-compact complement.  If $G^\prime$ is a compact object of
$D_{\operatorname{qc},S}(X)$, then $\operatorname{Hom}(G^\prime,G^\prime[n])=0$ for $n\gg 0$. -/
theorem lem_perf_vanishing (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (T : Set (points B S hS X.1))
    (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (G' : (quasicoherentDerivedSupportedOn X T).FullSubcategory) (hG' : IsCompactObject.{u} G') :
    ∃ N : ℤ, ∀ n : ℤ, N < n → ∀ f : G' ⟶ G'⟦n⟧, f = 0 := by
  sorry

/-- **Lemma 5.7** (`lem:qcqs_open_pushforward`): let `j : U ⟶ X` be a quasi-compact open immersion
of algebraic spaces with `X` quasi-compact.  Then
$\mathbf{R}j_*\colon D_{\mathrm{qc}}(U) \to D_{\mathrm{qc}}(X)$ preserves small coproducts, and
there is an `r ≥ 0` with
$\mathbf{R}j_*D^{\leq 0}_{\mathrm{qc}}(U) \subseteq D^{\leq r}_{\mathrm{qc}}(X)$.  For every open
`V ⊆ |U|`, $\mathbf{R}j_*$ restricts to a functor
$D_{\mathrm{qc},|U| \setminus V}(U) \to D_{\mathrm{qc},|X| \setminus j(V)}(X)$ with the same two
properties.

An open immersion is quasi-separated; the hypothesis `hjqs` enters the definition of
$\mathbf{R}j_*$ on $D_{\mathrm{qc}}$.

Source statement: Let $j\colon U \to X$ be a quasi-compact open immersion of algebraic spaces with
$X$ quasi-compact.  Then
$\mathbf{R}j_\ast\colon D_{\operatorname{qc}}(U) \to D_{\operatorname{qc}}(X)$ preserves small
coproducts.  There is an integer $r\geq 0$ such that
$\mathbf{R}j_\ast D^{\leq 0}_{\operatorname{qc}}(U) \subseteq D^{\leq r}_{\operatorname{qc}}(X)$.
For any open subset $V\subseteq |U|$, the same statements hold for the restricted functor
$\mathbf{R}j_\ast\colon D_{\operatorname{qc},|U|\setminus V}(U) \to
D_{\operatorname{qc},|X|\setminus V}(X)$. -/
theorem lem_qcqs_open_pushforward {U X : AlgebraicSpaces B S hS} (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjqs : IsQuasiSeparated B S hS j.hom) (hX : IsQuasiCompactSpace B S hS X.1) :
    ((∀ I : Type u, PreservesColimitsOfShape (Discrete I) (pushQc j hjqc hjqs)) ∧
        ∃ r : ℤ, 0 ≤ r ∧ ∀ E, E.obj.IsLE 0 → ((pushQc j hjqc hjqs).obj E).obj.IsLE r) ∧
      ∀ V : Set (points B S hS U.1), IsOpen V →
        ∃ R : (quasicoherentDerivedSupportedOn U Vᶜ).FullSubcategory ⥤
            (quasicoherentDerivedSupportedOn X
              (pointsMap B S hS U.1 j.hom '' V)ᶜ).FullSubcategory,
          Nonempty (R ⋙ ObjectProperty.ι _ ≅ ObjectProperty.ι _ ⋙ pushQc j hjqc hjqs) ∧
            (∀ I : Type u, PreservesColimitsOfShape (Discrete I) R) ∧
            ∃ r : ℤ, 0 ≤ r ∧ ∀ E, E.obj.obj.IsLE 0 → (R.obj E).obj.obj.IsLE r := by
  sorry

/-- **Proposition 5.8** (`prop:A8`): let the open immersion `U ⊆ X` and `f : Y ⟶ X` be an elementary
distinguished square of quasi-compact quasi-separated algebraic spaces.  If `U` and `Y` satisfy
W.A., so does `X`; if they satisfy standard W.A., so does `X`.

`U` is quasi-separated as an open subspace of `X`.

Source statement: Consider an elementary distinguished square $j\colon U\to X$ and $f\colon Y\to X$
of quasi-compact quasi-separated algebraic spaces (here $j$ is an open immersion [...]).  If $U$ and
$Y$ satisfy (resp. standard) W.A., then so does $X$. -/
theorem prop_A8 {X Y : AlgebraicSpaces B S hS} {U : Subfunctor X.1} (f : Y ⟶ X)
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 U f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y) :
    (SatisfiesWA (edsOpen B S hS hsq) → SatisfiesWA Y → SatisfiesWA X) ∧
      (SatisfiesStandardWA (edsOpen B S hS hsq) → SatisfiesStandardWA Y →
        SatisfiesStandardWA X) := by
  sorry

-- the name repeats the label of the result, with `-` written `_`
set_option linter.style.nameCheck false in
/-- **Lemma 5.9** (`lem:characterize_T-_c`): let `X` be a quasi-compact quasi-separated algebraic
space that satisfies standard W.A., `T ⊆ |X|` closed with quasi-compact complement, and
$\mathcal{T} = D_{\mathrm{qc},T}(X)$.  For a `t`-structure of the preferred equivalence class of
$\mathcal{T}$, an object of $\mathcal{T}$ lies in $\mathcal{T}^-_c$ if and only if it is
pseudo-coherent in `D(X)`.  If `X` is Noetherian, it lies in $\mathcal{T}^-_c$ (resp.
$\mathcal{T}^b_c$) if and only if it is bounded above (resp. bounded) with coherent cohomology
sheaves.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space that satisfies standard
W.A.  Fix a closed subset $S\subseteq|X|$ with quasi-compact complement.  Set
$\mathcal{T}:=D_{\operatorname{qc},S}(X)$.  Then $\mathcal{T}^-_c$ consists of the objects of
$\mathcal{T}$ that are pseudocoherent in $D(X)$ and supported on $S$.  If $X$ is Noetherian,
$\mathcal{T}^?_c = D^?_{\operatorname{coh},S}(X)$ for $?\in \{-,b\}$. -/
theorem lem_characterize_T__c (X : AlgebraicSpaces B S hS) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (h : SatisfiesStandardWA X)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) (hTc : _root_.IsCompact Tᶜ)
    (t : Triangulated.TStructure (quasicoherentDerivedSupportedOn X T).FullSubcategory)
    (ht : InPreferredClass.{u} t) :
    (∀ E, minusC t (fun D ↦ IsCompactObject.{u} D) E ↔
        (smallEtaleRingedSite B S hS X.1 X.2).IsPseudoCoherent E.obj.obj) ∧
      (IsNoetherian B S hS B.contains_terminal X.1 → ∀ E,
        (minusC t (fun D ↦ IsCompactObject.{u} D) E ↔
          DerivedCategoryB.IsBoundedAbove E.obj.obj ∧ ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
            ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
              E.obj.obj)) ∧
        (boundedC t (fun D ↦ IsCompactObject.{u} D) E ↔
          DerivedCategoryB.IsBounded E.obj.obj ∧ ∀ i : ℤ, SheafOfModules.IsCoherentOnSite
            ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj
              E.obj.obj))) := by
  sorry

end LP26
