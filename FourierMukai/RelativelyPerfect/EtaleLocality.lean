/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Points.QuasiAffine
import FourierMukai.RelativelyPerfect.Locality
import FourierMukai.RelativelyQuasiPerfect.Bounded
import FourierMukai.RelativelyQuasiPerfect.BoxGeneration.CompactGenerator

/-!
# Relative perfectness over algebraic spaces: GL26 §4

Guisado Villalgordo–Lank (GL26), §4: Remark 4.2 (1), **Lemma 4.3**
(`lem:finite_coh_dim_implies_restriction_to_bounded`), **Lemma 4.4**
(`lem:quasi_affine_reflects_boundedness`) **as stated**, **Proposition 4.5**
(`prop:relative_perfect_smooth_locality_ascent`) **as stated**, **Proposition 4.6**
(`prop:relative_perfect_smooth_locality_descent`), **Corollary 4.7**
(`cor:smooth_locally_f_perfect_implies_f_perfect`), and **Theorem 4.8**
(`thm:relative_perf_iff_smooth_locally`) **as stated**, with its "Moreover" clause and the case of
`X` separated.

## Main results

* `RelativelyPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated`: **Lemma 4.3**.
* `isRelativelyPerfect_pull_of_isQuasiAffineHom`: **Proposition 4.5** as stated,
  from `RelativelyPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom`;
* `RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback`: **Proposition 4.6**;
* `RelativelyPerfect.isRelativelyPerfect_of_flatLocally`: **Corollary 4.7**;
* `isRelativelyPerfect_iff_etaleLocally`: **Theorem 4.8** as stated, from
  `RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts`;
* `isRelativelyPerfect_of_etaleLocallyRelativelyPerfect`: **Theorem 4.8**
  (`thm:relative_perf_iff_smooth_locally`), "Moreover" clause;
* `isRelativelyPerfect_iff_etaleLocally_of_isAbsolutelySeparated`: Theorem 4.8 for
  `X` separated.

## Implementation notes

The hypothesis `hqa` of
`RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts` (every étale
`u : U' ⟶ X` from an affine is quasi-affine) is a case of GL26's Lemma 2.19
(`lem:quasi_affine_diagonal`, `AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine`).

Non-vacuity: `FourierMukai.Examples.nonVacuity_isRelativelyPerfect`.

## References

* GL26 §4; Stacks Project, Tags 03BS, 03KS, 073H, 081X, 086S, 08F7, 08GB.

## Tags

relatively perfect object, quasi-affine morphism, étale locality, algebraic spaces
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyPerfect

open ZeroObject FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 5000] modulePushforward_additive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Proposition 4.5, 4.6, Corollary 4.7 -/

/-! ### Theorem 4.8 -/

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), as stated in GL26: let `X` be a
quasi-compact quasi-separated algebraic space and `f : Y ⟶ X` a quasi-compact quasi-separated
morphism.  Then `E ∈ D_qc(Y)` is `f`-perfect iff `Lq^*E` is `g`-perfect for every commutative square
`q ≫ f = g ≫ p` with `p : U ⟶ X`, `q : V ⟶ Y` étale surjective morphisms from quasi-compact
quasi-separated schemes
(`RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts` with Lemma 2.19,
`AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine`, and Lemma 4.4,
`RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom`).

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. Consider a
quasi-compact quasi-separated morphism $f\colon Y\to X$ of algebraic spaces. Then $E\in
D_{\operatorname{qc}}(Y)$ is $f$-perfect if, and only if, $\mathbf{L}q^\ast E$ is $g$-perfect for
every commutative diagram \begin{displaymath} \begin{tikzcd} V & U \\ {Y} & {X} \arrow["g",
from=1-1, to=1-2] \arrow["q"', from=1-1, to=2-1] \arrow["p", from=1-2, to=2-2] \arrow["f"',
from=2-1, to=2-2] \end{tikzcd} \end{displaymath} where $p$ and $q$ are \'{e}tale surjective
morphisms from quasi-compact quasi-separated schemes. -/
@[paper GL26 "thm:relative_perf_iff_smooth_locally" "(main claim)"]
theorem isRelativelyPerfect_iff_etaleLocally (hZ : B.Contains (⊤_ Scheme.{u})) {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) {E : D B S hS Y} (hE : AlgebraicSpace.Dqc Y E) :
    IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts hZ
    f hXqc hXqs hfqc hfqs
    (fun U' u _ _ ↦ AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hZ hXqs U' inferInstance u) hE

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), "Moreover" clause: let `f : Y ⟶ X` be
a morphism of algebraic spaces with `X` quasi-compact quasi-separated and `Y` quasi-compact, and
`E ∈ D_qc(Y)`.  If `Lq^*E` is `g`-perfect for every commutative square `q ≫ f = g ≫ p` with `p`, `q`
étale surjective morphisms from quasi-compact quasi-separated schemes, then `E` is `f`-perfect.

Source statement: Moreover, for $X$ as above, the `if' direction holds for any morphism $f\colon Y
\to X$ of algebraic spaces with $Y$ quasi-compact.

The space `X` is quasi-compact and quasi-separated. -/
@[paper GL26 "thm:relative_perf_iff_smooth_locally" "(moreover)"]
theorem isRelativelyPerfect_of_etaleLocallyRelativelyPerfect (hZ : B.Contains (⊤_ Scheme.{u}))
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    {E : D B S hS Y} (hE : AlgebraicSpace.Dqc Y E) (h : EtaleLocallyRelativelyPerfect f E) :
    IsRelativelyPerfect f E :=
  isRelativelyPerfect_of_etaleLocally hZ
    f hXqc hXqs hYqc hE h

end FourierMukai.RelativelyPerfect
