/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineFromQuasiAffine
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Locality
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.CompactGenerator

/-!
# Relative perfectness is étale local

For a quasi-compact quasi-separated morphism `f : Y ⟶ X` to a quasi-compact quasi-separated
algebraic space, `E ∈ D_qc(Y)` is `f`-perfect if and only if it is so étale locally on `Y` and `X`
([GL26, Theorem 4.8]).  The case in which étale morphisms from affine schemes to `X` are
quasi-affine, ascent and descent along flat morphisms are in
`library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/Locality.lean`.

## Main results

* `isRelativelyPerfect_iff_etaleLocally`: the theorem;
* `isRelativelyPerfect_of_etaleLocallyRelativelyPerfect`: "if" holds for every morphism `f : Y ⟶ X`
  with `Y` quasi-compact.

## Implementation notes

The hypothesis `hqa` of
`RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts` (every étale
`u : U' ⟶ X` from an affine is quasi-affine) holds on a quasi-separated algebraic space: every
morphism to it from a quasi-affine scheme is quasi-affine
(`AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine`, [GL26, Lemma 2.19]).

An example is `DCAG.Examples.nonVacuity_isRelativelyPerfect`.

## References

* [GL26] Lemma 2.19, Theorem 4.8.

## Tags

relatively perfect object, quasi-affine morphism, étale locality, algebraic spaces
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyPerfect

open ZeroObject DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] modulePushforward_additive

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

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
theorem isRelativelyPerfect_iff_etaleLocally {Y X :
    AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) {E : D B S hS Y} (hE : AlgebraicSpace.Dqc Y E) :
    IsRelativelyPerfect f E ↔ EtaleLocallyRelativelyPerfect f E :=
  isRelativelyPerfect_iff_etaleLocally_of_quasiAffine_charts
    f hXqc hXqs hfqc hfqs
    (fun U' u _ _ ↦ AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hXqs U' inferInstance u) hE

/-- **Theorem 4.8** (`thm:relative_perf_iff_smooth_locally`), "Moreover" clause: let `f : Y ⟶ X` be
a morphism of algebraic spaces with `X` quasi-compact quasi-separated and `Y` quasi-compact, and
`E ∈ D_qc(Y)`.  If `Lq^*E` is `g`-perfect for every commutative square `q ≫ f = g ≫ p` with `p`, `q`
étale surjective morphisms from quasi-compact quasi-separated schemes, then `E` is `f`-perfect.

Source statement: Moreover, for $X$ as above, the `if' direction holds for any morphism $f\colon Y
\to X$ of algebraic spaces with $Y$ quasi-compact.

The space `X` is quasi-compact and quasi-separated. -/
@[paper GL26 "thm:relative_perf_iff_smooth_locally" "(moreover)"]
theorem isRelativelyPerfect_of_etaleLocallyRelativelyPerfect
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    {E : D B S hS Y} (hE : AlgebraicSpace.Dqc Y E) (h : EtaleLocallyRelativelyPerfect f E) :
    IsRelativelyPerfect f E :=
  isRelativelyPerfect_of_etaleLocally
    f hXqc hXqs hYqc hE h

end DCAG.RelativelyPerfect
