/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Perfectness.PointHomVanishing
import FourierMukai.Perfectness.ClosedPoints

/-!
# GL26 Proposition 3.12, the nine conditions

Guisado Villalgordo–Lank (GL26), **Proposition 3.12** (`prop:perfectness`): for a quasi-compact
quasi-separated algebraic space `X` and a pseudo-coherent `E ∈ D^b_qc(X)`, the nine conditions of
`FourierMukai/Perfectness/Characterization.lean` are equivalent (`perf_tfae`).
The "moreover" claim ((4) ⇒ (1) for `X` quasi-compact) is `perf_of_fibreBounded`,
the last claim (descent of perfectness) is `perf_of_perf_pull_of_flat_surjective`.

## Main results

* `perf_tfae`: **Proposition 3.12**, the nine conditions are equivalent.

## Implementation notes

### Proof

(1) ⇒ (2) ⇒ (3) ⇒ (4) ⇒ (8) ⇒ (9) ⇒ (1), the steps being
`Perfectness.hasFiniteFlatDimension_of_perf`,
Lemma 3.1 (`Perfectness.tensorPointBounded_of_hasFiniteFlatDimension`), Lemma 3.3
(`fibreBounded_of_tensorPointBounded`),
Lemma 3.4 (`homBounded_of_fibreBounded`), (8) ⇒ (9)
(`Perfectness.homPointBounded_of_homBounded`) and
Lemma 3.6 (`perf_of_homPointBounded`); (4) ⇒ (5), (6) ⇒ (7) are immediate, and (5) ⇒ (1),
(7) ⇒ (1) are Lemma 3.8 and Lemma 3.9 with (4) ⇒ (1) (`perf_of_fibreBoundedSome`,
`Perfectness.perf_of_fibreBoundedSomeClosed`).

## References

* GL26 §3, Proposition 3.12, Lemmas 3.1, 3.3, 3.4, 3.6, 3.8, 3.9.

## Tags

perfect complex, derived fibre, algebraic spaces
-/

namespace FourierMukai.Perfectness

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Proposition 3.12** (`prop:perfectness`), as stated: for `X` quasi-compact and quasi-separated
and `E ∈ D^b_qc(X)` pseudo-coherent, the following are equivalent: (1) `E` is perfect; (2) `E` has
finite flat dimension; (3) `E ⊗^L Ri_*𝒪_{Spec k} ∈ D^b_qc(X)` for every representative `i` of every
point; (4) `Li^*E ∈ D^b_qc(Spec k)` for every representative `i` of every point; (5) every point has
a representative `i` with `Li^*E ∈ D^b_qc(Spec k)`; (6) as (4), for the closed points; (7) as (5),
for the closed points; (8) `R𝓗om(E, A) ∈ D^b_qc(X)` for every `A ∈ D^b_qc(X)`; (9)
`R𝓗om(E, Ri_*𝒪_{Spec k}) ∈ D^b_qc(X)` for every representative `i` of every point.  Proof: module
docstring.

Source statement: Let $X$ be a quasi-compact quasi-separated algebraic space. For any $E\in
D^b_{\operatorname{qc}}(X)$ pseudocoherent, the following are equivalent: (1) $E$ is perfect (2) $E$
has finite flat dimension (3) $E\otimes^{\mathbf{L}} \mathbf{R} i_\ast
\mathcal{O}_{\operatorname{Spec}(k)} \in D^b_{\operatorname{qc}}(X)$ for all $i\colon
\operatorname{Spec}(k) \to X$ that represents any $p\in |X|$ (4) $\mathbf{L}i^\ast E\in
D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for all $i\colon \operatorname{Spec}(k) \to X$ that
represents any $p\in |X|$ (5) for any $p\in |X|$ there exists a representative $i\colon
\operatorname{Spec}(k) \to X$ such that $\mathbf{L}i^\ast E\in
D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ (6) $\mathbf{L}i^\ast E\in
D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ for any $i\colon \operatorname{Spec}(k) \to X$ that
represents any closed $p\in |X|$ (7) for any closed $p\in |X|$ there exists a representative
$i\colon \operatorname{Spec}(k) \to X$ such that $\mathbf{L}i^\ast E\in
D^b_{\operatorname{qc}}(\operatorname{Spec}(k))$ (8) $\operatorname{\mathbf{R}\mathcal{H}\!
\mathit{om}}(E,A)\in D^b_{\operatorname{qc}}(X)$ for all $A\in D^b_{\operatorname{qc}}(X)$ (9)
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, \mathbf{R} i_\ast
\mathcal{O}_{\operatorname{Spec}(k)})\in D^b_{\operatorname{qc}}(X)$ for all $i\colon
\operatorname{Spec}(k) \to X$ that represents any $p\in |X|$. Moreover, $\eqref{prop:perfectness4}
\implies \eqref{prop:perfectness1}$ holds for every quasi-compact algebraic space $X$ and every
pseudocoherent $E\in D^b_{\operatorname{qc}}(X)$. Lastly, let $f\colon Y \to X$ be a flat surjective
morphism of Noetherian algebraic spaces and $E\in D_{\operatorname{qc}}(X)$. If $\mathbf{L}f^\ast
E\in \operatorname{Perf}(Y)$, then $E\in \operatorname{Perf}(X)$. -/
@[paper GL26 "prop:perfectness"]
theorem perf_tfae (hZ : B.Contains (⊤_ Scheme.{u}))
    {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS hZ X.1) {E : D B S hS X} (hE : Dbqc X E)
    (hpc : AlgebraicSpace.IsPseudoCoherent X E) :
    [AlgebraicSpace.Perf X E, HasFiniteFlatDimension X E, TensorPointBounded X E, FibreBounded X E,
      FibreBoundedSome X E, FibreBoundedClosed X E, FibreBoundedSomeClosed X E, HomBounded X E,
      HomPointBounded X E].TFAE := by
  tfae_have 1 → 2 := FourierMukai.Perfectness.hasFiniteFlatDimension_of_perf hXqc
  tfae_have 2 → 3 := FourierMukai.Perfectness.tensorPointBounded_of_hasFiniteFlatDimension hZ hXqs
  tfae_have 3 → 4 := fibreBounded_of_tensorPointBounded hZ hXqs ((dbqc_iff E).1 hE).2
  tfae_have 4 → 8 := homBounded_of_fibreBounded hXqc hE hpc
  tfae_have 8 → 9 := FourierMukai.Perfectness.homPointBounded_of_homBounded hZ hXqs
  tfae_have 9 → 1 := perf_of_homPointBounded hZ hXqc hXqs hE hpc
  tfae_have 4 → 5 := fibreBoundedSome_of_fibreBounded
  tfae_have 5 → 1 := perf_of_fibreBoundedSome hXqc hE hpc
  tfae_have 4 → 6 := fibreBoundedClosed_of_fibreBounded
  tfae_have 6 → 7 := fibreBoundedSomeClosed_of_fibreBoundedClosed
  tfae_have 7 → 1 := perf_of_fibreBoundedSomeClosed hZ hXqc hXqs hE hpc
  tfae_finish

end FourierMukai.Perfectness
