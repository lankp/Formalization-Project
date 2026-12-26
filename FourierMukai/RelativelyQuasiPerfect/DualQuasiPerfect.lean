/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Defs
import FourierMukai.AlgebraicSpace.Supported.CompactGeneration
import FourierMukai.BaseChange.BoundedCoherent.TrivialFibre
import FourierMukai.BaseChange.Properness.PerfectnessCoincide
import FourierMukai.Examples.EllipticFibration.EndUnit
import FourierMukai.Examples.EllipticFibration.SphericalFibre
import FourierMukai.Perfectness.Characterization
import FourierMukai.Perfectness.Locality.FlatDescent
import FourierMukai.RelativelyQuasiPerfect.Adjoint
import FourierMukai.WeakApproximability.AlgebraicSpace.Coherence

/-!
# GL26 Lemmas 5.10, 5.11, 5.13, 5.14, Proposition 5.6 and Proposition 6.8 ⇐

Guisado Villalgordo–Lank (GL26), §5 (`sec:quasi-perfect`) and §6.  The results of
`FourierMukai/RelativelyQuasiPerfect/` and `FourierMukai/BaseChange/BoundedCoherent/Converse.lean`
use GL26 Lemma 5.4 (`RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj`,
`FourierMukai/RelativelyQuasiPerfect/BoxGeneration/CompactGenerator.lean`).

## Main results

* **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`):
  `isQuasiPerfect_sheafHomObj_upperTimes_of_perf`, and as stated, for the internal
  Hom of `D_qc(Y)`, `isQuasiPerfect_qcHom_upperTimes`;
* **Lemma 5.11** (`lem:f-quasi-perfect_via_small_coproducts`):
  `RelativelyQuasiPerfect.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom`;
* **Lemma 5.13** (`lem:zero_iff_pushforward_zero`):
  `RelativelyQuasiPerfect.isZero_iff_isZero_push_tensorObj`;
* **Lemma 5.14** (`lem:upper_shriek_preserves_Dplusqc`):
  `RelativelyQuasiPerfect.exists_isGE_upperShriek_obj`;
* **Proposition 5.6** (`prop:preservation_of_perfect`):
  `isQuasiPerfect_snd_iff_perf_transformOver_obj`;
* **Proposition 6.8, (2) ⇒ (1)** (`prop:preservation_of_dbcoh`):
  `BaseChange.isRelativelyPerfect_of_transformOver_preserves_dbCoh`
  (`FourierMukai/BaseChange/BoundedCoherent/Converse.lean`), from GL26 Theorem 1.3
  (`BaseChange.isRelativelyPerfect_tfae`).

## Implementation notes

The statements are those of `FourierMukai/RelativelyQuasiPerfect/` and
`FourierMukai/BaseChange/BoundedCoherent/Converse.lean`. Non-vacuity of Lemmas 5.10 and 5.11:
`FourierMukai.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`,
`FourierMukai.Examples.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom_nonVacuity`
(`f = 𝟙` on an affine space).

## References

* GL26, §5 (`sec:quasi-perfect`): Lemmas 5.4, 5.10, 5.11, 5.13, 5.14, Proposition 5.6; §6,
  Proposition 6.8 (`prop:preservation_of_dbcoh`); Theorem 1.3.

## Tags

quasi-perfect, relatively perfect, upper cross functor, Fourier–Mukai transform, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.RelativelyQuasiPerfect

open ZeroObject FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Lemma 5.10** (`lem:Ballard_relative_perf_implies_dual_is_such`), as stated: for `f : Y ⟶ X` a
morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)` an `f`-quasi-perfect
pseudo-coherent complex, `𝐑𝓗om(E, f^× P)` is `f`-quasi-perfect for every `P ∈ Perf(X)`, where
`𝐑𝓗om(E, -) = qcHom adjY E` is the internal Hom of `D_qc(Y)` (for a coherator `adjY` of `Y`, Stacks
0CR4).  By `isQuasiPerfect_sheafHomObj_upperTimes_of_perf`, `R𝓗om(E, f^× P)` is
`f`-quasi-perfect, in particular in `D_qc(Y)`, so it is isomorphic to `𝐑𝓗om(E, f^× P)` (Lemma 2.11,
`qcHomIsoSheafHomObj`).

Source statement: Let $f\colon Y\to X$ be a morphism of quasi-compact quasi-separated algebraic
spaces. Consider an $f$-quasi-perfect pseudocoherent complex $E$ on $Y$. Then
$\operatorname{\mathbf{R}\mathcal{H}\! \mathit{om}}(E, f^\times P)$ is $f$-quasi-perfect for all
$P\in \operatorname{Perf}(X)$. -/
@[paper GL26 "lem:Ballard_relative_perf_implies_dual_is_such"]
theorem isQuasiPerfect_qcHom_upperTimes {hZ : B.Contains (⊤_ Scheme.{u})}
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom hZ f)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    {Q : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory}
    (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ Q) {E : (AlgebraicSpace.Dqc Y).FullSubcategory}
    (hE : IsQuasiPerfect f E.obj) (hpc : AlgebraicSpace.IsPseudoCoherent Y E.obj)
    (P : (AlgebraicSpace.Dqc X).FullSubcategory) (hP : AlgebraicSpace.Perf X P.obj) :
    IsQuasiPerfect f ((AlgebraicSpace.Dqc Y).ι.obj
      ((qcHom adjY E).obj ((upperTimes f hf).obj P))) := by
  have h := isQuasiPerfect_sheafHomObj_upperTimes_of_perf f hf hXqc hE hpc P hP
  exact isQuasiPerfect_of_iso
    (qcHomIsoSheafHomObj adjY E (tensorQcRightQcHomAdj adjY E) _ h.1).symm h

end FourierMukai.RelativelyQuasiPerfect
