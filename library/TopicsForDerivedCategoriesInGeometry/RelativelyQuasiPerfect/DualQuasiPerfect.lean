/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.CompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.Coherence
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectnessCoincide
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.EndUnit
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.SphericalFibre
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Characterization
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.FlatDescent
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Adjoint

/-!
# The dual of a relatively quasi-perfect complex, for the internal Hom of `D_qc`

For `f : Y ⟶ X` a morphism of quasi-compact quasi-separated algebraic spaces and `E ∈ D_qc(Y)`
`f`-quasi-perfect and pseudo-coherent, `𝐑𝓗om(E, f^×P)` is `f`-quasi-perfect for every
`P ∈ Perf(X)` ([GL26, Lemma 5.10]).

## Main results

* `isQuasiPerfect_qcHom_upperTimes`: the theorem.  The form for the derived sheaf Hom `R𝓗om` is
  `isQuasiPerfect_sheafHomObj_upperTimes_of_perf` (`DualRelativelyPerfect.lean`); here `𝐑𝓗om` agrees
  with `R𝓗om`, as `E` is pseudo-coherent and `f^×P` bounded below ([GL26, Lemma 2.11]).

## Implementation notes

An example is `DCAG.Examples.isQuasiPerfect_sheafHomObj_upperTimes_of_perf_nonVacuity`
(`f = 𝟙` on an affine space).

## References

* [GL26, Lemmas 2.11 and 5.10]

## Tags

quasi-perfect, upper cross functor, internal Hom, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.RelativelyQuasiPerfect

open ZeroObject DCAG.AlgebraicSpace DCAG.Duality DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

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
theorem isQuasiPerfect_qcHom_upperTimes
    {Y X : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    {Q : D B S hS Y ⥤ (AlgebraicSpace.Dqc Y).FullSubcategory}
    (adjY : (AlgebraicSpace.Dqc Y).ι ⊣ Q) {E : (AlgebraicSpace.Dqc Y).FullSubcategory}
    (hE : IsQuasiPerfect f E.obj) (hpc : AlgebraicSpace.IsPseudoCoherent Y E.obj)
    (P : (AlgebraicSpace.Dqc X).FullSubcategory) (hP : AlgebraicSpace.Perf X P.obj) :
    IsQuasiPerfect f ((AlgebraicSpace.Dqc Y).ι.obj
      ((qcHom adjY E).obj ((upperTimes f hf).obj P))) := by
  have h := isQuasiPerfect_sheafHomObj_upperTimes_of_perf f hf hXqc hE hpc P hP
  exact isQuasiPerfect_of_iso
    (qcHomIsoSheafHomObj adjY E (tensorQcRightQcHomAdj adjY E) _ h.dqc).symm h

end DCAG.RelativelyQuasiPerfect
