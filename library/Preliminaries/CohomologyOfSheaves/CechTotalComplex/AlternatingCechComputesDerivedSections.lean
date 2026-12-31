/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechTotalComplex/
AlternatingCechComputesDerivedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedLimit.KInjectiveTowerQuasiIso
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AlternatingBoundedComparison
public import Preliminaries.CohomologyOfSheaves.CechTotalComplex.AlternatingLimitComparison

/-!
# The alternating Čech complex computes derived global sections

Let `(X, O_X)` be a ringed space, `U` a finite open cover of `X`, `F` a complex of `O_X`-modules and
`B` a basis of `X` that contains the finite intersections of members of `U`. If `H^p(W, F^q)`,
`H^p(W, Coker(F^{q-1} → F^q))` and `H^p(W, H^q(F))` are zero for `W ∈ B` and `p > 0`, then the
comparison `Tot(Č_alt(U, F)) ⟶ RΓ(X, F)` is an isomorphism in `D(Ab)`.

## Main results

* `DCAG.Cech.isIso_alternatingCechToDerivedComparison_of_acyclicBasis`: this statement,
  [Stacks, Tag 08C2].

## References

* [Stacks Project, Tag 08C2](https://stacks.math.columbia.edu/tag/08C2)
* [Stacks Project, Tag 08C1](https://stacks.math.columbia.edu/tag/08C1)
* [Stacks Project, Tag 071A](https://stacks.math.columbia.edu/tag/071A)
* [Stacks Project, Tag 071B](https://stacks.math.columbia.edu/tag/071B)
* [Stacks Project, Tag 01ET](https://stacks.math.columbia.edu/tag/01ET)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits ComplexShape Opposite TopologicalSpace

universe u

namespace DCAG.Cech

noncomputable section

variable (X : TopCat.{u})

attribute [local instance] additive_sheafOfModulesEvaluation

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat]

attribute [local instance] HasDerivedCategory.standard

variable (R : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- Let `(X, O_X)` be a ringed space, `U` a finite open cover of `X` and `F` a complex of
`O_X`-modules. Let `B` be a basis of `X` that contains every finite intersection of members of `U`,
such that `H^p(W, F^q)`, `H^p(W, Coker(F^{q-1} → F^q))` and `H^p(W, H^q(F))` are zero for every
`W ∈ B` and `p > 0`. Then the comparison `Tot(Č_alt(U, F)) ⟶ RΓ(X, F)` is an isomorphism in
`D(Ab)`. -/
@[stacks 08C2]
theorem isIso_alternatingCechToDerivedComparison_of_acyclicBasis
    {I : Type u} [Finite I] (U : I → Opens X) (hU : (⊤ : Opens X) = iSup U)
    (F : CochainComplex (SheafOfModules.{u} R) ℤ)
    (B : Set (Opens X)) (hB : Opens.IsBasis B)
    (h_inter : ∀ (p : ℕ) (s : Fin (p + 1) → I), (⨅ k, U (s k)) ∈ B)
    (h_terms : ∀ W ∈ B, ∀ (q : ℤ) (p : ℕ), 0 < p →
      IsZero (((SheafOfModules.evaluation R (op W)).rightDerived p).obj (F.X q)))
    (h_cokernels : ∀ W ∈ B, ∀ (q : ℤ) (p : ℕ), 0 < p →
      IsZero (((SheafOfModules.evaluation R (op W)).rightDerived p).obj
        (cokernel (F.d (q - 1) q))))
    (h_homology : ∀ W ∈ B, ∀ (q : ℤ) (p : ℕ), 0 < p →
      IsZero (((SheafOfModules.evaluation R (op W)).rightDerived p).obj (F.homology q))) :
    IsIso ((alternatingCechToDerivedComparison X R U hU).app F) := by
  obtain ⟨C⟩ := DCAG.KInjective.nonempty_candidateKInjectiveResolution R F
  exact isIso_alternatingCechToDerivedComparison_of_stages X R U hU F B hB h_homology C
    fun n ↦ quasiIso_alternatingCechTotalMap_candidateStage X R U hU F C B h_inter
      h_terms h_cokernels n

end

end DCAG.Cech

end
