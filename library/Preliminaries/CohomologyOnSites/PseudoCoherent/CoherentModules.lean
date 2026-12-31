/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/PseudoCoherent/CoherentModules.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; shorter proofs; docstrings.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.CohomologyOnSites.Slice.Sheafification
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeOnASlice
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Coherence
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullback
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPullbackUnit
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposPushforwardComp
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjunction
public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
public import Preliminaries.SitesAndSheaves.WeaklyContractible

/-!
# Coherent modules are pseudo-coherent

Let `(C, O)` be a ringed site whose structure sheaf is coherent. A coherent `O`-module, placed in
the degree `0`, is a pseudo-coherent object of `D(O)`. Locally it is a quotient of a finite free
module, and the kernel is again coherent.

## Main results

* `AlgebraicGeometry.RingedSite.isPseudoCoherentFrom_singleFunctor_zero_of_isCoherentOnSite`

## References

* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.SheafOfModules.Tensor (ringSheaf)
open DerivedCategory (singleFunctor)

universe u v w

namespace AlgebraicGeometry.RingedSite

attribute [local instance] iterHasSheafify iterWEq
  iterHasSheafifyAll iterWEqAll ovFunctorLimits ovFunctorColimits HasDerivedCategory.standard

/-- The free module on a finite set, placed in the degree `0`, is `m`-pseudo-coherent for every `m`.
-/
theorem isPseudoCoherentFrom_singleFunctor_zero_free (X : RingedSite.{u, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}] (I : Type w) [Finite I]
    (m : ℤ) : X.IsPseudoCoherentFrom ((singleFunctor _ 0).obj (SheafOfModules.free I)) m :=
  X.isPseudoCoherentFrom_of_iso m
    (X.isPseudoCoherentFrom_Q_of_isStrictlyPerfect _ (isStrictlyPerfect_single (.free I) 0) m)
    ((DerivedCategory.singleFunctorIsoCompQ _ 0).app _)

/-- Let `O` be coherent. A coherent `O`-module, placed in the degree `0`, is `m`-pseudo-coherent for
every integer `m`. -/
theorem isPseudoCoherentFrom_singleFunctor_zero_of_isCoherentOnSite (X : RingedSite.{max u v, v, w})
    [HasSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [∀ U : X.C, HasSheafify (X.J.over U) AddCommGrpCat.{w}]
    [∀ U : X.C, (X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{w}]
    (hO : SheafOfModules.IsCoherentOnSite (SheafOfModules.unit (ringSheaf X.O)))
    (M : SheafOfModules.{w} (ringSheaf X.O)) (hM : SheafOfModules.IsCoherentOnSite M) (m : ℤ) :
    X.IsPseudoCoherentFrom ((singleFunctor _ 0).obj M) m := by
  suffices H : ∀ k : ℕ, X.IsPseudoCoherentFrom ((singleFunctor _ 0).obj M) (1 - k) from
    X.isPseudoCoherentFrom_mono _ (H (1 - m).toNat) (by lia)
  intro k
  induction k generalizing X with
  | zero => simpa using X.isPseudoCoherentFrom_of_isLE ((singleFunctor _ 0).obj M) 0
  | succ k ih =>
    obtain ⟨I, Y, hY, hσ⟩ :=
      (DCAG.SheafOfModules.isFiniteType_iff_exists_cover_finite_generators M).1
        (SheafOfModules.isFiniteType_of_presheaf_isFiniteType M hM.isFiniteType)
    refine X.isPseudoCoherentFrom_of_coversTop _ _ hY fun i ↦ ?_
    obtain ⟨σ, hσ⟩ := hσ i
    have := hσ.finite
    have hO : SheafOfModules.IsCoherentOnSite (SheafOfModules.unit (ringSheaf (X.over (Y i)).O)) :=
      DCAG.SheafOfModules.isCoherentOnSite_over _ hO (Y i)
    have hF : SheafOfModules.IsCoherentOnSite
        (SheafOfModules.free (R := ringSheaf (X.over (Y i)).O) σ.I) :=
      DCAG.SheafOfModules.isCoherentOnSite_sigma _ fun _ ↦ hO
    have hM : SheafOfModules.IsCoherentOnSite (M.over (Y i)) :=
      DCAG.SheafOfModules.isCoherentOnSite_over M hM (Y i)
    have hK : SheafOfModules.IsCoherentOnSite (kernel σ.π) :=
      DCAG.SheafOfModules.isCoherentOnSite_kernel hF hM σ.π
    have hS : (ShortComplex.kernelSequence σ.π).ShortExact :=
      { exact := ShortComplex.kernelSequence_exact σ.π, mono_f := inferInstance, epi_g := σ.epi }
    have h := (X.over (Y i)).isPseudoCoherentFrom_of_distinguished_one (1 - ((k + 1 : ℕ) : ℤ)) _
      hS.singleTriangle_distinguished
      ((show 1 - (k : ℤ) = 1 - ((k + 1 : ℕ) : ℤ) + 1 by lia) ▸ ih (X.over (Y i)) hO (kernel σ.π) hK)
      ((X.over (Y i)).isPseudoCoherentFrom_singleFunctor_zero_free σ.I _)
    exact (X.over (Y i)).isPseudoCoherentFrom_of_iso _ h (((SheafOfModules.overFunctor.{w}
      (ringSheaf X.O) (Y i)).mapDerivedCategorySingleFunctor 0).app M)

end AlgebraicGeometry.RingedSite

end
