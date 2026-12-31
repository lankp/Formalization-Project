/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedCategory/CandidateKInjectiveQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
import Preliminaries.DerivedCategories.Shift.ComputesShift
import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Preliminaries.CohomologyOfSheaves.DerivedCategory.CandidateKInjectiveResolution
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
import Preliminaries.CohomologyOfSheaves.MayerVietorisAndLimits.BasisOfOpens
import Preliminaries.CohomologyOnSites.DerivedLimit.KInjectiveTowerQuasiIso
import Preliminaries.Tags.StacksAttribute

/-!
# When the candidate for a K-injective resolution is a resolution

## Main results

* `DCAG.KInjective.CandidateKInjectiveResolution.quasiIso_canonicalMap`: the canonical map
  `F ⟶ lim I_n` is a quasi-isomorphism if the cohomology sheaves of `F` in negative degrees have
  bounded cohomology over the members of a basis of the topology.

## References

* [Stacks Project, Tag 071B](https://stacks.math.columbia.edu/tag/071B)
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.KInjective.CandidateKInjectiveResolution

attribute [local instance] HasDerivedCategory.standard

variable {X : TopCat.{u}} {O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  {F : CochainComplex (SheafOfModules.{u} O) ℤ}

/-- Let `B` be a basis of the topology with `Hᵖ(U, H^q(F)) = 0` for `U ∈ B`, `p > d` and `q < 0`.
Then the canonical map `F ⟶ lim I_n` is a quasi-isomorphism. -/
@[stacks 071B]
theorem quasiIso_canonicalMap (R : CandidateKInjectiveResolution O F) {B : Set (Opens X)}
    (hB : Opens.IsBasis B) (d : ℕ)
    (hvan : ∀ U ∈ B, ∀ p : ℕ, d < p → ∀ q : ℤ, q < 0 →
      IsZero (((SheafOfModules.evaluation.{u} O (Opposite.op U)).rightDerived p).obj
        (F.homology q))) :
    QuasiIso R.canonicalMap := by
  have : (Opens.grothendieckTopology (X : Type u)).WEqualsLocallyBijective AddCommGrpCat.{u} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, u} _
  have : HasSheafify (Opens.grothendieckTopology (X : Type u)) AddCommGrpCat.{u} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, u} _ _
  have hg (n : ℕ) : (Functor.ofOpSequence R.g).map (homOfLE (Nat.le_succ n)).op = R.g n :=
    Functor.ofOpSequence_map_homOfLE_succ R.g n
  refine DCAG.Cohomology.quasiIso_to_limit_of_truncGE_resolutions O F
    (Functor.ofOpSequence R.g) R.f R.quasiIso_f (fun n ↦ by rw [hg n]; exact R.ladder n)
    R.isKInjective_I (fun n i ↦ by rw [hg n]; exact R.splitEpi_g n i)
    R.canonicalMap R.canonicalMap_comp_π B d (fun V ↦ ?_) fun V hV p hp q hq ↦
      (hvan V hV p hp q hq).of_iso
        ((Functor.rightDerived (SheafOfModules.evaluation.{u} O (Opposite.op V)) p).mapIso
          ((DerivedCategory.homologyFunctorFactors _ q).app F))
  obtain ⟨ι, U, f, hU, hUB⟩ := hB.hasEnoughObjects V
  exact ⟨⟨ι, U, f⟩, hU, hUB⟩

end DCAG.KInjective.CandidateKInjectiveResolution

end
