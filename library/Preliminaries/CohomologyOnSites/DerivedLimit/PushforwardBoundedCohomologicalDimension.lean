/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLimit/
PushforwardBoundedCohomologicalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationConvergenceWeakSerre
public import Preliminaries.CohomologyOnSites.DerivedLimit.LocallyBijectiveHomology
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedCohomologicalDimensionPlus
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.MilnorTriangleShortExact
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.Injectives.DerivedCategory.DerivedLimit
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorPlusResolution
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.CohomologyOnSites.DerivedPullback.BoundedAbovePreservation
public import Preliminaries.CohomologyOnSites.DerivedLimit.TruncationTowerConvergence
public import Preliminaries.CohomologyOfSheaves.CechOfPresheavesOfModules.TermFunctorExactness
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.KFlatResolvingDatum
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import Preliminaries.CohomologyOnSites.DerivedPushforward.AdjunctionForRingedTopoi
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.DerivedCategories.DerivedCategory.TriangleApproximation
public import Preliminaries.DerivedCategories.DerivedCategory.TruncationTower
import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.BoundedAmplitude

/-!
# Direct images of bounded cohomological dimension and truncations

Let `f` be a morphism of ringed topoi, given by a morphism of sites, and `A` a class of `O`-modules
with `R^p f_* F = 0` for `p > N` and `F` in `A`.  Let `K` be an object of `D(O)` with cohomology in
`A`.

## Main results

* `DCAG.Cohomology.OlssonLaszlo.isIso_homology_derivedPushforward_truncGETower_succ`: the map
  `H^j(Rf_* τ_{≥ -k-1} K) ⟶ H^j(Rf_* τ_{≥ -k} K)` is an isomorphism for `j ≥ N - k`.
* `DCAG.Cohomology.OlssonLaszlo.truncGETower_obj_mem_plus`: the truncations of an object with
  cohomology in a weak Serre subcategory are bounded below with cohomology in this subcategory.

## Implementation notes

`R^p f_* F` is the cohomology sheaf `H^p(Rf_* F)` of the unbounded derived direct image.

## References

* [Stacks Project, Tag 0D6U](https://stacks.math.columbia.edu/tag/0D6U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry
open DCAG.Cohomology.DerivedPullbackPushforwardAdjunction

namespace DCAG.Cohomology.OlssonLaszlo

universe w

attribute [local instance] HasDerivedCategory.standard

/-- Let `P` be a weak Serre subcategory and `K` an object of the derived category with cohomology in
`P`.  Then `τ_{≥ -n} K` is bounded below with cohomology in `P`. -/
theorem truncGETower_obj_mem_plus
    {C : Type*} [Category C] [Abelian C] [HasDerivedCategory C]
    (P : ObjectProperty C) [P.IsWeakSerreClass]
    (K : DerivedCategory C) (hK : DerivedCategoryB.derivedCategoryB P K)
    (n : ℕ) :
    DerivedCategoryB.derivedCategoryBPlus P
      ((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj K) := by
  have hz (i : ℤ) (hi : i < -(n : ℤ)) : IsZero ((DerivedCategory.homologyFunctor C i).obj
      ((DerivedCategory.TStructure.t.truncGE (-(n : ℤ))).obj K)) :=
    DerivedCategory.isZero_of_isGE _ (-(n : ℤ)) i hi
  refine ⟨⟨-(n : ℤ), hz⟩, fun i ↦ ?_⟩
  rcases lt_or_ge i (-(n : ℤ)) with hi | hi
  · exact P.prop_of_isZero (hz i hi)
  · have := DerivedCategory.isIso_homologyMap_truncGEπ_app (-(n : ℤ)) i hi K
    exact P.prop_of_iso (asIso ((DerivedCategory.homologyFunctor C i).map
      ((DerivedCategory.TStructure.t.truncGEπ (-(n : ℤ))).app K))) (hK i)

variable {X Y : RingedTopos.{w, w, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [HasSheafify X.J AddCommGrpCat.{w}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasSheafify Y.J AddCommGrpCat.{w}]
  [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]

omit [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- Let `A` be a class of `O`-modules with `R^p f_* F = 0` for `p > N` and `F` in `A`, and `K` an
object of `D(O)` with cohomology in `A`.  Then `H^j(Rf_* τ_{≥ -k-1} K) ⟶ H^j(Rf_* τ_{≥ -k} K)` is an
isomorphism for `j ≥ N - k`. -/
theorem isIso_homology_derivedPushforward_truncGETower_succ (f : RingedToposSiteHom X Y)
    (A : ObjectProperty (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) (N : ℤ)
    (hvanishImage : ∀ (p : ℕ), N < (p : ℤ) →
      ∀ F : SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O), A F →
        IsZero ((DerivedCategory.homologyFunctor
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) (p : ℤ)).obj
          ((derivedPushforward f).obj
            ((DerivedCategory.singleFunctor
              (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) 0).obj F))))
    (K : DerivedCategory (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)))
    (hK : DerivedCategoryB.derivedCategoryB A K) (k : ℕ) (j : ℤ)
    (hj : N - (k : ℤ) ≤ j) :
    IsIso ((DerivedCategory.homologyFunctor
      (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O)) j).map
      ((derivedPushforward f).map
        ((DCAG.DerivedLimit.truncGETower
          (SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) K).map
          (homOfLE (Nat.le_succ k)).op))) := by
  have := SheafOfModules.isGrothendieckAbelianU (DCAG.SheafOfModules.Tensor.ringSheaf X.O)
  refine DCAG.DerivedFunctor.isIso_homologyMap_totalRightDerived_truncGETower_succ
    f.pushforwardTopos N K (fun q p hp ↦ ?_) j k hj
  exact (hvanishImage p hp _ (hK q)).of_iso
    (DCAG.DerivedFunctor.homologyTotalRightDerivedSingleIso f.pushforwardTopos
      (derivedPushforward f) (derivedPushforwardUnit f)
      (DCAG.Injectives.exists_quasiIso_isKInjective_of_isGrothendieckAbelian _) _ p).symm

end DCAG.Cohomology.OlssonLaszlo
