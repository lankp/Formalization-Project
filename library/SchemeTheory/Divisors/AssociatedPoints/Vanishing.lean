/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/AssociatedPoints/Vanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

import SchemeTheory.Divisors.ZeroSchemeFactorization
import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs
import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
import Preliminaries.ModulesOnSites.Tensor
import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
import Preliminaries.ModulesOnSites.Sheaf.Abelian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Basic
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.KernelGlue

/-!
# Modules without weakly associated points

## Main results

* `AlgebraicGeometry.isZero_iff_weaklyAssociatedPoints_eq_empty`: a quasi-coherent module is zero
  if and only if it has no weakly associated points.

## References

* [Stacks Project, Tag 05AG](https://stacks.math.columbia.edu/tag/05AG)
* [Stacks Project, Tag 05AP](https://stacks.math.columbia.edu/tag/05AP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.FiniteTypeSubmodule (subsingleton_sections_of_isZero)

universe u

namespace AlgebraicGeometry

/-- A sheaf of modules is zero if its stalks are. -/
private lemma isZero_of_forall_subsingleton_stalk {X : Scheme.{u}} (F : X.Modules)
    (h : ∀ x : X, Subsingleton (F.presheaf.stalk x)) : IsZero F := by
  have hsheaf : IsZero (⟨F.presheaf, Scheme.Modules.isSheaf F⟩ : TopCat.Sheaf Ab X) :=
    (TopCat.Sheaf.isZero_iff_stalkFunctor_obj_isZero _).mpr fun x ↦
      have : Subsingleton (F.presheaf.stalk x) := h x
      AddCommGrpCat.isZero_of_subsingleton (F.presheaf.stalk x)
  have hp : IsZero F.presheaf := Functor.map_isZero (TopCat.Sheaf.forget Ab X) hsheaf
  let f := (isZero_zero _).from_ F
  have : IsIso ((Scheme.Modules.toPresheaf X).map f) := isIso_of_source_target_iso_zero _
    hp.isoZero (Functor.map_isZero (Scheme.Modules.toPresheaf X) (isZero_zero _)).isoZero
  have : IsIso f := isIso_of_reflects_iso f (Scheme.Modules.toPresheaf X)
  exact (isZero_zero _).of_iso (asIso f)

/-- Without weakly associated points, a quasi-coherent sheaf of modules has no weakly associated
primes over an affine open. -/
private lemma weaklyAssociatedPrimes_eq_empty {X : Scheme.{u}} (F : X.Modules) [F.IsQuasicoherent]
    (h : DCAG.Divisors.weaklyAssociatedPoints F = ∅) {V : X.Opens} (hV : IsAffineOpen V) :
    weaklyAssociatedPrimes Γ(X, V) Γ(F, V) = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun p hp ↦ ?_
  let y : V := hV.isoSpec.inv ⟨p, hp.isPrime⟩
  have hpy : (hV.primeIdealOf y).asIdeal = p := by
    have hi : hV.isoSpec.hom (hV.isoSpec.inv ⟨p, hp.isPrime⟩) =
        (⟨p, hp.isPrime⟩ : PrimeSpectrum Γ(X, V)) := Scheme.inv_hom_apply hV.isoSpec _
    simpa [IsAffineOpen.primeIdealOf, y] using congrArg (fun q ↦ q.asIdeal) hi
  have hy : y.1 ∈ DCAG.Divisors.weaklyAssociatedPoints F :=
    (isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint F V hV y y.property).mp (hpy ▸ hp)
  simp [h] at hy

/-- A quasi-coherent sheaf of modules is zero if and only if it has no weakly associated points. -/
@[stacks 05AP]
theorem isZero_iff_weaklyAssociatedPoints_eq_empty {X : Scheme.{u}} (F : X.Modules)
    [F.IsQuasicoherent] : IsZero F ↔ DCAG.Divisors.weaklyAssociatedPoints F = ∅ := by
  refine ⟨fun hF ↦ Set.eq_empty_of_forall_notMem fun x hx ↦ ?_,
    fun h ↦ isZero_of_forall_subsingleton_stalk F fun x ↦ subsingleton_of_forall_eq 0 fun z ↦ ?_⟩
  · obtain ⟨_, ⟨U : X.Opens, hU, rfl⟩, hxU, -⟩ :=
      X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    have hempty : weaklyAssociatedPrimes Γ(X, U) Γ(F, U) = ∅ :=
      forall_eq_zero_iff_weaklyAssociatedPrimes_eq_empty.mp fun s ↦
        (subsingleton_sections_of_isZero hF U).elim s 0
    have hp : (hU.primeIdealOf ⟨x, hxU⟩).asIdeal ∈ weaklyAssociatedPrimes Γ(X, U) Γ(F, U) :=
      (isWeaklyAssociatedPrime_iff_isWeaklyAssociatedPoint F U hU x hxU).mpr hx
    simp [hempty] at hp
  · obtain ⟨V, hxV, hV, a, rfl⟩ :=
      TopCat.Presheaf.exists_mem_germ_eq_of_isBasis X.isBasis_affineOpens F.presheaf x z
    rw [forall_eq_zero_iff_weaklyAssociatedPrimes_eq_empty.mpr
      (weaklyAssociatedPrimes_eq_empty F h hV) a, map_zero]

end AlgebraicGeometry
