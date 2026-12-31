/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/WeilCohomology/ChernClasses/SplittingPrinciple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.SheavesOfModules.InvertibleRankOneIff.Basic
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.ChowHomologyAndChernClasses.PicardClass
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionEuler.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundleQuotients.Basic
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexSyntomicDescent

/-!
# Finite locally free modules of rank zero

A finite locally free module of rank zero on a scheme is zero.

## Main results

* `DCAG.WeilCohomology.isZero_of_isFiniteLocallyFreeOfRank_zero`: a finite locally free module of
  rank zero is a zero object.

## References

* [Stacks Project, Tag 01C6](https://stacks.math.columbia.edu/tag/01C6)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.WeilCohomology

/-- A finite locally free module of rank zero on a scheme is a zero object. -/
theorem isZero_of_isFiniteLocallyFreeOfRank_zero {X : Scheme.{u}} (M : X.Modules)
    (hM : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} M 0) : IsZero M := by
  obtain ⟨q, hq, hrank⟩ := hM.exists_isFiniteLocallyFreeOfRankData
  have hlocal (i : q.I) : IsZero (M.over (q.X i)) := by
    have : IsEmpty (q.generators i).I := ⟨fun j ↦ Fin.elim0 ((hrank i).some j)⟩
    have (N : SheafOfModules (X.ringCatSheaf.over (q.X i))) :
        Unique (SheafOfModules.free (R := X.ringCatSheaf.over (q.X i)) (q.generators i).I ⟶ N) :=
      Equiv.unique N.freeHomEquiv
    have : IsIso (q.generators i).π := hq.isIso i
    exact IsZero.of_iso (IsInitial.isZero (IsInitial.ofUnique _)) (asIso (q.generators i).π).symm
  have hcover : (⨆ i, q.X i) = ⊤ := (Opens.coversTop_iff _ _).1 q.coversTop
  apply (IsZero.iff_id_eq_zero M).2
  ext U s
  refine TopCat.Sheaf.eq_of_locally_eq' ((SheafOfModules.toSheaf X.ringCatSheaf).obj M)
    (fun i ↦ U ⊓ q.X i) U (fun i ↦ homOfLE inf_le_left)
    (by rw [← inf_iSup_eq, hcover, inf_top_eq]) _ _ fun i ↦ ?_
  have : Subsingleton Γ(M, U ⊓ q.X i) := ModuleCat.subsingleton_of_isZero
    (((PresheafOfModules.evaluation (X.ringCatSheaf.over (q.X i)).obj
      (Opposite.op (Over.mk (homOfLE (inf_le_right : U ⊓ q.X i ≤ q.X i))))).map_isZero
        ((SheafOfModules.forget (X.ringCatSheaf.over (q.X i))).map_isZero (hlocal i))))
  exact Subsingleton.elim (α := Γ(M, U ⊓ q.X i)) _ _

/-- **A short exact sequence of sheaves of modules stays short exact after flat pullback.** -/
theorem shortExact_map_pullback {X Y : Scheme.{u}} (f : X ⟶ Y) [Flat f]
    (s : ShortComplex Y.Modules) (hs : s.ShortExact) :
    (s.map (Scheme.Modules.pullback f)).ShortExact :=
  @ShortComplex.ShortExact.map_of_exact _ _ _ _ _ _ _ hs (Scheme.Modules.pullback f)
    inferInstance (AlgebraicGeometry.preservesFiniteLimits_modulesPullback_of_flat f) inferInstance

end DCAG.WeilCohomology

end
