/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/LocallyFiniteCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.Coherence
public import Mathlib.RingTheory.Flat.LocallyFree
public import Preliminaries.CohomologyOfSheaves.Perfect.PseudoCoherentComplex.RestrictHomology
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.Sheaf.CoherentSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardExact
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeOpenImmersion
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RankDecomposition
public import Preliminaries.SheavesOfModules.SheafRankOne.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.Modules.CoherentLocal
public import SchemeTheory.Descent.FlatBaseChange.Descent
public import SchemeTheory.Descent.ModuleFiniteness.FiniteType
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
import Preliminaries.Tags.StacksAttribute

/-!
# The cohomology of a perfect complex

The cohomology modules of a perfect object on a locally Noetherian scheme are coherent. On any
scheme, only finitely many of them are nonzero near a given point.

## Main results

* `DCAG.AlgebraicGeometry.PerfectCohomology.isCoherent_homology`
* `DCAG.AlgebraicGeometry.PerfectCohomology.locally_finite_homology`

## References

* [Stacks Project, Tag 0FEP](https://stacks.math.columbia.edu/tag/0FEP)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SheafOfModules

universe u d

namespace DCAG.AlgebraicGeometry.PerfectCohomology

/-! ### Coherence of the cohomology over a member of the covering -/

/-- Let `E` represent `K`, and let `E|_U` be quasi-isomorphic to a strictly perfect complex. Then
the restrictions to `U` of the cohomology modules of `K` are coherent. -/
theorem isCoherent_restrict_of_strictModel (X : Scheme.{u}) [IsLocallyNoetherian X]
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)] (U : X.Opens)
    {K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)}
    {E : CochainComplex (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) ℤ}
    (eEK : DerivedCategory.Q.obj E ≅ K)
    {P : CochainComplex
      (StrictlyPerfect.OXMod.{u, u} (X.toRingedSpace.restrict U.isOpenEmbedding)) ℤ}
    (hP : StrictlyPerfect.IsStrictlyPerfect P)
    (q : P ⟶ RingedSpace.restrictComplex E U) (hq : QuasiIso q) (n : ℤ) :
    (Scheme.Modules.restrict
      ((DerivedCategory.homologyFunctor
        (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) n).obj K) U.ι).IsCoherent :=
  CoherenceCriteria.isCoherent_of_isCoherent' <|
    isCoherentStacks_of_iso
      ((AlgebraicGeometry.RingedSpace.restrictModulesIsoRestrictFunctor X U).app _) <|
      isCoherentStacks_of_iso (derivedHomologyRestrictIso X U eEK q hq n)
        (isCoherent_homology_of_isStrictlyPerfect U.toScheme P hP n)

/-! ### Coherence and local finiteness of the cohomology -/

/-- On a locally Noetherian scheme, the cohomology modules of a perfect object are coherent. -/
@[stacks 0FEP "locally_finite_cohomology"]
theorem isCoherent_homology (X : Scheme.{u}) [IsLocallyNoetherian X]
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)]
    (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace))
    (hK : RingedSpace.IsPerfect (X := X.toRingedSpace) K) (n : ℤ) :
    _root_.SheafOfModules.IsCoherent
      ((DerivedCategory.homologyFunctor
        (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) n).obj K) := by
  obtain ⟨E, ⟨I, U, hU, hmodels⟩, ⟨eEK⟩⟩ := hK
  refine AlgebraicGeometry.Modules.isCoherent_of_restrict _ U hU fun i ↦ ?_
  obtain ⟨P, hP, ⟨q, hq⟩⟩ := hmodels i
  exact isCoherent_restrict_of_strictModel X (U i) eEK hP q hq n

/-- Every point has a neighbourhood that meets the support of only finitely many cohomology modules
of a perfect object. -/
@[stacks 0FEP "locally_finite_cohomology"]
theorem locally_finite_homology (X : Scheme.{u})
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)]
    (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace))
    (hK : RingedSpace.IsPerfect (X := X.toRingedSpace) K) (x : X) :
    ∃ U : X.Opens, x ∈ U ∧
      {n : ℤ | ∃ y : X, y ∈ U ∧ y ∈ SheafOfModules.supp
        ((DerivedCategory.homologyFunctor
          (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) n).obj K)}.Finite := by
  classical
  obtain ⟨E, ⟨I, U, hU, hmodels⟩, ⟨eEK⟩⟩ := hK
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hU ▸ Opens.mem_top x)
  obtain ⟨P, hP, ⟨q, hq⟩⟩ := hmodels i
  refine ⟨U i, hxi, hP.bounded.subset ?_⟩
  rintro n ⟨y, hyU, hy⟩
  by_contra hmem
  have hzeroX : IsZero (P.X n) := not_not.mp (by simpa only [Set.mem_ofPred_eq] using hmem)
  have hzeroH : IsZero (P.homology n) := by
    simpa [HomologicalComplex.homology] using
      ShortComplex.isZero_homology_of_isZero_X₂ (P.sc n) hzeroX
  have hzero : IsZero ((RingedSpace.restrictModules X.toRingedSpace (U i)).obj
      ((DerivedCategory.homologyFunctor
        (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) n).obj K)) :=
    hzeroH.of_iso (derivedHomologyRestrictIso X (U i) eEK q hq n).symm
  exact notMem_supp_of_isZero_restrictModules X (U i) _ hzero y hyU hy

end DCAG.AlgebraicGeometry.PerfectCohomology

end
