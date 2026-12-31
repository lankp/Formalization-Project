/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/BoundedBelowCompact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.CanonicalTruncation
public import Preliminaries.CohomologyOfSheaves.PushforwardOXMod
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.CorrespondingOpens
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatCokernel
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.ModulesOnSites.Sheaf.FlatTwoOutOfThree
public import Preliminaries.MoreOnAlgebra.HomotopyCategoryFiveLemma
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.ExtensionByZero.Flat
public import Preliminaries.SheavesOfModules.TensorExactness
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentFrom.Affine
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectBoundedBelow

/-!
# Local boundedness below becomes global on a quasi-compact space

An object `E` of `D(𝒪_X)` on a ringed space `X` is locally bounded below if every point has an open
neighbourhood `U` and an integer `N` with `H^i(E)|_U = 0` for all `i < N`. On a quasi-compact space
such an object is bounded below. In particular, on a quasi-compact scheme over `S` an `S`-perfect
object is bounded below: a pseudo-coherent object that locally has finite Tor dimension over
`f⁻¹𝒪_S` (`AlgebraicGeometry.Scheme.Hom.IsPerfectRelativeTo`, [Stacks, Tag 0DI0]).

## Main results

* `AlgebraicGeometry.RingedSpace.exists_isGE_of_isLocallyBoundedBelow`: on a quasi-compact ringed
  space a locally bounded below object of `D(𝒪_X)` is bounded below.
* `AlgebraicGeometry.exists_isGE_of_isPerfectRelativeTo`: an `S`-perfect object of `D(𝒪_X)` is
  bounded below when `X` is quasi-compact.

## References

* [Stacks, Tag 0GEH](https://stacks.math.columbia.edu/tag/0GEH)
* [Stacks, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace StrictlyPerfect

universe d d' u

namespace AlgebraicGeometry

namespace RingedSpace

/-- On a quasi-compact ringed space a locally bounded below object of `D(𝒪_X)` is bounded below. -/
public theorem exists_isGE_of_isLocallyBoundedBelow (X : RingedSpace.{u, u})
    [HasDerivedCategory.{d} (OXMod.{u, u} X)] [CompactSpace X.carrier]
    (E : DerivedCategory (OXMod.{u, u} X)) (hE : IsLocallyBoundedBelow X E) :
    ∃ N : ℤ, E.IsGE N := by
  classical
  choose U hxU N hN using hE
  obtain ⟨t, ht⟩ := (isCompact_univ (X := X.carrier)).elim_finite_subcover
    (fun x : X.carrier ↦ (U x : Set X.carrier)) (fun x ↦ (U x).isOpen)
    fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩
  refine ⟨if h : t.Nonempty then t.inf' h N else 0, (DerivedCategory.isGE_iff E _).2 ?_⟩
  have hle : ∀ x ∈ t, (if h : t.Nonempty then t.inf' h N else 0) ≤ N x := by
    intro x hx
    rw [dite_eq_left ⟨x, hx⟩]
    exact Finset.inf'_le _ hx
  intro i hi
  refine isZero_of_restrictModules X _ (fun x : {x // x ∈ t} ↦ U x.1) (fun x ↦ ?_) fun x ↦ ?_
  · obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
    exact ⟨⟨y, hy⟩, hxy⟩
  · exact hN x.1 i (lt_of_lt_of_le hi (hle x.1 x.2))

end RingedSpace

/-- An `S`-perfect object ([Stacks, Tag 0DI0]) on a quasi-compact scheme is bounded below. The
hypothesis `hD` says that Tor dimension over `f⁻¹𝒪_S` is taken for the derived tensor product of
sheaves of modules. -/
public theorem exists_isGE_of_isPerfectRelativeTo {X S : Scheme.{u}} (f : X ⟶ S)
    [Flat f] [LocallyOfFinitePresentation f] [CompactSpace X]
    [HasDerivedCategory.{d} (OXMod.{u, u} X.toRingedSpace)]
    [HasDerivedCategory.{d'} (OXMod.{u, u} (RingedSpace.inverseImage S.toRingedSpace f.base))]
    [∀ U : Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      HasDerivedCategory.{d'}
        (OXMod.{u, u} ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict
          U.isOpenEmbedding))]
    (D : ∀ U : Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      RingedSpace.CertifiedDerivedSheafTensoring.{d', u}
        ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding))
    (hD : ∀ U : Opens (RingedSpace.inverseImage S.toRingedSpace f.base).carrier,
      (D U).tensor = DCAG.SheafOfModules.Tensor.sheafTensor
        ((RingedSpace.inverseImage S.toRingedSpace f.base).restrict U.isOpenEmbedding).sheaf)
    (E : DerivedCategory (OXMod.{u, u} X.toRingedSpace))
    (hE : f.IsPerfectRelativeTo D E) :
    ∃ N : ℤ, E.IsGE N :=
  RingedSpace.exists_isGE_of_isLocallyBoundedBelow X.toRingedSpace E
    (isLocallyBoundedBelow_of_isPerfectRelativeTo f D hD E hE)

end AlgebraicGeometry
