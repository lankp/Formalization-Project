/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/PseudoCoherentAndFiniteTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.AffineCrossing
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BoundedLocalApproximation
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.LocalPerfectness
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DirectSummands
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Locality
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Pushforward
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.Triangles
public import Preliminaries.MoreOnAlgebra.PseudoCoherentRelative.TildeConverse

/-!
# Perfect objects are the pseudo-coherent objects of locally finite Tor dimension

## Main results

* `DCAG.Cohomology.TorAmplitude.isPseudoCoherent_and_locallyHasFiniteTorDimension_of_isPerfect`: a
  perfect object of `D(O_X)` is pseudo-coherent and has locally finite Tor dimension.
* `DCAG.Cohomology.TorAmplitude.isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension`: the
  converse.
* `DCAG.Cohomology.TorAmplitude.isPerfect_iff_isPseudoCoherent_and_locallyHasFiniteTorDimension`:
  the equivalence.
* `DCAG.Cohomology.TorAmplitude.isPerfect_of_biprod`: the summands of a perfect biproduct are
  perfect.

## References

* [Stacks Project, Tag 08CQ](https://stacks.math.columbia.edu/tag/08CQ)
* [Stacks Project, Tag 08CS](https://stacks.math.columbia.edu/tag/08CS)
* [Stacks Project, Tag 08CP](https://stacks.math.columbia.edu/tag/08CP)
* [Stacks Project, Tag 08CE](https://stacks.math.columbia.edu/tag/08CE)
* [Stacks Project, Tag 08CK](https://stacks.math.columbia.edu/tag/08CK)
* [Stacks Project, Tag 08CI](https://stacks.math.columbia.edu/tag/08CI)
* [Stacks Project, Tag 08CC](https://stacks.math.columbia.edu/tag/08CC)
* [Stacks Project, Tag 08C4](https://stacks.math.columbia.edu/tag/08C4)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open StrictlyPerfect

namespace DCAG.Cohomology.TorAmplitude

universe u d d'

/-- A strictly perfect complex is zero outside a bounded interval of degrees. -/
theorem exists_bounds_of_isStrictlyPerfect {X : RingedSpace.{u, u}}
    (P : CochainComplex (OXMod.{u} X) ℤ) (hP : IsStrictlyPerfect P) :
    ∃ a b : ℤ, a ≤ b ∧ ∀ i : ℤ, i ∉ Set.Icc a b → IsZero (P.X i) := by
  classical
  have hs : {i : ℤ | ¬ IsZero (P.X i)}.Finite := hP.bounded
  by_cases hne : {i : ℤ | ¬ IsZero (P.X i)}.Nonempty
  · obtain ⟨a, ha⟩ := hs.bddBelow
    obtain ⟨b, hb⟩ := hs.bddAbove
    refine ⟨min a b, max a b, min_le_max, ?_⟩
    intro i hi
    by_contra hzero
    exact hi ⟨(min_le_left _ _).trans (ha hzero), (hb hzero).trans (le_max_right _ _)⟩
  · refine ⟨0, 0, le_rfl, ?_⟩
    intro i _
    by_contra hzero
    exact hne ⟨i, hzero⟩

section Forward

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u} X)]
variable [∀ U : Opens X.carrier,
  HasDerivedCategory.{d'} (OXMod.{u} (X.restrict U.isOpenEmbedding))]

attribute [local instance] AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits

omit [∀ U : Opens X.carrier,
  HasDerivedCategory.{d'} (OXMod.{u} (X.restrict U.isOpenEmbedding))] in
/-- A perfect object of `D(O_X)` is pseudo-coherent. See also [SGA 6, Expose I, 5.8.1]. -/
theorem isPseudoCoherent_of_isPerfect (E : DerivedCategory (OXMod.{u} X))
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect E) :
    AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := X) E :=
  AlgebraicGeometry.RingedSpace.IsPerfect.isPseudoCoherent hE

/-- A perfect object of `D(O_X)` has locally finite Tor dimension. See also
[SGA 6, Expose I, 5.8.1 and 8.5]. -/
theorem locallyHasFiniteTorDimension_of_isPerfect (E : DerivedCategory (OXMod.{u} X))
    (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect E) :
    LocallyHasFiniteTorDimension X E := by
  obtain ⟨Fc, hFc, ⟨eE⟩⟩ := hE
  obtain ⟨I, U, hsup, hmod⟩ := hFc
  refine ⟨I, U, hsup, fun i ↦ ?_⟩
  obtain ⟨P, hP, f, hf⟩ := hmod i
  obtain ⟨a, b, -, hz⟩ := exists_bounds_of_isStrictlyPerfect P hP
  have hqi : IsIso (DerivedCategory.Q.map f) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ f).2 hf
  have eU := (@asIso _ _ _ _ (DerivedCategory.Q.map f) hqi) ≪≫
    ((RingedSpace.restrictModules X (U
      i)).mapDerivedCategoryFactors.app Fc).symm ≪≫
    (RingedSpace.restrictModules X (U
      i)).mapDerivedCategory.mapIso eE
  exact ⟨a, b, DCAG.Cohomology.TorAmplitude.hasTorAmplitude_of_flat_representative _ a b P
    (fun j ↦
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.isFlat_of_isDirectSummandOfFiniteFree _
        (hP.directSummand j)) hz eU⟩

/-- A perfect object of `D(O_X)` is pseudo-coherent and has locally finite Tor dimension. -/
@[stacks 08CQ "(1) implies (2)"]
theorem isPseudoCoherent_and_locallyHasFiniteTorDimension_of_isPerfect
    (E : DerivedCategory (OXMod.{u} X)) (hE : DCAG.Cohomology.PerfectComplexes.IsPerfect E) :
    AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := X) E ∧
      LocallyHasFiniteTorDimension X E :=
  ⟨isPseudoCoherent_of_isPerfect E hE, locallyHasFiniteTorDimension_of_isPerfect E hE⟩

end Forward

section Converse

open DCAG.Cohomology.PerfectFromTorAmplitude

variable {X : RingedSpace.{u, u}} [HasDerivedCategory.{d} (OXMod.{u} X)]

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteLimits
  AlgebraicGeometry.RingedSpace.restrictModules_preservesFiniteColimits

/-- A pseudo-coherent object of `D(O_X)` of locally finite Tor dimension is perfect. -/
@[stacks 08CQ "(2) implies (1)"]
theorem isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension
    (E : DerivedCategory (OXMod.{u} X))
    (hpc : AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := X) E)
    (htor : LocallyHasFiniteTorDimension X E) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect E := by
  obtain ⟨I, U, hsup, hfin⟩ := htor
  refine DCAG.Cohomology.PerfectComplexTriangles.isPerfect_of_local_isPerfect E fun x ↦ ?_
  obtain ⟨i, hxi⟩ : ∃ i : I, x ∈ U i := by
    refine Opens.mem_iSup.1 ?_
    rw [hsup]
    trivial
  obtain ⟨a, b, hamp⟩ := hfin i
  refine ⟨U i, hxi, ?_⟩
  have hampU : HasTorAmplitude (X.restrict (U i).isOpenEmbedding)
      ((RingedSpace.restrictModules.{u} X
        (U i)).mapDerivedCategory.obj E) (min a b) (max a b) := fun F j hj ↦
    hamp F j fun hmem ↦ hj ⟨(min_le_left a b).trans hmem.1,
      hmem.2.trans (le_max_right a b)⟩
  refine isPerfect_of_hasTorAmplitude_of_isPseudoCoherentFrom
    (X := X.restrict (U i).isOpenEmbedding) _ (min a b) (max a b) min_le_max hampU ?_
  refine AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_derivedRestrictModules E
    (min a b - 1) ?_ (U i)
  exact (AlgebraicGeometry.RingedSpace.isPseudoCoherent_iff_forall E).1
    hpc (min a b - 1)

/-- An object of `D(O_X)` is perfect if and only if it is pseudo-coherent and has locally finite Tor
dimension. See also [SGA 6, Expose I, 5.8.1 and 8.5]. -/
theorem isPerfect_iff_isPseudoCoherent_and_locallyHasFiniteTorDimension
    (E : DerivedCategory (OXMod.{u} X)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect E ↔
      AlgebraicGeometry.RingedSpace.IsPseudoCoherent (X := X) E ∧
        LocallyHasFiniteTorDimension X E :=
  ⟨isPseudoCoherent_and_locallyHasFiniteTorDimension_of_isPerfect E,
    fun h ↦ isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension E h.1 h.2⟩

/-- If a biproduct in `D(O_X)` is perfect, then so are both summands. -/
@[stacks 08CS]
theorem isPerfect_of_biprod (K L : DerivedCategory (OXMod.{u} X))
    (h : DCAG.Cohomology.PerfectComplexes.IsPerfect (K ⊞ L)) :
    DCAG.Cohomology.PerfectComplexes.IsPerfect K ∧
      DCAG.Cohomology.PerfectComplexes.IsPerfect L := by
  obtain ⟨hpc, htor⟩ := isPseudoCoherent_and_locallyHasFiniteTorDimension_of_isPerfect (K ⊞ L) h
  obtain ⟨hpcK, hpcL⟩ := AlgebraicGeometry.RingedSpace.isPseudoCoherent_of_biprod K L hpc
  obtain ⟨htorK, htorL⟩ := locallyHasFiniteTorDimension_of_biprod K L htor
  exact ⟨isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension K
      hpcK htorK,
    isPerfect_of_isPseudoCoherent_of_locallyHasFiniteTorDimension L
      hpcL htorL⟩

end Converse

end DCAG.Cohomology.TorAmplitude

end
