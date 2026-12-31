/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/JacobsonPuncturedSpectrum/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Jacobson
public import Preliminaries.MoreOnAlgebra.ZariskiPair

/-!
# Jacobson complements in Noetherian spectra

## Main results

* `PrimeSpectrum.jacobsonSpace_compl_zeroLocus`: for a Noetherian ring `R` and an ideal `I` in the
  Jacobson radical, `Spec R \ V(I)` is a Jacobson space.
* `PrimeSpectrum.jacobsonSpace_compl_closedPoint`: the punctured spectrum of a Noetherian local ring
* `PrimeSpectrum.jacobsonSpace_compl_zeroLocus_jacobson`: the case of the Jacobson radical

## References

* [Stacks Project, Tag 02IM](https://stacks.math.columbia.edu/tag/02IM)
-/

@[expose] public section

universe u

namespace PrimeSpectrum

/-- For a Noetherian ring `R` and an ideal `I` in the Jacobson radical of `R`, the complement of
`V(I)` in `Spec R` is a Jacobson space. -/
@[ega "IV 10.5.8" "more general"]
theorem jacobsonSpace_compl_zeroLocus
    (R : Type u) [CommRing R] [IsNoetherianRing R]
    (I : Ideal R) (hI : I ≤ Ring.jacobson R) :
    JacobsonSpace ↥((PrimeSpectrum.zeroLocus (I : Set R))ᶜ) := by
  let s : Set (PrimeSpectrum R) := (PrimeSpectrum.zeroLocus (I : Set R))ᶜ
  have hs : IsOpen s := (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
  have hr (f : R) : Set.range (PrimeSpectrum.comap (algebraMap R (Localization.Away f))) =
      PrimeSpectrum.basicOpen f := PrimeSpectrum.localization_away_comap_range _ f
  let map (f : I) : PrimeSpectrum (Localization.Away (f : R)) → s :=
    fun p ↦ ⟨PrimeSpectrum.comap (algebraMap R (Localization.Away (f : R))) p,
      fun h ↦ (PrimeSpectrum.mem_basicOpen _ _).mp ((hr f).subset ⟨p, rfl⟩) (h f.property)⟩
  have he (f : I) : Topology.IsOpenEmbedding (map f) := by
    apply Topology.IsOpenEmbedding.of_comp (map f) hs.isOpenEmbedding_subtypeVal
    exact PrimeSpectrum.localization_away_isOpenEmbedding
      (Localization.Away (f : R)) (f : R)
  let U (f : I) : TopologicalSpace.Opens s :=
    ⟨Set.range (map f), (he f).isOpen_range⟩
  have hcover : TopologicalSpace.IsOpenCover U := by
    apply TopologicalSpace.IsOpenCover.of_sets (fun f ↦ (U f).2)
    ext p
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    obtain ⟨f, hfI, hfp⟩ := Set.not_subset.mp p.2
    obtain ⟨q, hq⟩ := (hr f).superset ((PrimeSpectrum.mem_basicOpen _ _).mpr hfp)
    exact ⟨⟨f, hfI⟩, q, Subtype.ext hq⟩
  apply hcover.jacobsonSpace_iff.mpr
  intro f
  change JacobsonSpace (Set.range (map f))
  have : JacobsonSpace (PrimeSpectrum (Localization.Away (f : R))) :=
    PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mp
    (isJacobsonRing_of_isContainedInJacobson_of_isLocalization_away I
      (by simpa [IsContainedInJacobson, Ideal.jacobson_bot] using hI)
      (f : R) f.property _)
  exact JacobsonSpace.of_isOpenEmbedding
    (he f).toIsEmbedding.toHomeomorph.symm.isOpenEmbedding

/-- The punctured spectrum of a Noetherian local ring is a Jacobson space. -/
@[stacks 02IM "part (1)",
  instance,
  ega "IV 10.5.9" "Jacobson part",
  ega "IV 10.5.7" "Noetherian local ring", ega "IV 10.5.8" "local case"]
theorem jacobsonSpace_compl_closedPoint
    (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] :
    JacobsonSpace ↥(({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R))ᶜ) := by
  have h : PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R) =
      ({IsLocalRing.closedPoint R} : Set (PrimeSpectrum R)) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal]
    exact PrimeSpectrum.zeroLocus_eq_singleton _
  rw [← h]
  exact jacobsonSpace_compl_zeroLocus R (Ring.jacobson R) le_rfl

/-- The complement of the zero locus of the Jacobson radical of a Noetherian ring is a Jacobson
space. -/
@[stacks 02IM "part (2)",
  instance,
  ega "IV 10.5.8" "Spec(A)-V(R) Jacobson",
  ega "IV 10.5.9" "Y is Jacobson", ega "IV 10.5.7" "affine case"]
theorem jacobsonSpace_compl_zeroLocus_jacobson
    (R : Type u) [CommRing R] [IsNoetherianRing R] :
    JacobsonSpace
      ↥((PrimeSpectrum.zeroLocus (Ring.jacobson R : Set R))ᶜ) :=
  jacobsonSpace_compl_zeroLocus R (Ring.jacobson R) le_rfl

end PrimeSpectrum
