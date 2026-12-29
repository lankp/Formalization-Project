/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/ComplementaryCurve/IntersectionNodes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Smooth.Regular
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.PicardSchemesOfCurves.Curves.GenusCurve.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.Equidimensional
public import Mathlib.Topology.JacobsonSpace
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Irreducible
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs

/-!
# Intersection points of complementary curves are nodes

Let `X` be an equidimensional curve of dimension one, locally of finite type over a field and
with at worst nodal singularities, and let `Y ⊆ X` be a reduced equidimensional closed subscheme
of dimension one. Then every point where `Y` meets the scheme-theoretic closure of its
complement is a node of `X`.

Such a point lies on an irreducible component contained in `Y` and on one not contained in `Y`,
hence on two distinct components. Two distinct components of a one-dimensional curve meet only
in closed points, so nodality applies at the point; and the local ring there is not a domain,
since two minimal primes pass through it, so the point is not a smooth point.

## Implementation notes

A closed subscheme is given by its ideal sheaf `I`; the scheme-theoretic closure of the open
complement is cut out by `DCAG.Curves.complementaryCurveIdeal I`, so the scheme-theoretic
intersection of the two is cut out by the supremum of the two ideal sheaves, and its canonical
closed immersion into `X` sends an intersection point to the ambient point at which nodality is
asserted.

## References

* [Stacks Project, Tag 0E38](https://stacks.math.columbia.edu/tag/0E38)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace DCAG.Curves

/-- An irreducible set meeting an open set lies in any closed set containing that intersection. -/
private theorem subset_of_isPreirreducible_of_inter_subset {X : Type*} [TopologicalSpace X]
    {Z W O : Set X} (hZ : IsPreirreducible Z) (hW : IsClosed W) (hO : IsOpen O)
    (hZO : (Z ∩ O).Nonempty) (h : Z ∩ O ⊆ W) : Z ⊆ W :=
  (subset_closure_inter_of_isPreirreducible_of_isOpen hZ hO hZO).trans (closure_minimal h hW)

/-- Two irreducible components that agree on an open set meeting one of them coincide. -/
private theorem eq_of_inter_eq_of_mem_irreducibleComponents {X : Type*} [TopologicalSpace X]
    {Z W O : Set X} (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X)
    (hO : IsOpen O) (hZO : (Z ∩ O).Nonempty) (h : Z ∩ O = W ∩ O) : Z = W :=
  (subset_of_isPreirreducible_of_inter_subset hZ.1.2
    (isClosed_of_mem_irreducibleComponents W hW) hO hZO (h.le.trans Set.inter_subset_left)).antisymm
    (subset_of_isPreirreducible_of_inter_subset hW.1.2
      (isClosed_of_mem_irreducibleComponents Z hZ) hO (h ▸ hZO) (h.ge.trans Set.inter_subset_left))

/-- The vanishing ideal of an irreducible component of a prime spectrum is a minimal prime. -/
private theorem vanishingIdeal_mem_minimalPrimes_of_mem_irreducibleComponents {R : Type*}
    [CommRing R] {Z : Set (PrimeSpectrum R)} (hZ : Z ∈ irreducibleComponents (PrimeSpectrum R)) :
    PrimeSpectrum.vanishingIdeal Z ∈ minimalPrimes R := by
  apply PrimeSpectrum.vanishingIdeal_mem_minimalPrimes.mpr
  simpa [PrimeSpectrum.vanishingIdeal_closure,
    (isClosed_of_mem_irreducibleComponents Z hZ).closure_eq] using hZ

/-- Two minimal primes contained in a prime `q` coincide when the localization at `q` is a
domain. -/
private theorem eq_of_mem_minimalPrimes_of_isDomain_localization {R : Type*} [CommRing R]
    (q : Ideal R) [q.IsPrime] (L : Type*) [CommRing L] [Algebra R L]
    [IsLocalization.AtPrime L q] [IsDomain L] {p r : Ideal R}
    (hp : p ∈ minimalPrimes R) (hr : r ∈ minimalPrimes R) (hpq : p ≤ q) (hrq : r ≤ q) :
    p = r := by
  have hdisj {s : Ideal R} (hsq : s ≤ q) : Disjoint (q.primeCompl : Set R) (s : Set R) :=
    Set.disjoint_left.mpr fun _ ha hs => ha (hsq hs)
  have hbot {s : Ideal R} (hs : s ∈ minimalPrimes R) (hsq : s ≤ q) :
      Ideal.map (algebraMap R L) s = ⊥ := by
    have hunder : Ideal.under R (Ideal.map (algebraMap R L) s) = s :=
      IsLocalization.under_map_of_isPrime_disjoint q.primeCompl L hs.isPrime (hdisj hsq)
    have hmem : Ideal.under R (Ideal.map (algebraMap R L) s) ∈
        (⊥ : Ideal R).minimalPrimes := by simpa [hunder] using hs
    have hmap : Ideal.map (algebraMap R L) s ∈
        ((⊥ : Ideal R).map (algebraMap R L)).minimalPrimes := by
      rwa [IsLocalization.minimalPrimes_map q.primeCompl L (⊥ : Ideal R)]
    simpa [IsDomain.minimalPrimes_eq_singleton_bot] using hmap
  have hm := congrArg (Ideal.under R) ((hbot hp hpq).trans (hbot hr hrq).symm)
  rwa [IsLocalization.under_map_of_isPrime_disjoint q.primeCompl L hp.isPrime (hdisj hpq),
    IsLocalization.under_map_of_isPrime_disjoint q.primeCompl L hr.isPrime (hdisj hrq)] at hm

/-- **Two irreducible components through a point whose local ring is a domain coincide.** The
minimal primes of the local ring correspond to the components through the point, and a domain
has only one. -/
theorem irreducibleComponents_eq_of_stalkDomain {X : Scheme.{u}} [IsLocallyNoetherian X]
    {x : X} (hD : IsDomain (X.presheaf.stalk x)) {Z W : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hW : W ∈ irreducibleComponents X)
    (hxZ : x ∈ Z) (hxW : x ∈ W) : Z = W := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, _⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let f := hU.fromSpec
  have : IsOpenImmersion f := IsAffineOpen.isOpenImmersion_fromSpec hU
  let q := hU.primeIdealOf ⟨x, hxU⟩
  have hq : f q = x := hU.fromSpec_primeIdealOf ⟨x, hxU⟩
  have key {Z : Set X} (hZ : Z ∈ irreducibleComponents X) (hxZ : x ∈ Z) :
      f.base ⁻¹' Z ∈ irreducibleComponents (PrimeSpectrum Γ(X, U)) ∧
      PrimeSpectrum.vanishingIdeal (f.base ⁻¹' Z) ∈ minimalPrimes Γ(X, U) ∧
      PrimeSpectrum.vanishingIdeal (f.base ⁻¹' Z) ≤ q.asIdeal := by
    have h := preimage_mem_irreducibleComponents hZ f.isOpenEmbedding ⟨x, hxZ, ⟨q, hq⟩⟩
    exact ⟨h, vanishingIdeal_mem_minimalPrimes_of_mem_irreducibleComponents h, fun _ ha =>
      (PrimeSpectrum.mem_vanishingIdeal _ _).mp ha q (by change f q ∈ Z; rwa [hq])⟩
  obtain ⟨hZ', hp, hpq⟩ := key hZ hxZ
  obtain ⟨hW', hr, hrq⟩ := key hW hxW
  let _ : Algebra (Γ(X, U)) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q.asIdeal := hU.isLocalization_stalk ⟨x, hxU⟩
  have hpr := eq_of_mem_minimalPrimes_of_isDomain_localization q.asIdeal (X.presheaf.stalk x)
    hp hr hpq hrq
  have hzero {A : Set (PrimeSpectrum Γ(X, U))} (hA : A ∈ irreducibleComponents _) :
      PrimeSpectrum.zeroLocus (PrimeSpectrum.vanishingIdeal A : Set Γ(X, U)) = A := by
    rw [PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
      (isClosed_of_mem_irreducibleComponents A hA).closure_eq]
  have hZW' : f.base ⁻¹' Z = f.base ⁻¹' W := by
    have hz := congrArg
      (fun I : Ideal (Γ(X, U)) => PrimeSpectrum.zeroLocus (I : Set (Γ(X, U)))) hpr
    exact (hzero hZ').symm.trans (hz.trans (hzero hW'))
  have hZU : Z ∩ Set.range f.base = W ∩ Set.range f.base := by
    have hz := congrArg (f.base '' ·) hZW'
    simpa [Set.image_preimage_eq_inter_range] using hz
  exact eq_of_inter_eq_of_mem_irreducibleComponents hZ hW f.isOpenEmbedding.isOpen_range
    ⟨x, hxZ, ⟨q, hq⟩⟩ hZU

end DCAG.Curves

end
