/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LiftInvertible/AffineChartDimension.lean and
StacksFrontier/AlgebraicGeometry/LiftInvertible/PuncturedBasicOpen.lean and
StacksFrontier/AlgebraicGeometry/LiftInvertible/PuncturedChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; three files in one; proofs; names
of modules.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.DimensionLEOne

/-!
# Punctured affine neighborhoods in dimension one

Let `x` be a closed point of a Noetherian scheme of dimension at most one which is not a generic
point. Then `x` has arbitrarily small open neighborhoods `V` such that `V \ {x}` is affine.

## Main results

* `DCAG.LiftInvertible.exists_basicOpen_diff_singleton_eq_basicOpen`: the statement on
  the spectrum of a ring, with basic open sets.
* `DCAG.LiftInvertible.exists_isAffineOpen_punctured_of_topologicalKrullDim_le_one`: the statement
  on a scheme.

## References

* [EGA, IV 21.12.9]
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Set PrimeSpectrum TopologicalSpace Topology

universe u

namespace DCAG.LiftInvertible

section Ring

variable {R : Type u} [CommRing R]

/-- If the spectrum of `R` is Noetherian and `𝔪` is a point that is not generic, then some `f ∈ 𝔪`
vanishes on no irreducible component of the spectrum. -/
private theorem exists_mem_asIdeal_forall_not_subset_zeroLocus
    [NoetherianSpace (PrimeSpectrum R)] {𝔪 : PrimeSpectrum R}
    (hspec : ∃ y : PrimeSpectrum R, y ≠ 𝔪 ∧ 𝔪 ∈ closure ({y} : Set (PrimeSpectrum R))) :
    ∃ f ∈ 𝔪.asIdeal, ∀ C ∈ irreducibleComponents (PrimeSpectrum R),
      ¬ C ⊆ (zeroLocus {f} : Set (PrimeSpectrum R)) := by
  have hfin : (minimalPrimes R).Finite := by
    rw [← vanishingIdeal_irreducibleComponents]
    exact NoetherianSpace.finite_irreducibleComponents.image _
  have hnot : ¬ (𝔪.asIdeal : Set R) ⊆ ⋃ p ∈ minimalPrimes R, (p : Set R) := by
    intro hsub
    obtain ⟨p, hp, hle⟩ := (Ideal.subset_union_prime_finite hfin ⊥ ⊥ (f := id)
      fun p hp _ _ ↦ hp.1.1).mp hsub
    obtain ⟨y, hne, hy⟩ := hspec
    rw [PrimeSpectrum.closure_singleton, mem_zeroLocus, SetLike.coe_subset_coe] at hy
    exact hne (PrimeSpectrum.ext (hy.antisymm (hle.trans (hp.2 ⟨y.2, bot_le⟩ (hy.trans hle)))))
  obtain ⟨f, hfm, hf⟩ := Set.not_subset.mp hnot
  refine ⟨f, hfm, fun C hC hCf ↦ hf (mem_biUnion
    (vanishingIdeal_irreducibleComponents (R := R) ▸ mem_image_of_mem _ hC) ?_)⟩
  exact (mem_vanishingIdeal C f).2 fun x hx ↦ singleton_subset_iff.1 (hCf hx)

/-- Let the spectrum of `R` be Noetherian of dimension at most one, `𝔪` a point that is not generic,
and `T` a finite set of closed points that does not contain `𝔪`. Then `𝔪` has a basic open
neighborhood `D(u)` disjoint from `T` such that `D(u) \ {𝔪}` is a basic open set. -/
theorem exists_basicOpen_diff_singleton_eq_basicOpen
    [NoetherianSpace (PrimeSpectrum R)] (hdim : topologicalKrullDim (PrimeSpectrum R) ≤ 1)
    {𝔪 : PrimeSpectrum R}
    (hspec : ∃ y : PrimeSpectrum R, y ≠ 𝔪 ∧ 𝔪 ∈ closure ({y} : Set (PrimeSpectrum R)))
    {T : Set (PrimeSpectrum R)} (hTfin : T.Finite)
    (hTcl : ∀ p ∈ T, IsClosed ({p} : Set (PrimeSpectrum R))) (hTm : 𝔪 ∉ T) :
    ∃ u v : R, 𝔪 ∈ basicOpen u ∧
      (basicOpen u : Set (PrimeSpectrum R)) ∩ T = ∅ ∧
      (basicOpen u : Set (PrimeSpectrum R)) \ {𝔪} =
        (basicOpen v : Set (PrimeSpectrum R)) := by
  obtain ⟨f, hf, hfc⟩ := exists_mem_asIdeal_forall_not_subset_zeroLocus hspec
  have hfin := DCAG.Topology.Dimension.finite_of_not_irreducibleComponent_subset hdim
    (isClosed_zeroLocus _) hfc
  have hclosed : IsClosed ((zeroLocus {f} : Set (PrimeSpectrum R)) \ {𝔪} ∪ T) := by
    have h : ∀ p ∈ (zeroLocus {f} : Set (PrimeSpectrum R)) \ {𝔪} ∪ T,
        IsClosed ({p} : Set (PrimeSpectrum R)) := fun p hp ↦ hp.elim
      (fun h ↦ DCAG.Topology.Dimension.isClosed_singleton_of_not_irreducibleComponent_subset
        hdim (isClosed_zeroLocus _) hfc h.1) (hTcl p)
    rw [← biUnion_of_singleton (_ ∪ T)]
    exact ((hfin.subset sdiff_subset).union hTfin).isClosed_biUnion h
  obtain ⟨_, ⟨u, rfl⟩, hmu, hu⟩ := isTopologicalBasis_basic_opens.exists_subset_of_mem_open
    (show 𝔪 ∈ (_ ∪ T)ᶜ from fun h ↦ h.elim (fun h ↦ h.2 rfl) hTm) hclosed.isOpen_compl
  refine ⟨u, u * f, hmu, eq_empty_iff_forall_notMem.2 fun p hp ↦ hu hp.1 (Or.inr hp.2), ?_⟩
  rw [basicOpen_mul, Opens.coe_inf]
  refine Subset.antisymm (fun p hp ↦ ⟨hp.1, fun hfp ↦ ?_⟩) fun p hp ↦ ⟨hp.1, ?_⟩
  · exact hu hp.1 (Or.inl ⟨(mem_zeroLocus _ _).2 (singleton_subset_iff.2 hfp), hp.2⟩)
  · rintro rfl
    exact hp.2 hf

end Ring

section Scheme

variable {X : Scheme.{u}}

/-- The spectrum of the sections over an affine open subset of a Noetherian scheme is a Noetherian
space. -/
theorem noetherianSpace_primeSpectrum_of_isAffineOpen [NoetherianSpace X] (U : X.affineOpens) :
    NoetherianSpace (PrimeSpectrum Γ(X, U.1)) :=
  have : NoetherianSpace (U.1 : Set X) := NoetherianSpace.set _
  (noetherianSpace_iff_of_homeomorph U.2.isoSpec.hom.homeomorph).mp this

/-- The spectrum of the sections over an affine open subset of `X` has at most the dimension
of `X`. -/
theorem topologicalKrullDim_primeSpectrum_le_of_isAffineOpen (U : X.affineOpens)
    {n : WithBot ℕ∞} (h : topologicalKrullDim X ≤ n) :
    topologicalKrullDim (PrimeSpectrum Γ(X, U.1)) ≤ n :=
  (IsHomeomorph.topologicalKrullDim_eq _ U.2.isoSpec.hom.homeomorph.isHomeomorph).symm.trans_le
    ((topologicalKrullDim_subspace_le X U).trans h)

/-- Let `X` be a scheme whose underlying space is Noetherian of dimension at most one, `T` a finite
set of closed points, `x ∈ T` a point that is not generic, and `W` an open neighborhood of `x`. Then
`x` has an open neighborhood `V ≤ W` with `V ∩ T = {x}` such that `V \ {x}` is affine. -/
theorem exists_isAffineOpen_punctured_of_topologicalKrullDim_le_one
    [NoetherianSpace X] (hdim : topologicalKrullDim X ≤ 1)
    {T : Set X} (hTfin : T.Finite) (hTcl : ∀ p ∈ T, IsClosed ({p} : Set X))
    {x : X} (hxT : x ∈ T) (hxspec : ∃ z : X, z ≠ x ∧ x ∈ closure ({z} : Set X))
    (W : X.Opens) (hxW : x ∈ W) :
    ∃ V V' : X.Opens, x ∈ V ∧ V ≤ W ∧ (V : Set X) ∩ T = {x} ∧
      (V' : Set X) = (V : Set X) \ {x} ∧ IsAffineOpen V' := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUW⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxW W.2
  replace hU : IsAffineOpen U := hU
  have hemb : IsOpenEmbedding hU.fromSpec := hU.fromSpec.isOpenEmbedding
  have hrange : range hU.fromSpec = U := hU.range_fromSpec
  obtain ⟨p, rfl⟩ : x ∈ range hU.fromSpec := hrange ▸ hxU
  obtain ⟨z, hzp, hz⟩ := hxspec
  obtain ⟨q, rfl⟩ : z ∈ range hU.fromSpec :=
    hrange ▸ (specializes_iff_mem_closure.2 hz).mem_open U.2 hxU
  have := noetherianSpace_primeSpectrum_of_isAffineOpen ⟨U, hU⟩
  obtain ⟨u, v, hpu, hu, huv⟩ := exists_basicOpen_diff_singleton_eq_basicOpen
    (topologicalKrullDim_primeSpectrum_le_of_isAffineOpen ⟨U, hU⟩ hdim) (𝔪 := p)
    ⟨q, fun h ↦ hzp (congrArg _ h), specializes_iff_mem_closure.1
      (hemb.isInducing.specializes_iff.1 (specializes_iff_mem_closure.2 hz))⟩
    (T := hU.fromSpec ⁻¹' (T \ {hU.fromSpec p}))
    ((hTfin.subset sdiff_subset).preimage hemb.injective.injOn)
    (fun r hr ↦ (show hU.fromSpec ⁻¹' {hU.fromSpec r} = {r} from
      Set.ext fun _ ↦ hemb.injective.eq_iff) ▸ (hTcl _ hr.1).preimage hemb.continuous)
    fun h ↦ h.2 rfl
  have hle (a : Γ(X, U)) : (X.basicOpen a : Set X) =
      hU.fromSpec '' (basicOpen a : Set (PrimeSpectrum Γ(X, U))) :=
    (congrArg SetLike.coe (hU.fromSpec_image_basicOpen a)).symm
  refine ⟨X.basicOpen u, X.basicOpen v, ?_, (X.basicOpen_le u).trans hUW, ?_, ?_, hU.basicOpen v⟩
  · exact (hle u).ge (mem_image_of_mem _ hpu)
  · rw [hle]
    refine Subset.antisymm ?_ (singleton_subset_iff.2 ⟨mem_image_of_mem _ hpu, hxT⟩)
    rintro _ ⟨⟨r, hr, rfl⟩, hrT⟩
    by_contra h
    exact eq_empty_iff_forall_notMem.1 hu r ⟨hr, hrT, h⟩
  · rw [hle, hle, ← huv]
    exact (image_sdiff hemb.injective _ _).trans (congrArg _ image_singleton)

end Scheme

end DCAG.LiftInvertible
