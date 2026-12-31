/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpectrum/Topology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Topology
public import Mathlib.RingTheory.GradedAlgebra.Radical
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Empty closed subsets of `Proj`

## Main results

* `ProjectiveSpectrum.zeroLocus_eq_empty_iff_irrelevant_le_radical`: for a homogeneous ideal `I` of
  a graded ring `𝒜`, the set `V₊(I)` is empty if and only if `𝒜₊ ⊆ √I`.

## References

* [StackProject 00JP](https://stacks.math.columbia.edu/tag/00JP)
-/

@[expose] public section

namespace ProjectiveSpectrum

variable {A σ : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
  (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The set `V₊(I)` is empty if and only if every homogeneous prime that contains `I` contains the
irrelevant ideal. -/
private theorem zeroLocus_eq_empty_iff_forall_isPrime (I : Ideal A) :
    zeroLocus 𝒜 (I : Set A) = ∅ ↔
      ∀ J : Ideal A, J.IsHomogeneous 𝒜 → I ≤ J → J.IsPrime →
        (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ J := by
  rw [Set.eq_empty_iff_forall_notMem]
  exact ⟨fun h J hJ hIJ hJp ↦ not_not.mp fun hirr ↦ h ⟨⟨J, hJ⟩, hJp, hirr⟩ hIJ,
    fun h x hx ↦ x.not_irrelevant_le
      (h _ x.asHomogeneousIdeal.isHomogeneous hx x.isPrime)⟩

/-- An ideal `K` of a graded ring is contained in the radical of a homogeneous ideal `I` exactly
when it is contained in every homogeneous prime containing `I`: the `le_sInf` reading of
`Ideal.IsHomogeneous.radical_eq`. -/
private theorem le_radical_iff_of_isHomogeneous {I K : Ideal A} (hI : I.IsHomogeneous 𝒜) :
    K ≤ I.radical ↔ ∀ J : Ideal A, J.IsHomogeneous 𝒜 → I ≤ J → J.IsPrime → K ≤ J := by
  simp [hI.radical_eq, le_sInf_iff]

/-- The projective zero locus `V₊(I)` of a homogeneous ideal `I` of a graded ring `A` is empty if
and only if the irrelevant ideal `𝒜₊` is contained in the radical of `I`. -/
@[stacks 00JP "(10)",
  ega "II 2.3.16",
  ega "II 2.3.13" "more general",
  ega "II 2.3.2" "V₊(S₊)=∅",
  ega "II 8.3.4" "partial"]
theorem zeroLocus_eq_empty_iff_irrelevant_le_radical (I : HomogeneousIdeal 𝒜) :
    zeroLocus 𝒜 (I : Set A) = ∅ ↔ HomogeneousIdeal.irrelevant 𝒜 ≤ I.radical := by
  rw [← coe_toIdeal, zeroLocus_eq_empty_iff_forall_isPrime, ← toIdeal_le_toIdeal_iff,
    HomogeneousIdeal.coe_radical, le_radical_iff_of_isHomogeneous 𝒜 I.isHomogeneous]

end ProjectiveSpectrum
