/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Germs/FiniteLocalDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Spectrum.Prime.Module
public import Mathlib.RingTheory.Support
public import SchemeTheory.Descent.Germs.EtaleLocalDimension

/-!
# Local dimension across a map with a singleton fibre

An étale morphism preserves the local Krull dimension because it is open; a *finite* morphism
preserves it at a point whose fibre is that single point, because it is closed. This file proves
both the topological statement and its ring-theoretic consequence for the support of a module
along an integral extension.

The topological input is the same for both: a continuous closed surjection `f : X → Y` which is
injective on specialisations, at a point `x` with `f ⁻¹' {f x} = {x}`. Closedness replaces
openness in the role it plays for an étale morphism: for `≤` the neighbourhood of `f x` is pulled
back, exactly as in the open case, and for `≥` the neighbourhood `Y \ f(X \ A)` of `f x` — open
because `f` is closed, and containing `f x` because the fibre is the singleton `{x} ⊆ A` — has
its inverse image inside the prescribed neighbourhood `A` of `x`.

The ring-theoretic case is a module `M` finite over both rings of an integral extension `R → S`,
at a prime `p` of `S` which is the *only* prime contracting to `q = p ∩ R`. Contraction along an
integral map is closed and strictly monotone on primes, which is what supplies the two
hypotheses of the topological statement, and going up supplies the surjectivity.

## Main results

* `Topology.topologicalKrullDimAt_eq_of_isClosedMap_of_specializes_injective`: the local Krull
  dimension at a point with a singleton fibre is preserved by a continuous closed surjection
  injective on specialisations.

## Implementation notes

`IsClosedMap.restrictOfIsClosed` is the bookkeeping that turns a closed map of ambient spaces
into a closed map of a closed subspace into a subspace containing its image; it is what lets the
topological statement be applied to the supports, which are closed subspaces of the prime
spectra rather than whole spaces.

Primes of `S` are compared through `PrimeSpectrum.le_iff_specializes`, so that specialisation in
the subspace topology on the support is read off from inclusion of ideals;
`Ideal.IsIntegral.comap_lt_comap` is then exactly injectivity on specialisations. Surjectivity
onto the support downstairs is `Ideal.exists_ideal_over_prime_of_isIntegral` applied to the
annihilator of `M`, whose contraction is the annihilator downstairs.

## References

* [Stacks Project, Tag 00OK](https://stacks.math.columbia.edu/tag/00OK)
* [Stacks Project, Tag 02JF](https://stacks.math.columbia.edu/tag/02JF)
-/

@[expose] public section

open TopologicalSpace

namespace Topology

/-- A continuous closed surjection between sober Kolmogorov spaces which is injective on
specialisations preserves the local Krull dimension at any point whose fibre is that single
point. This is the closed-map counterpart of
`Topology.topologicalKrullDimAt_eq_of_isOpenMap_of_specializes_injective`. -/
theorem topologicalKrullDimAt_eq_of_isClosedMap_of_specializes_injective
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [QuasiSober X] [QuasiSober Y] [T0Space X] [T0Space Y]
    (f : X → Y) (hcont : Continuous f) (hclosed : IsClosedMap f)
    (hsurj : Function.Surjective f)
    (hinj : ∀ ⦃x y : X⦄, x ⤳ y → f x = f y → x = y)
    (x : X) (hfib : f ⁻¹' {f x} = {x}) :
    topologicalKrullDimAt X x = topologicalKrullDimAt Y (f x) := by
  change (⨅ A : {A : Set X // x ∈ A ∧ IsOpen A}, topologicalKrullDim (↥A.1)) =
    ⨅ B : {B : Set Y // f x ∈ B ∧ IsOpen B}, topologicalKrullDim (↥B.1)
  refine le_antisymm (le_iInf fun B ↦ ?_) (le_iInf fun A ↦ ?_)
  · -- Pull the neighbourhood of `f x` back; the comparison is injectivity on specialisations.
    let A : {A : Set X // x ∈ A ∧ IsOpen A} :=
      ⟨f ⁻¹' B.1, by simpa using B.2.1, B.2.2.preimage hcont⟩
    have : QuasiSober ↥A.1 := A.2.2.isOpenEmbedding_subtypeVal.quasiSober
    refine (iInf_le _ A).trans
      (topologicalKrullDim_le_of_continuous_of_specializes_injective
        (Subtype.map f fun _ hz ↦ hz) (hcont.subtype_map _)
        fun z w hzw hEq ↦ Subtype.ext
          (hinj ((subtype_specializes_iff z w).mp hzw) (congrArg Subtype.val hEq)))
  · -- The complement of the image of the complement is a neighbourhood of `f x` whose inverse
    -- image sits inside `A`; the comparison is the lifting of specialisations.
    have hVopen : IsOpen ((f '' A.1ᶜ)ᶜ) :=
      (hclosed _ (isClosed_compl_iff.mpr A.2.2)).isOpen_compl
    have hxV : f x ∈ (f '' A.1ᶜ)ᶜ := by
      rintro ⟨w, hw, hfw⟩
      have hwx : w ∈ ({x} : Set X) := by rw [← hfib]; exact hfw
      exact hw (hwx ▸ A.2.1)
    have hpre : f ⁻¹' (f '' A.1ᶜ)ᶜ ⊆ A.1 := fun z hz ↦ by
      by_contra hzA
      exact hz ⟨z, hzA, rfl⟩
    have : QuasiSober ↥((f '' A.1ᶜ)ᶜ) := hVopen.isOpenEmbedding_subtypeVal.quasiSober
    have : QuasiSober ↥(f ⁻¹' (f '' A.1ᶜ)ᶜ) :=
      (hVopen.preimage hcont).isOpenEmbedding_subtypeVal.quasiSober
    refine (iInf_le _ (⟨(f '' A.1ᶜ)ᶜ, hxV, hVopen⟩ :
      {B : Set Y // f x ∈ B ∧ IsOpen B})).trans ?_
    refine le_trans (topologicalKrullDim_le_of_surjective_of_specializingMap_or_generalizingMap
      (Subtype.map f fun _ hz ↦ hz) (hcont.subtype_map _) (fun b ↦ ?_)
      (Or.inl fun z b hzb ↦ ?_)) ?_
    · obtain ⟨z, hz⟩ := hsurj b.1
      exact ⟨⟨z, hz ▸ b.2⟩, Subtype.ext hz⟩
    · have hzb' : (⟨f z.1, z.2⟩ : ↥((f '' A.1ᶜ)ᶜ)) ⤳ b := hzb
      obtain ⟨w, hzw, hfw⟩ :=
        hclosed.specializingMap ((subtype_specializes_iff _ _).mp hzb')
      exact ⟨⟨w, hfw ▸ b.2⟩,
        (subtype_specializes_iff _ _).2 hzw, Subtype.ext hfw⟩
    · exact Topology.IsInducing.topologicalKrullDim_le
        (Topology.IsEmbedding.inclusion hpre).isInducing

end Topology

namespace Module

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M]
  [Module R M] [Module S M] [IsScalarTower R S M]

/-- The annihilator of a module over the base of a scalar tower is the contraction of its
annihilator over the top: a scalar from the base acts through its image. -/
theorem annihilator_eq_comap_annihilator :
    Module.annihilator R M = (Module.annihilator S M).comap (algebraMap R S) := by
  ext a
  simp [Module.mem_annihilator]

/-- A prime in the support of a module over the top of a scalar tower contracts into the
support of the same module over the base. -/
theorem comap_mem_support [Module.Finite R M] [Module.Finite S M] {p : PrimeSpectrum S}
    (hp : p ∈ Module.support S M) :
    PrimeSpectrum.comap (algebraMap R S) p ∈ Module.support R M := by
  rw [Module.mem_support_iff_of_finite] at hp ⊢
  rw [PrimeSpectrum.comap_asIdeal, annihilator_eq_comap_annihilator (S := S) (M := M)]
  exact Ideal.comap_mono hp

end Module

end
