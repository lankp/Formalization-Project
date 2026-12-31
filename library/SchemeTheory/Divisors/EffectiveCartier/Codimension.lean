/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/EffectiveCartier/Codimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal

/-!
# The codimension of a component of an effective Cartier divisor

Let `X` be a locally Noetherian scheme and `D ⊆ X` an effective Cartier divisor. A generic point `ξ`
of an irreducible component of `D` satisfies `dim 𝒪_{X,ξ} = 1` ([Stacks, Tag 0BCN]).

## Main results

* `AlgebraicGeometry.ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor`: a component of an
  effective Cartier divisor has codimension exactly one

## References

* [Stacks Project, Tag 0BCN](https://stacks.math.columbia.edu/tag/0BCN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-- A generic point of an irreducible component has no proper generization. -/
private theorem eq_of_specializes_of_isGenericPoint {T : Type*} [TopologicalSpace T] [T0Space T]
    {x y : T} (hx : ∃ Z : irreducibleComponents T, IsGenericPoint x (Z : Set T)) (h : y ⤳ x) :
    x = y := by
  obtain ⟨Z, hgen⟩ := hx
  have hsub : (Z : Set T) ⊆ closure {y} := hgen.def ▸ h.closure_subset
  exact hgen.eq (hsub.antisymm (Z.2.2 isIrreducible_singleton.closure hsub)).symm

/-- On an affine open, the prime of a generic point of a closed subscheme is minimal over its
ideal. -/
private theorem isMinimalPrime_primeIdealOf {X : Scheme.{u}} (I : X.IdealSheafData)
    (ξ : I.subscheme)
    (hξ : ∃ Z : irreducibleComponents I.subscheme, IsGenericPoint ξ (Z : Set I.subscheme))
    {U : X.Opens} (hU : IsAffineOpen U) (hxU : I.subschemeι ξ ∈ U) :
    (I.ideal ⟨U, hU⟩).IsMinimalPrime (hU.primeIdealOf ⟨I.subschemeι ξ, hxU⟩).asIdeal := by
  have hmem (q : PrimeSpectrum Γ(X, U)) :
      I.ideal ⟨U, hU⟩ ≤ q.asIdeal ↔ hU.fromSpec q ∈ I.support :=
    have hq : hU.fromSpec q ∈ U := (Set.ext_iff.1 hU.range_fromSpec _).1 ⟨q, rfl⟩
    (Set.ext_iff.1 (hU.fromSpec_preimage_zeroLocus _).symm q).trans
      (I.mem_support_iff_of_mem (U := ⟨U, hU⟩) hq).symm
  refine ⟨⟨(hU.primeIdealOf _).isPrime, (hmem _).2 ?_⟩, fun q hq hqp => ?_⟩
  · rw [hU.fromSpec_primeIdealOf]
    exact ξ.2
  let y : I.subscheme := ⟨hU.fromSpec ⟨q, hq.1⟩, (hmem ⟨q, hq.1⟩).1 hq.2⟩
  have hy : y ⤳ ξ := I.subschemeι.isEmbedding.isInducing.specializes_iff.mp <| by
    have h := ((PrimeSpectrum.le_iff_specializes ⟨q, hq.1⟩ _).mp hqp).map hU.fromSpec.continuous
    rwa [hU.fromSpec_primeIdealOf] at h
  have hyξ : hU.fromSpec (hU.primeIdealOf ⟨I.subschemeι ξ, hxU⟩) = hU.fromSpec ⟨q, hq.1⟩ :=
    (hU.fromSpec_primeIdealOf _).trans
      (congrArg I.subschemeι (eq_of_specializes_of_isGenericPoint hξ hy))
  exact (congrArg PrimeSpectrum.asIdeal (hU.fromSpec.isOpenEmbedding.injective hyξ)).le

/-- The Krull dimension of a stalk is the height of the corresponding prime of an affine chart. -/
private theorem ringKrullDim_stalk_eq_height {X : Scheme} {U : X.Opens} (hU : IsAffineOpen U)
    {x : X} (hxU : x ∈ U) :
    ringKrullDim (X.presheaf.stalk x) = (hU.primeIdealOf ⟨x, hxU⟩).asIdeal.height := by
  let _ : Algebra Γ(X, U) (X.presheaf.stalk x) := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  let _ : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  exact IsLocalization.AtPrime.ringKrullDim_eq_height _ _

/-- A component of an effective Cartier divisor has codimension exactly one. -/
@[stacks 0BCN "part (2)"]
theorem ringKrullDim_stalk_eq_one_of_isEffectiveCartierDivisor
    {X : Scheme.{u}} [IsLocallyNoetherian X] (I : X.IdealSheafData)
    (hI : IsEffectiveCartierDivisor I)
    (ξ : I.subscheme)
    (hξ : ∃ Z : irreducibleComponents I.subscheme, IsGenericPoint ξ (Z : Set I.subscheme)) :
    ringKrullDim (X.presheaf.stalk (I.subschemeι ξ)) = 1 := by
  obtain ⟨U, hU, hxU, f, hf, hspan⟩ :=
    exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor I hI (I.subschemeι ξ)
  have hmin := isMinimalPrime_primeIdealOf I ξ hξ hU hxU
  rw [hspan] at hmin
  have _ : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hheight : (hU.primeIdealOf ⟨I.subschemeι ξ, hxU⟩).asIdeal.height = 1 := le_antisymm
    (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hmin)
    ((Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (isRegular_iff_mem_nonZeroDivisors.mp hf)).trans (Ideal.height_mono hmin.le))
  rw [ringKrullDim_stalk_eq_height hU hxU]
  exact_mod_cast hheight

end AlgebraicGeometry

end
