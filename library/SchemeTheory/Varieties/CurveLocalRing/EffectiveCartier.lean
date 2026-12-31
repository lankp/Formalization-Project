/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveLocalRing/EffectiveCartier.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.ResidueField
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Criteria
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Descent.SectionUniverseLiftColimits
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Preliminaries.CommutativeAlgebra.Ideal.GoingUpGoingDown.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.Categories.Functor.Bifunctor
public import SchemeTheory.Divisors.StalkLocallyPrincipal
public import SchemeTheory.Varieties.CurveLocalRing.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A closed point of a curve as an effective Cartier divisor

A closed point `x` of a curve over a field, with its reduced structure, is an effective Cartier
divisor if and only if the local ring `𝒪_{X,x}` is regular, or normal, or a discrete valuation ring.

## Main results

* `AlgebraicGeometry.ideal_vanishingIdeal_singleton`: on an affine open the ideal of the point `x`
  is the prime ideal of `x`.
* `AlgebraicGeometry.map_germ_ideal_vanishingIdeal_singleton`: its stalk at `x` is the maximal
  ideal.
* `AlgebraicGeometry.isEffectiveCartierDivisor_vanishingIdeal_of_isDiscreteValuationRing`: a closed
  point of a locally Noetherian integral scheme is an effective Cartier divisor if its local ring is
  a discrete valuation ring.
* `AlgebraicGeometry.isPrincipal_maximalIdeal_stalk_of_isEffectiveCartierDivisor`: the maximal ideal
  of the local ring at an effective Cartier divisor is principal.
* `AlgebraicGeometry.isEffectiveCartierDivisor_closedPoint_tfae_of_isCurve`: the equivalence.

## References

* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 00PD](https://stacks.math.columbia.edu/tag/00PD)
* [Stacks Project, Tag 01WR](https://stacks.math.columbia.edu/tag/01WR)
-/

@[expose] public section

open CategoryTheory IsLocalRing TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- On an affine open `U` around a closed point `x`, the ideal of `Γ(X, U)` defining the reduced
subscheme `{x}` is the prime corresponding to `x`. -/
theorem ideal_vanishingIdeal_singleton {x : X} (hx : IsClosed ({x} : Set X))
    (U : X.affineOpens) (hxU : x ∈ (U : Set X)) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X)).ideal U
      = (U.2.primeIdealOf (⟨x, hxU⟩ : U.1)).asIdeal := by
  have hpre : (U.2.fromSpec ⁻¹' ((⟨{x}, hx⟩ : Closeds X) : Set X))
      = {U.2.primeIdealOf (⟨x, hxU⟩ : U.1)} :=
    Set.eq_singleton_iff_unique_mem.mpr ⟨U.2.fromSpec_primeIdealOf (⟨x, hxU⟩ : U.1), fun q hq ↦
      (U.2.fromSpec.isOpenEmbedding (H := U.2.isOpenImmersion_fromSpec)).injective
        ((hq : U.2.fromSpec.base q = x).trans (U.2.fromSpec_primeIdealOf (⟨x, hxU⟩ : U.1)).symm)⟩
  rw [Scheme.IdealSheafData.vanishingIdeal_ideal]
  exact (congrArg PrimeSpectrum.vanishingIdeal hpre).trans
    (PrimeSpectrum.vanishingIdeal_singleton _)

/-- The stalk at `x` of the ideal sheaf of the reduced closed point `x` is the maximal ideal of
`𝒪_{X,x}`. -/
theorem map_germ_ideal_vanishingIdeal_singleton {x : X} (hx : IsClosed ({x} : Set X))
    (U : X.affineOpens) (hxU : x ∈ (U : Set X)) :
    Ideal.map (X.presheaf.germ U.1 x hxU).hom
        ((Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X)).ideal U)
      = maximalIdeal (X.presheaf.stalk x) := by
  let _ := X.presheaf.algebra_section_stalk (⟨x, hxU⟩ : U.1)
  have _ := U.2.isLocalization_stalk (⟨x, hxU⟩ : U.1)
  rw [ideal_vanishingIdeal_singleton hx U hxU]
  exact IsLocalization.AtPrime.map_eq_maximalIdeal
    (U.2.primeIdealOf (⟨x, hxU⟩ : U.1)).asIdeal (X.presheaf.stalk x)

/-- The stalk at `x` of the ideal sheaf of the reduced closed point `x` is the maximal ideal of the
local ring. -/
theorem IdealSheafData.stalk_vanishingIdeal_singleton (x : X) (hx : IsClosed ({x} : Set X)) :
    IdealSheafData.stalk (Scheme.IdealSheafData.vanishingIdeal ⟨{x}, hx⟩) x =
      maximalIdeal (X.presheaf.stalk x) := by
  have hxU : x ∈ (⟨(X.affineCover.f (X.affineCover.idx x)).opensRange,
      isAffineOpen_opensRange _⟩ : X.affineOpens).1 := X.affineCover.covers x
  rw [IdealSheafData.stalk_eq_map_germ _ _ _ hxU]
  exact map_germ_ideal_vanishingIdeal_singleton hx _ hxU

/-- The support of a closed point with its reduced structure is the point. -/
theorem supportSet_vanishingIdeal_singleton {x : X} (hx : IsClosed ({x} : Set X)) :
    (Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X)).supportSet = {x} :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal (⟨{x}, hx⟩ : Closeds X)

/-- If the local ring of a locally Noetherian integral scheme at a closed point is a discrete
valuation ring, the point is an effective Cartier divisor. -/
theorem isEffectiveCartierDivisor_vanishingIdeal_of_isDiscreteValuationRing
    [IsLocallyNoetherian X] [IsIntegral X]
    {x : X} (hx : IsClosed ({x} : Set X))
    [IsDiscreteValuationRing (X.presheaf.stalk x)] :
    DCAG.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X)) := by
  obtain ⟨-, ⟨V, hV, rfl⟩, hxV, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  obtain ⟨π, hπ⟩ := IsPrincipalIdealRing.principal (maximalIdeal (X.presheaf.stalk x))
  refine DCAG.Divisors.isEffectiveCartierDivisor_of_forall_stalk _ fun z hz ↦ ?_
  rw [supportSet_vanishingIdeal_singleton hx] at hz
  obtain rfl : z = x := hz
  refine ⟨⟨V, hV⟩, hxV, π, mem_nonZeroDivisors_of_ne_zero fun h0 ↦ ?_, ?_⟩
  · exact IsDiscreteValuationRing.not_a_field _ (hπ.trans (by simp [h0]))
  · rw [map_germ_ideal_vanishingIdeal_singleton hx ⟨V, hV⟩ hxV, hπ]

/-- If a closed point of a scheme is an effective Cartier divisor, the maximal ideal of its local
ring is principal. -/
theorem isPrincipal_maximalIdeal_stalk_of_isEffectiveCartierDivisor {x : X}
    (hx : IsClosed ({x} : Set X))
    (hC : DCAG.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X))) :
    (maximalIdeal (X.presheaf.stalk x)).IsPrincipal := by
  obtain ⟨U, hU, hxU, g, -, hgen⟩ :=
    DCAG.Divisors.exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor _ hC x
  refine ⟨(X.presheaf.germ U x hxU).hom g, ?_⟩
  rw [← map_germ_ideal_vanishingIdeal_singleton hx ⟨U, hU⟩ hxU, hgen, Ideal.map_span,
    Set.image_singleton]

variable (k : Type u) [Field k] (f : X ⟶ Spec (.of k))

/-- At a closed point `x` of a curve over a field the following are equivalent: `𝒪_{X,x}` is
regular; `𝒪_{X,x}` is normal; `𝒪_{X,x}` is a discrete valuation ring; and the sheaf of ideals of
the reduced closed subscheme `{x}` is an invertible `𝒪_X`-module, which is to say that `x` is an
effective Cartier divisor on `X`. -/
@[stacks 0B8Y "(1), (2), (3), (4) and (5)",
  ega "II 7.4.5",
  ega "II 7.1.6" "curve stalk case",
  ega "IV 6.7.5" "partial"]
theorem isEffectiveCartierDivisor_closedPoint_tfae_of_isCurve [IsCurve k f] {x : X}
    (hx : IsClosed ({x} : Set X)) :
    List.TFAE [IsRegularLocalRing (X.presheaf.stalk x), IsNormalRing (X.presheaf.stalk x),
      IsDiscreteValuationRing (X.presheaf.stalk x),
      DCAG.Divisors.IsEffectiveCartierDivisor
        (Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X))] := by
  have _ : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have H := isDiscreteValuationRing_stalk_tfae_of_isCurve k f hx
  have hd : ringKrullDim (X.presheaf.stalk x) = 1 :=
    ringKrullDim_stalk_eq_one_of_isCurve k f hx
  tfae_have 1 ↔ 2 := H.out 1 2
  tfae_have 2 ↔ 3 := H.out 2 3
  tfae_have 3 → 4 := fun _ ↦
    isEffectiveCartierDivisor_vanishingIdeal_of_isDiscreteValuationRing hx
  tfae_have 4 → 3 := fun hC ↦ by
    have hne : maximalIdeal (X.presheaf.stalk x) ≠ ⊥ := fun h0 ↦ by
      rw [ringKrullDim_eq_zero_of_isField (isField_iff_maximalIdeal_eq.mpr h0)] at hd
      exact absurd hd (by decide)
    have h41 := (isDiscreteValuationRing_tfae (X.presheaf.stalk x)).out 4 1
    exact (h41.mp ⟨inferInstance, inferInstance, inferInstance,
      isPrincipal_maximalIdeal_stalk_of_isEffectiveCartierDivisor hx hC, hne⟩).2
  tfae_finish

end AlgebraicGeometry

end
