/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusOne/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, texts, proofs.
-/
module

public import Mathlib.LinearAlgebra.Trace
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.ChowHomologyAndChernClasses.ComponentMultiplicity
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroScheme.Pullback
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.Divisors.DivisorSum.Basic
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.EtaleMorphismsOfSchemes.RelativeProjSeparated
public import SchemeTheory.MoreOnMorphisms.BaseChangeFiberMap
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
public import SchemeTheory.RelativeCycles.SmoothSupportClopen
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.CurveLocalRing.EffectiveCartier
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import SchemeTheory.Varieties.Smooth.Regular
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Proper smooth curves whose global functions are the constants

Let $k$ be a field and $X$ a scheme that is proper and smooth of relative dimension one over $k$,
with $\dim_k H^0(X, \mathcal{O}_X) = 1$.

## Main results

* `AlgebraicGeometry.bijective_appTop_of_finrank_eq_one`: $k = \Gamma(X, \mathcal{O}_X)$, for any
  scheme over $k$ with $\dim_k H^0(X, \mathcal{O}_X) = 1$.
* `AlgebraicGeometry.connectedSpace_of_finrank_eq_one`,
  `AlgebraicGeometry.isIntegral_of_finrank_eq_one`, `AlgebraicGeometry.isCurve_of_finrank_eq_one`:
  $X$ is connected and integral, and a curve over $k$.
* `AlgebraicGeometry.isClosed_singleton_of_section`: a $k$-rational point is closed.
* `AlgebraicGeometry.isDiscreteValuationRing_stalk_of_section`,
  `AlgebraicGeometry.isEffectiveCartierDivisor_of_section`: its local ring is a discrete valuation
  ring, and it is an effective Cartier divisor.

## Implementation notes

A $k$-rational point is a section `p` of the structure morphism; as a point of the space `X` it is
`p (IsLocalRing.closedPoint k)`.
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **If `dim_k H⁰(X, 𝒪_X) = 1`, then the global functions on `X` are the constants.** -/
theorem bijective_appTop_of_finrank_eq_one
    (h0 : Module.finrank k (structureSheafCohomology f 0) = 1) :
    Function.Bijective ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom := by
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have h : Module.finrank k Γ(X, ⊤) = 1 := by
    rw [← finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections k f,
      ← (structureSheafCohomologyIsoCohomologyOverField k f 0).toLinearEquiv.finrank_eq, h0]
  exact Module.Free.bijective_algebraMap_of_finrank_eq_one h

/-- **A proper scheme over `k` with `dim_k H⁰(X, 𝒪_X) = 1` is connected.** -/
theorem connectedSpace_of_finrank_eq_one [IsProper f]
    (h0 : Module.finrank k (structureSheafCohomology f 0) = 1) : ConnectedSpace X := by
  have hbij := bijective_appTop_of_finrank_eq_one f h0
  have : Nontrivial Γ(X, ⊤) := hbij.1.nontrivial
  refine DCAG.AlgebraicGeometry.ProperGeomConnected.connectedSpace_of_isProper_of_isIdempotentElem
    f fun e he ↦ ?_
  obtain ⟨c, rfl⟩ := hbij.2 e
  have hc : IsIdempotentElem c := hbij.1 (by rwa [map_mul])
  exact (IsIdempotentElem.iff_eq_zero_or_one.mp hc).imp (fun h ↦ by rw [h, map_zero])
    fun h ↦ by rw [h, map_one]

/-- **A proper smooth curve over `k` with `dim_k H⁰(X, 𝒪_X) = 1` is integral.** -/
theorem isIntegral_of_finrank_eq_one [IsProper f] [SmoothOfRelativeDimension 1 f]
    (h0 : Module.finrank k (structureSheafCohomology f 0) = 1) : IsIntegral X :=
  have := connectedSpace_of_finrank_eq_one f h0
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  DCAG.Chow.isIntegral_of_connectedSpace_of_smooth f

/-- **A scheme proper and smooth of relative dimension one over `k` with `dim_k H⁰(X, 𝒪_X) = 1` is a
curve over `k`.** -/
theorem isCurve_of_finrank_eq_one [IsProper f] [SmoothOfRelativeDimension 1 f]
    (h0 : Module.finrank k (structureSheafCohomology f 0) = 1) : IsCurve k f := by
  have := isIntegral_of_finrank_eq_one f h0
  refine { topologicalKrullDim_eq_one := ?_ }
  rw [TopologicalSpace.topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  simp_rw [topologicalKrullDimAt_eq_of_smoothOfRelativeDimension f 1]
  simp only [Nat.cast_one]
  exact ciSup_const

/-! ### Rational points -/

/-- **A `k`-rational point of a separated scheme over `k` is closed.** -/
theorem isClosed_singleton_of_section [IsSeparated f] (p : Spec (.of k) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    IsClosed ({p (IsLocalRing.closedPoint k)} : Set X) := by
  have := DCAG.AlgebraicGeometry.RelativeProjSeparated.isClosedImmersion_of_section f p hp
  rw [← (Set.subsingleton_range p).eq_singleton_of_mem ⟨IsLocalRing.closedPoint k, rfl⟩]
  exact p.isClosedEmbedding.isClosed_range

/-- **The local ring of a proper smooth curve with `dim_k H⁰(X, 𝒪_X) = 1` at a `k`-rational point is
a discrete valuation ring** ([Stacks, Tag 0B8Y]). -/
@[sga "7 IX 3.2.1" "special case"]
theorem isDiscreteValuationRing_stalk_of_section [IsProper f] [SmoothOfRelativeDimension 1 f]
    [IsIntegral X] (h0 : Module.finrank k (structureSheafCohomology f 0) = 1)
    (p : Spec (.of k) ⟶ X) (hp : p ≫ f = 𝟙 _) :
    IsDiscreteValuationRing (X.presheaf.stalk (p (IsLocalRing.closedPoint k))) := by
  have := isCurve_of_finrank_eq_one f h0
  have : Smooth f := SmoothOfRelativeDimension.smooth 1 f
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  exact ((isEffectiveCartierDivisor_closedPoint_tfae_of_isCurve k f
    (isClosed_singleton_of_section f p hp)).out 1 3).mp
      ((isRegular_of_smooth_over_field f).isRegularLocalRing_stalk _)

/-- **A `k`-rational point of a proper smooth curve with `dim_k H⁰(X, 𝒪_X) = 1` is an effective
Cartier divisor.** -/
theorem isEffectiveCartierDivisor_of_section [IsProper f] [SmoothOfRelativeDimension 1 f]
    (h0 : Module.finrank k (structureSheafCohomology f 0) = 1) (p : Spec (.of k) ⟶ X)
    (hp : p ≫ f = 𝟙 _) :
    DCAG.Divisors.IsEffectiveCartierDivisor
      (Scheme.IdealSheafData.vanishingIdeal
        (⟨{p (IsLocalRing.closedPoint k)}, isClosed_singleton_of_section f p hp⟩ : Closeds X)) :=
  have := isIntegral_of_finrank_eq_one f h0
  have := isCurve_of_finrank_eq_one f h0
  have := isDiscreteValuationRing_stalk_of_section f h0 p hp
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  isEffectiveCartierDivisor_vanishingIdeal_of_isDiscreteValuationRing _

end AlgebraicGeometry

end
