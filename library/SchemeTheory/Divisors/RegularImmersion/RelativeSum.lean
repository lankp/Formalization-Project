/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularImmersion/RelativeSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Divisors.EffectiveCartier.RelativeDifference

/-!
# The sum of two relative effective Cartier divisors

Let `f : X ⟶ S` be a morphism of schemes.  The sum `D₁ + D₂` of two closed subschemes of `X`,
presented by their ideal sheaves, is cut out by the product `ℐ_{D₁} · ℐ_{D₂}`.  If both summands
are relative effective Cartier divisors over `S`, so is the sum.

## Main results

* `AlgebraicGeometry.flat_quotient_mul_of_isRegular`
* `AlgebraicGeometry.isRelativeEffectiveCartierDivisor_mul`: the sum of two relative effective
  Cartier divisors on `X` over `S` is a relative effective Cartier divisor over `S`

## References

* [Stacks Project, Tag 0B8U](https://stacks.math.columbia.edu/tag/0B8U)
* [Stacks Project, Tag 01WU](https://stacks.math.columbia.edu/tag/01WU)
* [Stacks Project, Tag 062T](https://stacks.math.columbia.edu/tag/062T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-- Let `φ : A → B` be a ring homomorphism, `a ∈ B` a nonzerodivisor and `J ⊆ B` an ideal. If `B ⧸
J` and `B ⧸ (a)` are flat over `A`, then so is `B ⧸ (a) * J`. -/
theorem flat_quotient_mul_of_isRegular {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (a : B) (J : Ideal B) (ha : IsRegular a)
    (hJ : ((Ideal.Quotient.mk J).comp φ).Flat)
    (hP : ((Ideal.Quotient.mk (Ideal.span {a})).comp φ).Flat) :
    ((Ideal.Quotient.mk (Ideal.span {a} * J)).comp φ).Flat := by
  let _ : Algebra A B := φ.toAlgebra
  have _ : Module.Flat A (B ⧸ J) := RingHom.flat_algebraMap_iff.mp hJ
  have _ : Module.Flat A (B ⧸ Ideal.span {a}) := RingHom.flat_algebraMap_iff.mp hP
  rw [← smul_eq_mul, Submodule.ideal_span_singleton_smul]
  exact RingHom.flat_algebraMap_iff.mpr (flat_of_flat_of_flat
    ((Ideal.mulQuot a J).restrictScalars A) ((Ideal.quotOfMul a J).restrictScalars A)
    (Ideal.mulQuot_injective J (isRegular_iff_mem_nonZeroDivisors.mp ha))
    (Ideal.exact_mulQuot_quotOfMul J) (Ideal.quotOfMul_surjective J))

/-- The sum of two closed subschemes flat over the base is flat over the base, provided the first
summand is an effective Cartier divisor. -/
theorem flat_mul_of_isEffectiveCartierDivisor {X S : Scheme.{u}} (f : X ⟶ S)
    (I J : X.IdealSheafData) (hI : IsEffectiveCartierDivisor I)
    (hflatI : Flat (I.subschemeι ≫ f)) (hflatJ : Flat (J.subschemeι ≫ f)) :
    Flat ((I * J).subschemeι ≫ f) := by
  refine flat_subschemeι_comp_of_forall_exists f (I * J) fun x _ => ?_
  obtain ⟨V₀, hV₀, hxV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (x := f x) (U := (⊤ : S.Opens)) trivial
  let V : S.affineOpens := ⟨V₀, hV₀⟩
  obtain ⟨U, a, hxU, hUV, ha, hspan⟩ :=
    exists_affineOpen_chart_of_isEffectiveCartierDivisor f I hI x V hxV
  have hprod : (I * J).ideal U = Ideal.span {a} * J.ideal U := by
    simp [Scheme.IdealSheafData.ideal_mul, hspan]
  refine ⟨V, U, hUV, hxU, ?_⟩
  rw [hprod]
  exact flat_quotient_mul_of_isRegular _ a (J.ideal U) ha
    (flat_quotient_map_of_flat_subscheme f J hflatJ U V hUV)
    (hspan ▸ flat_quotient_map_of_flat_subscheme f I hflatI U V hUV)

/-- The sum of two relative effective Cartier divisors on `X` over `S` is a relative effective
Cartier divisor over `S` ([Stacks, Tag 0B8U]). -/
@[stacks 0B8U]
theorem isRelativeEffectiveCartierDivisor_mul {X S : Scheme.{u}} (f : X ⟶ S)
    (I J : X.IdealSheafData)
    (hI : IsRelativeEffectiveCartierDivisor f I)
    (hJ : IsRelativeEffectiveCartierDivisor f J) :
    IsRelativeEffectiveCartierDivisor f (I * J) :=
  ⟨isEffectiveCartierDivisor_mul I J hI.1 hJ.1,
    flat_mul_of_isEffectiveCartierDivisor f I J hI.1 hI.2 hJ.2⟩

end AlgebraicGeometry

end
