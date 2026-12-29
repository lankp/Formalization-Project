/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/DegreeZeroLocalizationArbitraryDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjModuleRestriction

/-!
# Degree-zero fractions whose denominator has arbitrary degree

Let `A = ⨁_{n ≥ 0} A n` be a graded ring, let `M = ⨁_{i ∈ ℤ} B i` be a graded `A`-module and let
`f ∈ A d` be a homogeneous element of degree `d`. The degree-zero part `M₍f₎` of the localization
`M_f`, that is `GradedModuleDegreeZeroLocalization A B f`, is spanned by the homogeneous fractions
whose numerator and denominator have the same degree; since the denominators are the powers of
`f`, those are the fractions `x / f ^ n` with `x` homogeneous of degree `n * d`.

This file develops the calculus of such fractions for an *arbitrary* degree `d`: every element of
`M₍f₎` is a single fraction `x / f ^ n` with `x` of degree `n * d`, each such fraction lies in
`M₍f₎`, and a family of additive maps indexed by the *exponent* `n` which is compatible with
multiplying numerator and denominator by `f` descends to an additive map out of `M₍f₎`,
characterized by its values on fractions. The same is done for the ring
`HomogeneousLocalization.Away A f` itself, whose elements are the fractions `a / f ^ n` with `a` of
degree `n * d`.

Taking `d = 1` recovers the family of results of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/NonvanishingSections.lean`
(`DCAG.SheafOfModules.degreeZeroLocalization_exists_fraction`,
`DCAG.SheafOfModules.fractionValue`, `DCAG.SheafOfModules.degreeZeroLocalizationLift`) and the
results `DCAG.SheafOfModules.degreeZeroLocalizationLift_fraction` and
`DCAG.SheafOfModules.mk_mem_degreeZeroLocalization`: the degree-`n * 1` of a numerator is its
degree `n`, so each of those is the `d = 1` instance of its namesake below, up to that
normalization of the index. Those statements are left untouched.

## Main results

* `DCAG.SheafOfModules.mk_mem_degreeZeroLocalization_of_degree`: **every such fraction lies in
  the degree-zero localization.**

## Implementation notes

The degree of a numerator is spelled `((n * d : ℕ) : ℤ)` throughout, with the product formed in
`ℕ` and then cast, rather than `n • (d : ℤ)` as in the defining span of
`GradedModuleDegreeZeroLocalization` or `(n : ℤ) * d`. The three spellings are crossed exactly
once, in `DCAG.SheafOfModules.natCast_mul_eq_nsmul`, and all degree bookkeeping is done by the
four private lemmas of the `Degrees` section, each of which states its conclusion at an
*arbitrary* exponent `p` together with the equation `_ + _ = p`; that is what lets the same lemma
serve the two orders in which a sum of two fractions is put over a common denominator, without a
rewrite under the binder `B _`.

Positivity of `d` is never needed: for `d = 0` the numerators are the elements of `B 0` and the
statements below remain true, so none of them assumes `0 < d`. Degree `0` is of course of no
geometric use, `D₊(f)` being empty there.

The lift is built from the value `DCAG.SheafOfModules.fractionValueOfDegree` of a chosen
representative together with a proof that the value does not depend on the representative, not by
choosing the additive map itself; `DCAG.SheafOfModules.fraction_values_eq_of_degree` is that
independence.

## References

* [Stacks Project, Tag 01M4](https://stacks.math.columbia.edu/tag/01M4)
-/

@[expose] public noncomputable section

namespace DCAG.SheafOfModules

open DirectSum

universe u v w t

/-! ### Degree bookkeeping -/

section Degrees

variable {R : Type u} {σ : Type w} [CommRing R] [SetLike σ R] [AddSubgroupClass σ R]
  (A : ℕ → σ) [GradedRing A] {f : R} {d : ℕ}

/-- The two spellings of the degree of a numerator over the denominator `f ^ n`: the product
`n * d` formed in `ℕ` and cast to `ℤ`, and the `n`-fold multiple of `(d : ℤ)` used in the span
defining `GradedModuleDegreeZeroLocalization`. -/
private theorem natCast_mul_eq_nsmul (n d : ℕ) : ((n * d : ℕ) : ℤ) = n • (d : ℤ) := by
  rw [nsmul_eq_mul, Nat.cast_mul]

end Degrees

/-! ### Fractions of a graded module -/

section ModuleFractions

/-- The grading action of a naturally graded ring on an integer-graded module, the one under which
`GradedModuleDegreeZeroLocalization` is formed. -/
local instance instVAddNatIntDegreeZeroArbitraryDegree : VAdd ℕ ℤ where
  vadd n z := (n : ℤ) + z

variable {R : Type u} {M : Type v} {σ : Type w} {τ : Type t}
  [CommRing R] [AddCommGroup M] [Module R M]
  [SetLike σ R] [AddSubgroupClass σ R] (A : ℕ → σ) [GradedRing A]
  [SetLike τ M] [AddSubgroupClass τ M] (B : ℤ → τ) [Decomposition B]
  [SetLike.GradedSMul A B] {f : R} {d : ℕ}
  {N : Type*} [AddCommGroup N]

/-- **A fraction with homogeneous numerator of degree `n * d` and denominator `f ^ n` lies in the
degree-zero part of the localization**, for `f` homogeneous of degree `d`. -/
public theorem mk_mem_degreeZeroLocalization_of_degree (hf : f ∈ A d) (n : ℕ) (x : M)
    (hx : x ∈ B ((n * d : ℕ) : ℤ)) :
    LocalizedModule.mk (S := Submonoid.powers f) x ⟨f ^ n, by exact ⟨n, rfl⟩⟩ ∈
      GradedModuleDegreeZeroLocalization A B f := by
  let := Module.compHom (R := Localization.Away f)
    (LocalizedModule.Away (R := R) f M)
    (algebraMap (HomogeneousLocalization.Away A f) (Localization.Away f))
  refine Submodule.subset_span ⟨d, n, hf, x, ?_, rfl⟩
  rwa [← natCast_mul_eq_nsmul]

end ModuleFractions

end DCAG.SheafOfModules

end
