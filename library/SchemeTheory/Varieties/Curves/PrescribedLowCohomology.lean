/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/PrescribedLowCohomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.AlgebraicCurves.PointTwistDown
public import SchemeTheory.Varieties.AmpleFromAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleTensorPower.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.CohomologyOfSchemes.ProperAmpleCohomology.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.EulerChar.CohomologyComparison
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafUnitSections
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.SheavesOfModules.Invertible
import Preliminaries.Tags.StacksAttribute

/-!
# Invertible modules with prescribed low-degree cohomology on a proper curve

Let `k` be an algebraically closed field and let `X` be a proper curve over `k`.
[Stacks, Tag 0B8Z](https://stacks.math.columbia.edu/tag/0B8Z) asserts that there exist

1. an invertible `𝒪_X`-module `ℒ` with `dim_k H⁰(X, ℒ) = 1` and `H¹(X, ℒ) = 0`, and
2. an invertible `𝒪_X`-module `𝒩` with `H⁰(X, 𝒩) = 0` and `H¹(X, 𝒩) = 0`.

Both are proved here, from the source's own argument and at the source's own hypotheses: a
descending induction on `t = dim_k H⁰(X, ℒ)` which twists down by the ideal sheaf of a
nonsingular closed point.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_zero_add_one_eq_of_shortExact`: the
  cohomological heart of the induction step. For a short exact sequence
  `0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` with `H¹(X, ℱ₂) = 0`, with `dim_k H⁰(X, ℱ₃) = 1` and with some class
  of `H⁰(X, ℱ₂)` having nonzero image in `H⁰(X, ℱ₃)`, one has
  `dim_k H⁰(X, ℱ₁) + 1 = dim_k H⁰(X, ℱ₂)` and `H¹(X, ℱ₁) = 0`.

## Implementation notes

**Spellings.** Invertibility is `AlgebraicGeometry.SheafOfModules.IsInvertible` at the structure
sheaf of `X` ([Stacks, Tag 01CS]), in the argument shape `X.sheaf.obj`,
`X.ringCatSheaf.property` that the Chapter 31 divisor API uses. `dim_k Hⁱ(X, ℱ)` is
`Module.finrank k (AlgebraicGeometry.cohomologyOverField k f ℱ i)` ([Stacks, Tag 0BEF]) and
vanishing is `CategoryTheory.Limits.IsZero`, as in
`StacksFrontier/AlgebraicGeometry/Curves/GenusZeroPositiveDegree/Basic.lean`. Assertion (2) is
stated as the vanishing of `H⁰` rather than as `dim_k H⁰ = 0`, which is the stronger reading:
a `Module.finrank` is zero on a module that is merely not finite-dimensional. The finite
dimensionality needed to make the two agree is *proved* along the induction, from the injection
of `H⁰(X, ℱ₁)` into `H⁰(X, ℱ₂)`, and is not assumed.

**The two halves of the source's proof, and where each is.**

* **The start.** The source produces an invertible `ℒ₀` with `H¹(X, ℒ₀) = 0` and
  `H⁰(X, ℒ₀) ≠ 0` from a closed immersion `X ⟶ 𝐏ⁿ_k` ([Stacks, Tag 0A26]) followed by
  `ℒ₀ = i^* 𝒪(d)` for `d ≫ 0` and the vanishing of [Stacks, Tag 0B5U]. That is
  `AlgebraicGeometry.exists_invertible_isZero_cohomologyOverField_one_and_zero_lt_finrank` in
  `StacksFrontier/AlgebraicGeometry/Curves/VanishingTwistWithSection.lean`, where the projective
  embedding is bypassed: only the *ampleness* of such an `ℒ₀` is used, and on an integral curve
  an ample invertible module comes directly from [Stacks, Tag 09ND].
* **The geometric step.** The source's `0 ⟶ ℐ ⊗ ℒ ⟶ ℒ ⟶ i_* i^* ℒ ⟶ 0` for the ideal sheaf of a
  nonsingular closed point at which a chosen section does not vanish, together with the
  `k`-rationality of that point, is `AlgebraicGeometry.exists_pointTwistDown` in
  `library/SchemeTheory/AlgebraicCurves/PointTwistDown.lean`.

What is left here is the cohomology: that the descending induction drops `dim_k H⁰` by exactly
one at each step and keeps `H¹` zero, which is
`AlgebraicGeometry.finrank_cohomologyOverField_zero_add_one_eq_of_shortExact`, proved from the
long exact sequence `AlgebraicGeometry.exists_cohomologyOverField_longExactSequence`
([Stacks, Tag 010Q]); and that it terminates at `t = 1` for assertion (1) and at `t = 0` for
assertion (2).

## References

* [Stacks Project, Tag 0B8Z](https://stacks.math.columbia.edu/tag/0B8Z)
* [Stacks Project, Tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X)
* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 0A26](https://stacks.math.columbia.edu/tag/0A26)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
* [Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U)
* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 01CS](https://stacks.math.columbia.edu/tag/01CS)
* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### A linear map hitting a nonzero vector of a line is surjective -/

/-- A linear map into a one-dimensional space which takes some value `≠ 0` is surjective: a
nonzero vector of a line spans it. -/
private theorem surjective_of_finrank_eq_one {M N : Type u} [AddCommGroup M] [Module k M]
    [AddCommGroup N] [Module k N] (φ : M →ₗ[k] N) (hN : Module.finrank k N = 1) {a : M}
    (ha : φ a ≠ 0) : Function.Surjective φ := by
  intro y
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (φ a) ha).mp hN y
  exact ⟨c • a, by rw [map_smul, hc]⟩

/-! ### The cohomological step -/

/-- **The cohomological heart of the induction of [Stacks, Tag 0B8Z]**. Let
`0 ⟶ ℱ₁ ⟶ ℱ₂ ⟶ ℱ₃ ⟶ 0` be a short exact sequence of modules on a scheme over `k` with
`H⁰(X, ℱ₂)` finite-dimensional and `H¹(X, ℱ₂) = 0`, let `dim_k H⁰(X, ℱ₃) = 1` and suppose some
class of `H⁰(X, ℱ₂)` has nonzero image in `H⁰(X, ℱ₃)`. Then `H⁰(X, ℱ₂) ⟶ H⁰(X, ℱ₃)` is onto,
so `dim_k H⁰(X, ℱ₁) + 1 = dim_k H⁰(X, ℱ₂)`, and `H¹(X, ℱ₁) = 0` because the connecting map out
of `H⁰(X, ℱ₃)` is both surjective — its cokernel injects into `H¹(X, ℱ₂) = 0` — and zero.

`H⁰(X, ℱ₁)` is finite-dimensional as well, since it injects into `H⁰(X, ℱ₂)`; this is what makes
the vanishing of `H⁰` in assertion (2) of the tag, rather than only its dimension, available at
the end of the induction. -/
theorem finrank_cohomologyOverField_zero_add_one_eq_of_shortExact
    {S : ShortComplex X.Modules} (hS : S.ShortExact)
    (hfd : FiniteDimensional k (cohomologyOverField k f S.X₂ 0))
    (hone : Module.finrank k (cohomologyOverField k f S.X₃ 0) = 1)
    (hvan : IsZero (cohomologyOverField k f S.X₂ 1))
    {a : cohomologyOverField k f S.X₂ 0} (ha : cohomologyOverFieldMap k f S.g 0 a ≠ 0) :
    Module.finrank k (cohomologyOverField k f S.X₁ 0) + 1
        = Module.finrank k (cohomologyOverField k f S.X₂ 0) ∧
      IsZero (cohomologyOverField k f S.X₁ 1) ∧
      FiniteDimensional k (cohomologyOverField k f S.X₁ 0) := by
  obtain ⟨d, hinj, hab, hbc, hca⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have _ := hfd
  have honto : Function.Surjective (cohomologyOverFieldMap k f S.g 0).hom :=
    surjective_of_finrank_eq_one k _ hone ha
  have hfd₁ : FiniteDimensional k (cohomologyOverField k f S.X₁ 0) :=
    .of_injective (cohomologyOverFieldMap k f S.f 0).hom hinj
  refine ⟨?_, ?_, hfd₁⟩
  · have hker : LinearMap.ker (cohomologyOverFieldMap k f S.g 0).hom
        = LinearMap.range (cohomologyOverFieldMap k f S.f 0).hom :=
      LinearMap.exact_iff.mp (hab 0)
    have hrk := LinearMap.finrank_range_add_finrank_ker (cohomologyOverFieldMap k f S.g 0).hom
    rw [LinearMap.range_eq_top.mpr honto, finrank_top, hker,
      LinearMap.finrank_range_of_inj hinj, hone] at hrk
    lia
  · have _ := ModuleCat.subsingleton_of_isZero hvan
    have key : ∀ z : (cohomologyOverField k f S.X₁ 1 : Type u), z = 0 := by
      intro z
      obtain ⟨w, hw⟩ := (hca 0 z).1 (Subsingleton.elim _ _)
      obtain ⟨v, hv⟩ := honto w
      rw [← hw, ← hv]
      exact (hbc 0).apply_apply_eq_zero v
    exact ModuleCat.isZero_iff_subsingleton.mpr ⟨fun z z' => by rw [key z, key z']⟩

end AlgebraicGeometry

end
