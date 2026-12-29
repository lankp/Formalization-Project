/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.RelativeTorAmplitudeQuasicoherentTests
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.TensorPullbackBounded
public import Preliminaries.Tags.Attribute

/-!
# Relative perfectness and finite Tor dimension for schemes

Let `f : Y ⟶ X` be a morphism of schemes and `E ∈ D_qc(Y)`.  This file compares conditions on `E`
relative to `f`: that `E ⊗^L Lf^*` sends `D^b_qc(X)` into `D^b_qc(Y)`; that the cohomology of the
objects `E ⊗^L Lf^*M` is bounded uniformly in the module `M`; and that `E` has finite Tor dimension
over `f⁻¹𝒪_X`.

## Main results

* `DCAG.RelativelyPerfect.relativePerfectness_tfae`: [GVLMRP25, Proposition 3.1], the
  equivalence of the three conditions when `X` is quasi-separated.

## References

* [GVLMRP25] Lemma 2.5, Proposition 3.1
* [GW23] Lemma 22.51
* [Stacks Project, Tag 0654](https://stacks.math.columbia.edu/tag/0654)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 09U9](https://stacks.math.columbia.edu/tag/09U9)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DerivedCategoryB

namespace DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}} (f : Y ⟶ X)

/-- **Proposition 3.1** (`prop:relative_perf_for_schemes`): for a morphism of schemes `f : Y ⟶ X`
with `X` quasi-separated and `E ∈ D_qc(Y)`, the following are equivalent:

1. `E ⊗^L Lf^*` sends `D^b_qc(X)` into `D^b_qc(Y)`;
2. there is an interval `[a, b]` such that `H^j(E ⊗^L Lf^*M) = 0` for every `j ∉ [a, b]` and every
   quasi-coherent `𝒪_X`-module `M`;
3. `E` has finite Tor dimension as an object of `D(f⁻¹𝒪_X)`.

Source statement: "Let $f\colon Y \to X$ be a morphism of quasi-compact quasi-separated schemes.
For any $E\in D^b_{\operatorname{qc}}(Y)$, the following are equivalent: (1)
$E\otimes^{\mathbf{L}} \mathbf{L}f^\ast  D^b_{\operatorname{qc}}(X) \subseteq
D^b_{\operatorname{qc}}(Y)$ (2) there exists $[a,b]\subseteq \mathbb{Z}$ such that
$\mathcal{H}^j (E\otimes^{\mathbf{L}} \mathbf{L} f^\ast M)\cong 0$ for all $j\not\in [a,b]$ and
$M\in \operatorname{Qcoh}(X)$ (3) $E$ has finite tor-dimension as an object of
$D(f^{-1}\mathcal{O}_X)$."

The theorem holds for every `E ∈ D_qc(Y)` and every `Y`, and needs only that `X` is quasi-separated;
the printed statement is the special case of a bounded `E` and quasi-compact quasi-separated `X` and
`Y`.  The equivalence of (2) with the same condition for all `𝒪_X`-modules is [GW23, Lemma 22.51]
(`AlgebraicGeometry.Scheme.Hom.forall_isZero_homology_tensorPullbackSingle_iff_quasicoherent`).
That condition and (3) both mean that every stalk `E_y` is isomorphic to a bounded complex of flat
`𝒪_{X, f(y)}`-modules, in degrees independent of `y` (Stacks 0654 and 09U9). -/
@[paper GVLMRP25 "prop:relative_perf_for_schemes"]
theorem relativePerfectness_tfae [QuasiSeparatedSpace X] {E : DerivedCategory Y.Modules}
    (hE : derivedCategoryB (SheafOfModules.isQuasicoherent Y.ringCatSheaf) E) :
    List.TFAE
      [∀ K : DerivedCategory X.Modules,
          derivedCategoryBBounded (SheafOfModules.isQuasicoherent X.ringCatSheaf) K →
            derivedCategoryBBounded (SheafOfModules.isQuasicoherent Y.ringCatSheaf)
              (((DCAG.DerivedTensor.RingedSite.derivedTensorProductFunctor
                Y.toRingedSpace.sheaf).obj E).obj
                  ((DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback
                    f.toLRSHom.toShHom).obj K)),
        ∃ a b : ℤ, ∀ M : X.Modules, M.IsQuasicoherent → ∀ j ∉ Set.Icc a b,
          IsZero ((DerivedCategory.homologyFunctor Y.Modules j).obj (f.tensorPullbackSingle E M)),
        DCAG.Cohomology.TorAmplitude.HasFiniteTorDimension
          (RingedSpace.inverseImage X.toRingedSpace f.base)
          (f.derivedScalarRestriction.obj E)] := by
  tfae_have 1 ↔ 2 := f.forall_derivedCategoryBBounded_tensor_pullback_iff hE
  tfae_have 2 ↔ 3 :=
    (exists₂_congr fun a b ↦
      (f.forall_isZero_homology_tensorPullbackSingle_iff_quasicoherent hE a b).symm).trans
        (f.exists_bounds_tensor_pullback_iff_hasFiniteTorDimension E)
  tfae_finish

end DCAG.RelativelyPerfect
