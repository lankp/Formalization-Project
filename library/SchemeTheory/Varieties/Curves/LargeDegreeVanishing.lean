/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/LargeDegreeVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AffineNonvanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.AmpleDegreeCriterion.CohomologicalCriterion
public import SchemeTheory.Varieties.AmpleFromAffineNonvanishing.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.ZeroDimensional
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.Varieties.Basic
public import SchemeTheory.Varieties.Curve.DivisorDegree
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.Varieties.CurveLocalRing.Smooth
public import SchemeTheory.Varieties.ProperSectionsGeom.ReducedSections
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.Varieties.Curves.PrescribedLowCohomology
public import SchemeTheory.AlgebraicCurves.VanishingResults.DualizingExtension
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist
public import SchemeTheory.Varieties.HQuasiProjectiveDimensionOne.Basic
public import SchemeTheory.Varieties.Curve.SectionDegree
public import Preliminaries.Tags.StacksAttribute

/-!
# Vanishing of `H¹` of an invertible module of large degree on a proper curve

Let `k` be an algebraically closed field, let `X` be a proper curve over `k` and set
`g = dim_k H¹(X, 𝒪_X)`. [Stacks, Tag 0B90](https://stacks.math.columbia.edu/tag/0B90) asserts
that `H¹(X, ℒ) = 0` for every invertible `𝒪_X`-module `ℒ` with `deg(ℒ) ≥ 2g - 1`.

The source's argument is followed. An invertible `𝒩` with `H⁰(X, 𝒩) = H¹(X, 𝒩) = 0`
([Stacks, Tag 0B8Z] (2)) has degree `g - dim_k H⁰(X, 𝒪_X)`, so `ℒ ⊗ 𝒩^{⊗ -1}` has Euler
characteristic at least one and therefore a nonzero global section `s`; the zero scheme `D` of
`s` is finite over `k`, and the sequence of [Stacks, Tag 0C6K] twisted by `𝒩` reads

`0 ⟶ 𝒩 ⟶ 𝒩 ⊗ ℒ ⊗ 𝒩^{⊗ -1} ⟶ i_*(i^*(𝒩 ⊗ ℒ ⊗ 𝒩^{⊗ -1})) ⟶ 0`

with `i : D ⟶ X` the inclusion. Its outer terms have vanishing `H¹` — the first by the choice of
`𝒩`, the last because `D` is affine — so the middle term does too, and the middle term is
isomorphic to `ℒ`.

## Main results

The elided prefix is `AlgebraicGeometry`.

* `exists_invertible_isZero_cohomologyOverField_one`: on a proper curve over a field there is an
  invertible module with vanishing `H¹`. Proved from the ample invertible module of
  [Stacks, Tag 09ND] and Serre vanishing, [Stacks, Tag 0B5U] (1) ⟹ (2).
* `finrank_cohomologyOverField_zero_sub_one_eq`: on a proper curve,
  `dim_k H⁰(X, ℒ) - dim_k H¹(X, ℒ) = deg(ℒ) + dim_k H⁰(X, 𝒪_X) - g` for every invertible `ℒ`.
* `isZero_cohomologyOverField_one_of_tensorInverse_section`: the geometric step — for invertible
  `𝒩` and `ℒ` with `H¹(X, 𝒩) = 0` and `H⁰(X, ℒ ⊗ 𝒩^{⊗ -1}) ≠ 0` one has `H¹(X, ℒ) = 0`.

## Implementation notes

**Spellings.** `dim_k Hⁱ(X, ℱ)` is `Module.finrank k (cohomologyOverField k f ℱ i)`
([Stacks, Tag 0BEF]) and vanishing is `CategoryTheory.Limits.IsZero`, as in
`library/SchemeTheory/Varieties/Curves/PrescribedLowCohomology.lean`. The genus is
`AlgebraicGeometry.genus` ([Stacks, Tag 0BY7]), defined from
`AlgebraicGeometry.structureSheafCohomology`; the identification with `cohomologyOverField` is
`AlgebraicGeometry.structureSheafCohomologyIsoCohomologyOverField`. The degree is
`AlgebraicGeometry.invertibleCurveDegree` ([Stacks, Tag 0AYR]). The monoidal structure on
`X.Modules` is `DCAG.SheafOfModules.sheafTensorMonoidal`, whose tensor product is
`DCAG.SheafOfModules.TensorStalkRingedSpace.tensorSheaf` on the nose, as in
`library/SchemeTheory/Divisors/ZeroSchemeExactSequenceTwist.lean`; its symmetry is
`DCAG.SheafOfModules.sheafTensorSymmetric`.

**Why [Stacks, Tag 0B8Z] is used.** The degree is by definition
`deg(ℒ) = χ(X, ℒ) - χ(X, 𝒪_X)` (`AlgebraicGeometry.invertibleCurveDegree`), so the degree
hypothesis says exactly `dim_k H⁰(X, ℒ) - dim_k H¹(X, ℒ) ≥ g`, which bounds `H¹` only once `H⁰`
is bounded, and nothing in the hypothesis bounds `H⁰`. Some input beyond the numerics is
therefore needed. The two classical ones are Serre duality and the source's own `𝒩`, which is
Tag 0B8Z (2), `AlgebraicGeometry.exists_invertible_isZero_cohomologyOverField_zero_one`; the
second is used. Serre duality for a proper curve over a field is clause (5) of
[Stacks, Tag 0BS2] at the canonical dualizing sheaf `DCAG.Duality.dualizingSheafOverField`,
`AlgebraicGeometry.CohenMacaulayCurveSituation.firstCohomologyDuality_dualizingSheafOverField`,
with the duality of dimensions `dim_k H⁰(X, ℰ) = dim_k H¹(X, ℰ^∨ ⊗ ω_X)` as
`AlgebraicGeometry.finrank_cohomologyOverField_zero_eq_one_dualTensorDualizingSheafOverField`;
that statement asks `ℰ` and `ℰ^∨ ⊗ ω_X` to be finite locally free of one common rank and
carries the isomorphism `(ℰ^∨ ⊗ ω_X)^∨ ⊗ ω_X ≅ ℰ`, all of which would follow from clause (1) of
Tag 0BS2 — that `ω_X` is invertible — which this development does not have. The library's
Riemann–Roch, `AlgebraicGeometry.eulerCharacteristic_eq_curveChernDegree_add`, is the
Chow-group formula of Tag 0BRZ and carries hypotheses of its own; it computes the same Euler
characteristic and so cannot replace the missing bound on `H⁰` either.

**The ample module.** [Stacks, Tag 09ND] —
`AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one` — produces an ample
invertible module on a Noetherian integral separated scheme of dimension one, and a curve over a
field is one. Serre vanishing for its powers is the implication (1) ⟹ (2) of [Stacks, Tag 0B5U],
`AlgebraicGeometry.Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple`, whose
conclusion is stated for the derived global sections; the passage to `cohomologyOverField` is
`isZero_cohomologyOverField_of_isZero_rightDerived` below, both being the right derived functors
of the same evaluation functor.

**[Stacks, Tag 0B8Z] (2).** The module `𝒩` is
`AlgebraicGeometry.exists_invertible_isZero_cohomologyOverField_zero_one`, proved in
`library/SchemeTheory/Varieties/Curves/PrescribedLowCohomology.lean` by the source's descending
induction, whose geometric step is `AlgebraicGeometry.exists_pointTwistDown` in
`library/SchemeTheory/AlgebraicCurves/PointTwistDown.lean`. The lemmas of this file about a
nonsingular closed point are the same geometry in standalone form:

* the point, `exists_closedPoint_smoothAt_mem` — the smooth locus of a reduced scheme locally of
  finite type over a perfect field is open and dense ([Stacks, Tag 0B8X]), so it meets a given
  nonempty open, and a nonempty locally closed subset of a Jacobson space contains a closed point;
* the divisor, `isEffectiveCartierDivisor_vanishingIdeal_of_smoothAt`, from items (4), (5) of
  [Stacks, Tag 0B8Y] (through the TFAE `smoothAt_closedPoint_tfae_of_isCurve_of_perfectField`):
  the reduced point is an effective Cartier divisor;
* `finrank_globalSections_eq_one`: a scheme integral and proper over an algebraically closed
  field `k` has `Γ(Z, 𝒪_Z) = k`, which applies to a reduced closed point;
* `exists_cohomologyOverFieldMap_ne_zero_of_notMem_nonvanishingLocus`: a section in the image of
  multiplication by a section `t` of `𝒜` vanishes wherever `t` does
  (`nonvanishingLocus_sectionsMap_mulRight_subset`), so a section not vanishing at such a point
  has nonzero image in `H⁰` of the cokernel.

**Reading a product in either order.** `nonvanishingLocus_sectionsMap_mulRight_subset` is the one
place a monoidal identity is needed. `DCAG.SheafOfModules.nonvanishingLocus_sectionsMap_subset`
bounds the nonvanishing locus of the image of a section by that of the section itself, which for
the first map of the twisted sequence gives the wrong factor; rewriting the product as the image
of the *canonical* section under multiplication by the other factor exchanges the two, and that
rewriting is `comp_rightUnitor_inv_whiskerLeft`, an identity of any monoidal category.

## References

* [Stacks Project, Tag 0B90](https://stacks.math.columbia.edu/tag/0B90)
* [Stacks Project, Tag 0B8Z](https://stacks.math.columbia.edu/tag/0B8Z)
* [Stacks Project, Tag 09ND](https://stacks.math.columbia.edu/tag/09ND)
* [Stacks Project, Tag 0B5U](https://stacks.math.columbia.edu/tag/0B5U)
* [Stacks Project, Tag 0B8X](https://stacks.math.columbia.edu/tag/0B8X)
* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0C6K](https://stacks.math.columbia.edu/tag/0C6K)
* [Stacks Project, Tag 02UZ](https://stacks.math.columbia.edu/tag/02UZ)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 01XB](https://stacks.math.columbia.edu/tag/01XB)
* [Stacks Project, Tag 010Q](https://stacks.math.columbia.edu/tag/010Q)
* [Stacks Project, Tag 0BY7](https://stacks.math.columbia.edu/tag/0BY7)
* [Stacks Project, Tag 0BEF](https://stacks.math.columbia.edu/tag/0BEF)
* [Stacks Project, Tag 04L2](https://stacks.math.columbia.edu/tag/04L2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite

universe u

namespace AlgebraicGeometry

open DCAG.SheafOfModules (sheafTensorMonoidal sheafTensorSymmetric)
open DCAG.SheafOfModules.Invertible (tensorPowerModule mulNegOneIso)
open DCAG.AlgebraicGeometry.ComponentDegrees
  (discreteTopology_of_isProper_of_topologicalKrullDim_le_zero)

-- The tensor product sheaf of [Stacks, Tag 01CA] as a monoidal structure on the `𝒪_X`-modules
-- of a scheme, with the symmetry of [Stacks, Tag 01CU]; both are re-activated from
-- `library/SchemeTheory/Divisors/ZeroSchemeExactSequenceTwist.lean`.
attribute [local instance] schemeModulesMonoidal schemeModulesSymmetric

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-! ### Cancelling an invertible factor against its inverse -/

/-- **`𝒩 ⊗ (ℒ ⊗ 𝒩^{⊗ -1}) ≅ ℒ`**: move `𝒩` past `ℒ` by the symmetry, reassociate, and cancel
`𝒩 ⊗ 𝒩^{⊗ -1}` against the structure sheaf by
`DCAG.SheafOfModules.Invertible.mulNegOneIso`. -/
public def tensorInverseIso (N L : X.Modules)
    [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N] :
    (N ⊗ (L ⊗ tensorPowerModule N (-1)) : X.Modules) ≅ L :=
  (α_ N L (tensorPowerModule N (-1))).symm ≪≫
    whiskerRightIso (β_ N L) (tensorPowerModule N (-1)) ≪≫
      α_ L N (tensorPowerModule N (-1)) ≪≫
        whiskerLeftIso L (mulNegOneIso X.presheaf X.ringCatSheaf.property N) ≪≫ ρ_ L

/-! ### Reading off a nonzero global section -/

/-- **A module whose `H⁰` is not zero-dimensional has a nonzero global section.** The degree-zero
cohomology is in bijection with the global sections by
`AlgebraicGeometry.cohomologyOverFieldZeroEquivSections`, so a positive dimension makes the
sections nontrivial, and a nonzero element over `⊤` extends to a global section by restricting
it to every open. -/
public theorem exists_section_of_finrank_pos [IsProper f] (M : X.Modules)
    (h : 0 < Module.finrank k (cohomologyOverField k f M 0)) :
    ∃ s : M.sections, s.eval (op ⊤) ≠ 0 := by
  have := Module.nontrivial_of_finrank_pos h
  have : Nontrivial Γ(M, ⊤) := (cohomologyOverFieldZeroEquivSections k f M).symm.nontrivial
  obtain ⟨a, ha⟩ := exists_ne (0 : Γ(M, ⊤))
  exact ⟨DCAG.SheafOfModules.sectionsOfTop (X := X.toRingedSpace) M a, fun hc =>
    ha ((DCAG.SheafOfModules.sectionsOfTop_eval_top (X := X.toRingedSpace) M a).symm.trans hc)⟩

/-! ### An invertible module with no first cohomology -/

/-- **Vanishing of the derived global sections gives vanishing of the cohomology over `k`.**
Both are the right derived functors of the evaluation of a module at `⊤`, the second with its
scalars restricted along `k ⟶ Γ(X, 𝒪_X)`, so the underlying modules have the same carrier and a
subsingleton on one side is a subsingleton on the other. -/
public theorem isZero_cohomologyOverField_of_isZero_rightDerived (G : X.Modules) (p : ℕ)
    (h : IsZero (((moduleGlobalSections X).rightDerived p).obj G)) :
    IsZero (cohomologyOverField k f G p) := by
  have hs : Subsingleton (((moduleGlobalSections X).rightDerived p).obj G) :=
    ModuleCat.subsingleton_of_isZero h
  exact ModuleCat.isZero_iff_subsingleton.mpr hs

/-- **On a proper curve over a field there is an invertible module with `H¹ = 0`.**

A curve is Noetherian, integral and separated of dimension one, so it carries an ample invertible
module `𝒜` by [Stacks, Tag 09ND]; the implication (1) ⟹ (2) of [Stacks, Tag 0B5U] applied to the
structure sheaf gives an exponent `n` beyond which `H¹(X, 𝒪_X ⊗ 𝒜^{⊗ n})` vanishes, and the left
unitor identifies that module with `𝒜^{⊗ n}`. -/
public theorem exists_invertible_isZero_cohomologyOverField_one [IsProper f] [IsCurve k f] :
    ∃ L₀ : X.Modules,
      SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L₀ ∧
        IsZero (cohomologyOverField k f L₀ 1) := by
  have _ : IsNoetherian X :=
    DCAG.HQuasiProjectiveDimensionOne.isNoetherian_of_finiteType_over_field f
  have _ : X.IsSeparated :=
    DCAG.HQuasiProjectiveDimensionOne.isSeparated_of_isSeparated_over_field f
  obtain ⟨A, hA, hample⟩ :=
    AlgebraicGeometry.Scheme.Modules.exists_isAmple_of_topologicalKrullDim_one X
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := f))
  have hOcoh : SheafOfModules.IsCoherent (SheafOfModules.unit X.ringCatSheaf) :=
    SheafOfModules.isCoherent_of_isFiniteLocallyFreeOfRank_of_isCurve k f _ 1
  obtain ⟨n₀, hn₀⟩ :=
    AlgebraicGeometry.Scheme.Modules.hasEventualTwistCohomologyVanishing_of_isAmple A f hample
      (SheafOfModules.unit X.ringCatSheaf) hOcoh
  have hAs : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property A :=
    DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hA
  refine ⟨tensorPowerModule A (n₀ : ℤ), ?_, ?_⟩
  · exact DCAG.SheafOfModules.Invertible.tensorPower_isInvertible X.presheaf
      X.ringCatSheaf.property A (n₀ : ℤ)
  · exact (isZero_cohomologyOverField_of_isZero_rightDerived k f _ 1
      (hn₀ n₀ 1 le_rfl Nat.one_pos)).of_iso
      (cohomologyOverFieldIso k f (λ_ (tensorPowerModule A (n₀ : ℤ))).symm 1)

/-! ### The Euler characteristic of an invertible module -/

/-- The alternating sum of the dimensions of the cohomology of a module on a proper scheme of
dimension at most one is `dim_k H⁰ - dim_k H¹`: everything above degree one vanishes by
[Stacks, Tag 02UZ]. -/
private theorem finsum_alternating_finrank_eq_sub [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (F : X.Modules) :
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f F n) : ℤ))
      = (Module.finrank k (cohomologyOverField k f F 0) : ℤ)
        - (Module.finrank k (cohomologyOverField k f F 1) : ℤ) :=
  finsum_alternating_finrank_cohomologyOverField_eq_sub_of_isZero k f F fun n hn =>
    isZero_cohomologyOverField_of_topologicalKrullDim_le k f F (d := 1) (i := n) hdim hn

/-- **Riemann–Roch as the definition of the degree unfolds it.** On a proper scheme of dimension
at most one over `k`,

`dim_k H⁰(X, ℒ) - dim_k H¹(X, ℒ) = deg(ℒ) + dim_k H⁰(X, 𝒪_X) - g`

for every invertible `ℒ`: the degree is by definition the difference of the two Euler
characteristics, and each of them is cut down to its first two terms by [Stacks, Tag 02UZ]. -/
public theorem finrank_cohomologyOverField_zero_sub_one_eq [IsProper f]
    (hdim : topologicalKrullDim X ≤ 1) (L : X.Modules)
    (hL : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property L) :
    (Module.finrank k (cohomologyOverField k f L 0) : ℤ)
        - (Module.finrank k (cohomologyOverField k f L 1) : ℤ) =
      @invertibleCurveDegree k _ X f _ hdim L hL
        + (Module.finrank k
            (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) : ℤ)
        - (genus f : ℤ) := by
  have hgenus : (genus f : ℤ) = (Module.finrank k
      (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 1) : ℤ) := by
    rw [genus_eq_finrank_structureSheafCohomology,
      (structureSheafCohomologyIsoCohomologyOverField k f 1).toLinearEquiv.finrank_eq]
  have hdef : @invertibleCurveDegree k _ X f _ hdim L hL =
      (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k (cohomologyOverField k f L n) : ℤ)) -
        (∑ᶠ n : ℕ, (-1 : ℤ) ^ n * (Module.finrank k
          (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n) : ℤ)) := rfl
  rw [hdef, finsum_alternating_finrank_eq_sub k f hdim L,
    finsum_alternating_finrank_eq_sub k f hdim (SheafOfModules.unit X.ringCatSheaf), hgenus]
  ring

/-! ### The geometric step: the exact sequence of the zero divisor of a section -/

/-- **The geometric step of [Stacks, Tag 0B90]**, with no hypothesis beyond the source's.

Let `𝒩` and `ℒ` be invertible on a proper integral scheme of dimension at most one over `k`,
with `H¹(X, 𝒩) = 0` and with `ℒ ⊗ 𝒩^{⊗ -1}` having a global section of positive-dimensional
`H⁰`. Then `H¹(X, ℒ) = 0`.

A nonzero global section `s` of `ℳ = ℒ ⊗ 𝒩^{⊗ -1}` is regular because `X` is integral, so
[Stacks, Tag 0C6K] twisted by `𝒩` gives `0 ⟶ 𝒩 ⟶ 𝒩 ⊗ ℳ ⟶ i_* i^*(𝒩 ⊗ ℳ) ⟶ 0` for `i` the
inclusion of the zero scheme `Z(s)`. That zero scheme is finite over `k` ([Stacks, Tag 0AYY]),
hence affine, so the higher cohomology of the coherent module `i^*(𝒩 ⊗ ℳ)` on it vanishes
([Stacks, Tag 01XB]) and so does that of its direct image. The two outer terms therefore force
`H¹(X, 𝒩 ⊗ ℳ) = 0`, and `𝒩 ⊗ ℳ ≅ ℒ`. -/
public theorem isZero_cohomologyOverField_one_of_tensorInverse_section [IsProper f] [IsIntegral X]
    (hdim : topologicalKrullDim X ≤ 1) (N L : X.Modules)
    [hNs : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property N]
    [hNa : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property N]
    [hMa : SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (L ⊗ tensorPowerModule N (-1) : X.Modules)]
    (hN1 : IsZero (cohomologyOverField k f N 1))
    (hpos : 0 < Module.finrank k
      (cohomologyOverField k f (L ⊗ tensorPowerModule N (-1) : X.Modules) 0)) :
    IsZero (cohomologyOverField k f L 1) := by
  have hnoeth : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  set M : X.Modules := (L ⊗ tensorPowerModule N (-1) : X.Modules)
  obtain ⟨s, hs⟩ := exists_section_of_finrank_pos k f M hpos
  have hreg : IsRegularSection X.sheaf.obj X.ringCatSheaf.property s :=
    isRegularSection_of_eval_top_ne_zero M s hs
  obtain ⟨w, hSE⟩ := shortExact_zeroScheme_twist_of_isRegularSection X M s hreg N
  have hfin : IsFinite ((zeroScheme X M (s.eval (op ⊤))).subschemeι ≫ f) :=
    isFinite_zeroScheme_of_eval_top_ne_zero k f hdim M s hs
  have haff : IsAffine (zeroScheme X M (s.eval (op ⊤))).subscheme :=
    isAffine_of_isAffineHom ((zeroScheme X M (s.eval (op ⊤))).subschemeι ≫ f)
  have hnoethZ : IsLocallyNoetherian (zeroScheme X M (s.eval (op ⊤))).subscheme :=
    isLocallyNoetherian_of_isFinite ((zeroScheme X M (s.eval (op ⊤))).subschemeι ≫ f)
  have hMs : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.property M :=
    DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _ hMa
  have hNMs : DCAG.SheafOfModules.IsInvertible X.sheaf.obj X.ringCatSheaf.property
      (N ⊗ M : X.Modules) :=
    DCAG.SheafOfModules.isInvertible_tensorSheaf X.presheaf X.ringCatSheaf.property N M
  have hNMcoh : SheafOfModules.IsCoherent (N ⊗ M : X.Modules) :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isCoherent_of_isInvertible X _
  have hpullcoh : SheafOfModules.IsCoherent
      ((Scheme.Modules.pullback (zeroScheme X M (s.eval (op ⊤))).subschemeι).obj
        (N ⊗ M : X.Modules)) :=
    isCoherent_pullback (zeroScheme X M (s.eval (op ⊤))).subschemeι _
  have hqc : ((Scheme.Modules.pullback (zeroScheme X M (s.eval (op ⊤))).subschemeι).obj
      (N ⊗ M : X.Modules)).IsQuasicoherent :=
    have _ := hpullcoh
    (DCAG.AlgebraicGeometry.CoherentTFAE.isQuasicoherent_isFiniteType_of_isCoherent _).1
  have h3' := isZero_cohomologyOverField_pos_of_isAffine k
    ((zeroScheme X M (s.eval (op ⊤))).subschemeι ≫ f)
    ((Scheme.Modules.pullback (zeroScheme X M (s.eval (op ⊤))).subschemeι).obj
      (N ⊗ M : X.Modules)) 1 Nat.one_pos
  have h3 := h3'.of_iso (cohomologyOverFieldPushforwardIsoOfIsClosedImmersion k
    (zeroScheme X M (s.eval (op ⊤))).subschemeι f
    ((Scheme.Modules.pullback (zeroScheme X M (s.eval (op ⊤))).subschemeι).obj
      (N ⊗ M : X.Modules)) 1).symm
  have hmid := isZero_cohomologyOverField_of_shortExact k f hSE 1 hN1 h3
  exact hmid.of_iso (cohomologyOverFieldIso k f (tensorInverseIso N L) 1).symm

/-! ### A nonsingular closed point of a curve -/

/-- **The underlying space of the reduced closed subscheme on a closed point is a single
point.** The range of its inclusion is the support of the vanishing ideal, which is `{y}`, and
the inclusion is injective. -/
public theorem subsingleton_subscheme_vanishingIdeal {y : X} (hyc : IsClosed ({y} : Set X)) :
    Subsingleton (Scheme.IdealSheafData.vanishingIdeal
      (⟨{y}, hyc⟩ : TopologicalSpace.Closeds X)).subscheme := by
  set D := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hyc⟩ : TopologicalSpace.Closeds X)
  have hrange : Set.range D.subschemeι.base = ({y} : Set X) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal
      (⟨{y}, hyc⟩ : TopologicalSpace.Closeds X)
  have h (a : D.subscheme) : D.subschemeι.base a = y := hrange.subset ⟨a, rfl⟩
  exact ⟨fun a b => D.subschemeι.isClosedEmbedding.injective ((h a).trans (h b).symm)⟩

/-- **The reduced closed subscheme on a closed point is nonempty.** -/
public theorem nonempty_subscheme_vanishingIdeal {y : X} (hyc : IsClosed ({y} : Set X)) :
    Nonempty (Scheme.IdealSheafData.vanishingIdeal
      (⟨{y}, hyc⟩ : TopologicalSpace.Closeds X)).subscheme := by
  set D := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hyc⟩ : TopologicalSpace.Closeds X)
  have hrange : Set.range D.subschemeι.base = ({y} : Set X) :=
    Scheme.IdealSheafData.range_subschemeι_vanishingIdeal
      (⟨{y}, hyc⟩ : TopologicalSpace.Closeds X)
  obtain ⟨z, -⟩ := hrange.symm.subset (Set.mem_singleton y)
  exact ⟨z⟩

/-- **The reduced closed subscheme on a closed point is integral**: it is reduced, and its space
is a nonempty single point, hence irreducible. -/
public theorem isIntegral_subscheme_vanishingIdeal {y : X} (hyc : IsClosed ({y} : Set X)) :
    IsIntegral (Scheme.IdealSheafData.vanishingIdeal
      (⟨{y}, hyc⟩ : TopologicalSpace.Closeds X)).subscheme := by
  set D := Scheme.IdealSheafData.vanishingIdeal (⟨{y}, hyc⟩ : TopologicalSpace.Closeds X)
  have hss : Subsingleton D.subscheme := subsingleton_subscheme_vanishingIdeal hyc
  have hne : Nonempty D.subscheme := nonempty_subscheme_vanishingIdeal hyc
  have hpre : PreirreducibleSpace D.subscheme := by
    refine ⟨fun u v _ _ hu hv => ?_⟩
    obtain ⟨a, -, hau⟩ := hu
    obtain ⟨b, -, hbv⟩ := hv
    exact ⟨a, Set.mem_univ a, hau, by rwa [Subsingleton.elim b a] at hbv⟩
  have _ : IrreducibleSpace D.subscheme := { toNonempty := hne }
  exact isIntegral_of_irreducibleSpace_of_isReduced D.subscheme

/-- **On a scheme integral and proper over an algebraically closed field the ring of global
functions is the base field.** It is a finite-dimensional `k`-algebra ([Stacks, Tag 0BUG] (1))
and a field ([Stacks, Tag 04L2] (1)), hence an algebraic extension of `k`, hence `k` itself. -/
public theorem finrank_globalSections_eq_one [IsAlgClosed k] {Z : Scheme.{u}}
    (g : Z ⟶ Spec (.of k)) [IsProper g] [IsIntegral Z] :
    letI : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
    Module.finrank k Γ(Z, ⊤) = 1 := by
  let : Algebra k Γ(Z, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ g.appTop).hom.toAlgebra
  have hfin : Module.Finite k Γ(Z, ⊤) :=
    DCAG.AlgebraicGeometry.ProperSectionsGeom.moduleFinite_globalSections_of_isProper k g
  have hint : Algebra.IsIntegral k Γ(Z, ⊤) := Algebra.IsIntegral.of_finite k _
  have hbij : Function.Bijective (algebraMap k Γ(Z, ⊤)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  rw [← (AlgEquiv.ofBijective (Algebra.ofId k Γ(Z, ⊤)) hbij).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end AlgebraicGeometry

end
