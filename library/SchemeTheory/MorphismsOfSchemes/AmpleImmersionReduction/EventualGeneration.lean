/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/EventualGeneration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackRatio.Comparison
public import SchemeTheory.MorphismsOfSchemes.AmpleImmersionReduction.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleQuasiAffinePullback.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjective.AffineBase
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf

/-!
# Stacks Tags 01VS and 01VT on two named inputs

[Stacks, Tag 01VS] is reduced in
`library/SchemeTheory/MorphismsOfSchemes/AmpleImmersionReduction/Basic.lean` to **four** named
conditions:
`DCAG.AmpleImmersionReduction.TwistPullback`,
`DCAG.AmpleImmersionReduction.ChartImmersion`,
`DCAG.AmpleEventualGeneration.IsEventuallyFinGenPowers` and
`DCAG.AmpleImmersionReduction.TwistPassage`. **Two of the four are theorems**, and this
file uses that:

* `TwistPullback f` is a *theorem*, for every `f : X ⟶ S`. It is
  `DCAG.TwistPullbackChart.twistPullback_of_atUniverse` applied to
  `DCAG.TwistPullbackPinned.twistPullbackAtUniverse`, which is unconditional. The reduction in
  `./Basic.lean` carries it as a hypothesis, and the documentation of
  `library/SchemeTheory/ConstructionsOfSchemes/TwistPullbackChart/Basic.lean`
  still records the absolute form as "**not** proved"; both predate the proof.
* `IsEventuallyFinGenPowers X L` follows from the ampleness hypothesis that Tag 01VS already
  assumes, by `DCAG.AmpleLocalGeneration.isEventuallyFinGenPowers_of_isAmple`, which is also
  unconditional. It is an input of the four-way reduction only because that reduction is stated as
  an implication between named conditions rather than as a proof of
  `DCAG.AmpleProjectiveImmersion.ImmersionTwistGap`; moving the discharge inside the implication
  is all that is needed, since `ImmersionTwistGap` *is* an implication out of ampleness.

So Tag 01VS costs two conditions, `ChartImmersion` and `TwistPassage`, and [Stacks, Tag 01VT] —
which `DCAG.ProjectiveSpace.tfae_of_immersionTwistGapUniform` already carries on Tag 01VS alone
— costs the same two, with **no Stacks tag among its hypotheses**.

## Main results

* `DCAG.AmpleImmersionReduction.twistPullback`: **`TwistPullback f` for every `f`**, with no
  hypothesis — the hypothesis of the four-way reduction, discharged.

## What is not done

**The two remaining inputs are not proved, and neither of them is Tag 01VS.**

* `DCAG.AmpleImmersionReduction.ChartImmersion` — steps 2 and 4 of the source: some positive
  power of `L` carries a generating family whose pinned morphism to `ℙⁿ_S` is an immersion. This is
  where the finite-type hypothesis is spent. **It is a gap in this library's own machinery, not a
  missing Stacks tag.** Of the four things the docstring of `./Basic.lean` records it as owing, the
  first two are available:

  - the finite-type algebra generators of [Stacks, Tag 01T2] are
    `AlgebraicGeometry.locallyOfFiniteType_iff`, the `mk_iff` lemma of the class, which carries the
    Tag 01T2 attribute at
    `StacksFrontier/AlgebraicGeometry/FiniteTypeClosedInFinitePresentation/QuasiAffine.lean:69`
    under the key `"(1) implies (2) and conversely"` — exactly the clause of the tag that is wanted;
  - the refinement of the cover so that each chart maps into an affine open of `S` is
    `DCAG.AmpleChartsOverBase.exists_generating_family_over_of_isAmple`
    (`../AmpleChartsOverBase/Basic.lean:125`), from ampleness alone, which produces step 1's family
    in one degree together with `∀ i, ∃ V, IsAffineOpen V ∧ nvCover s i ≤ f ⁻¹ᵁ V`;
    `exists_generating_hom_over_of_isAmple` (ibid. 215) adds the pinned morphism, and
    `exists_generating_family_finiteType_of_isAmple` (ibid. 192) adds the Tag 01T2 finite-type
    clause on each chart. The claim in `./Basic.lean` that this is unavailable is argued there from
    `DCAG.SectionExtension.exists_common_degree_affine_cover` having no base scheme in its
    signature, which is true of *that* declaration and not of the base clause, which
    `AmpleChartsOverBase` supplies separately.

  Two things are genuinely missing, and the first is the load-bearing one:

  - **the equalisation of the degrees.** Every degree-equalisation lemma in the library equalises
    degrees of *covering* sections while preserving their nonvanishing loci —
    `DCAG.FinGenFromCover.exists_common_degree_family` (`../FinGenFromCover/Powers.lean:148`),
    `DCAG.AmpleAffineAvoidance.exists_common_degree` and
    `DCAG.SectionExtension.exists_common_degree_affine_cover`. None equalises against the
    *numerators* that [Stacks, Tag 01PW] returns, and
    `DCAG.SectionExtension.isSectionRatio_of_isAmple` (`../SectionExtension/Ample.lean:502`)
    returns a denominator of uncontrolled degree rather than a power of `sᵢ`. Nothing anywhere
    relates `DCAG.ProjectiveFromSections.chartRatio` to an `Algebra.adjoin` generating set.
  - **the identification of the chart restriction with a ring map.** The chartwise datum that
    `DCAG.AmpleImmersionReduction.isImmersion_of_isImmersion_standardChart` (`./Charts.lean:228`)
    consumes must be produced for the *pinned* `p`, and
    `../ChartImmersionAssembly/Basic.lean:100-105` records the handle as
    `DCAG.SectionsToProjectiveSpace.resLE_toProjectiveSpaceAtUniverse`, which exists but is not
    applied there.

  Apart from that input, the passage from chart surjectivity to `IsImmersion p` is **present**, and
  as an equivalence: `./Charts.lean:174,228,266` and
  `../ChartImmersionAssembly/Basic.lean:229,245`; the one-chart ring-level case upgraded to algebra
  generation is `../ChartImmersionAssembly/Basic.lean:290`.
  `DCAG.QuasiProjectiveChartRoute.chartImmersion_of_isImmersion` proves the whole condition when
  `f` is itself an immersion, so it is not an implication from a false hypothesis.
* `DCAG.AmpleImmersionReduction.TwistPassage` — steps 6 and 7, the Segre passage, one degree at a
  time. [Stacks, Tag 01WD] itself is formalized (`DCAG.AlgebraicGeometry.SegreProdIso` and
  `DCAG.AlgebraicGeometry.Segre.ChartSurjective` carry the attribute), but what the passage needs
  is the *twist* along the Segre embedding, `DCAG.ChartImmersionAssembly.SegreTwist`, which
  strengthens Tag 01WD by one clause and is not proved;
  `library/SchemeTheory/MorphismsOfSchemes/ExternalTensorPullback/Basic.lean` describes what lies
  between the two.

**No Tag 01VS or Tag 01VT attribute is attached, and none may be.** Both statements below carry
hypotheses their sources do not, so the covering-set rule withholds the labels. `./Basic.lean`
records that the Tag 01VS attribute belongs on its own final declaration once its inputs are
proved; that is still the right place, and the number of inputs is now two.

**`DCAG.ProductFamilyTwist.EventuallyGeneratesStalksPowers` is not discharged here**, but it is
discharged: it asks for a family `Fin (m + 1) → Γ(L ^⊗ d, ⊤)` satisfying
`DCAG.ProjectiveFromSections.GeneratesStalks`, whereas `IsEventuallyFinGenPowers` asks for a
`SheafOfModules.GeneratingSections` with a finite index, and the passage from the second predicate
to the first is `DCAG.StalkwiseGeneration.exists_generatesStalks_of_isFinGen`
(`library/SchemeTheory/PropertiesOfSchemes/StalkwiseGeneration/Basic.lean`). It is not a Stacks tag:
the
mathematics is that an epimorphism out of a finite free module is exactly a finite family of
global sections spanning every stalk, which `AlgebraicGeometry.generates_iff_stalkwise_generates`
states and `DCAG.AmpleLocalGeneration.isFinGenOn_of_isFinGen` packages, together with the
rewriting of each coefficient from the `RingCat` stalk into `𝒪_{X,x}` and the reindexing of a
finite type onto `Fin (m + 1)` by padding with the zero section. So the parallel route of
`library/SchemeTheory/MorphismsOfSchemes/ProductFamilyTwist/Basic.lean` carries Tag 01VS with no
named
input, as `DCAG.StalkwiseGeneration.exists_immersion_projectiveSpaceOver_of_isAmple`.

**Conditions (3) and (4) of Tag 01VT are statable but not linkable.** The claim recorded in
`library/SchemeTheory/MorphismsOfSchemes/AmpleAffineBaseTFAE/Basic.lean` and in
`library/SchemeTheory/MorphismsOfSchemes/VeryAmplePowersUniformDegree/Basic.lean`
that the projective bundle
`𝐏(E)` "has no library form in this repository", so that [Stacks, Tag 01VM] cannot be written down,
is **false**: `DCAG.VeryAmpleTwist.IsRelativelyVeryAmple`
(`../RelativeVeryAmpleTwist/DegreeOne.lean`) carries the Tag 01VM attribute, and everything it
quantifies over is constructed — `DCAG.SymGraded.schemeProjectiveBundle` for the bundle and
`DCAG.VeryAmpleTwist.twistOne` for `𝒪_{𝐏(E)}(1)`, whose invertibility is an instance.

What blocks the six-way equivalence is therefore not the statement but the two implications the
source gets from "`ℙⁿ_S` is a projective bundle over `S`" (Constructions, Lemma 27.21.5), namely
(5) ⟹ (3) and (6) ⟹ (4). **That lemma is [Stacks, Tag 01OE], and it is formalized**, in both halves:
`DCAG.SymGraded.projectiveBundleIsoProjectiveSpace` is the isomorphism `𝐏(𝒪_X^{n+1}) ≅ ℙⁿ_X` and
`DCAG.SymGraded.projectiveBundleIsoProjectiveSpace_hom_comp_fst` says it is an isomorphism *over*
`X`; both carry the Tag 01OE attribute
(`../SheafSymmetricAlgebra/ProjectiveSpaceMorphism.lean:633,644`), and
`DCAG.QuasiProjective.HProjective` already uses the pair to move an immersion into `ℙⁿ_S` across
to the bundle, which is the shape (5) ⟹ (3) needs. The comparison of `polyAlgebra` with `Sym` in
`../ProjPolynomialSections/Polynomial.lean` is not bridged, but Tag 01OE does not go through it.

The one thing still missing is the **twist** along that isomorphism: that it carries
`DCAG.AmpleProjectiveImmersion.projectiveSpaceTwistingSheaf n S` to
`DCAG.VeryAmpleTwist.twistOne` of the free module. No declaration asserts it — there is no
mention of any twist anywhere in `../SheafSymmetricAlgebra/` — and it is a side condition rather
than a tag of its own, being the degree-one twist comparison of [Stacks, Tag 01NO] and
[Stacks, Tag 01O4] transported along an isomorphism that is already proved. The remaining
implication (3) ⟹ (2) is [Stacks, Tag 01VN] and is available as
`DCAG.VeryAmpleTwist.isRelativelyAmple_of_isRelativelyVeryAmple`, on the named premise
`DCAG.ProjectiveChartBasis.ProjOneBasisClause`.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01VT](https://stacks.math.columbia.edu/tag/01VT)
* [Stacks Project, Tag 01VM](https://stacks.math.columbia.edu/tag/01VM)
* [Stacks Project, Tag 01VN](https://stacks.math.columbia.edu/tag/01VN)
* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
* [Stacks Project, Tag 01T2](https://stacks.math.columbia.edu/tag/01T2)
* [Stacks Project, Tag 01WD](https://stacks.math.columbia.edu/tag/01WD)
* [Stacks Project, Tag 01OE](https://stacks.math.columbia.edu/tag/01OE)
* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.Ample DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.AmpleImmersionReduction

/-! ### The twist half of Tag 01NE is a theorem -/

/-- **`DCAG.AmpleImmersionReduction.TwistPullback f`, for every `f : X ⟶ S`, with no
hypothesis.** The morphism pinned on the charts by a generating family of global sections of an
invertible `M` pulls the hyperplane sheaf of `ℙⁿ_S` back to `M`.

`DCAG.TwistPullbackChart.twistPullback_of_atUniverse` reduces this to the base-free form
`DCAG.TwistPullbackChart.TwistPullbackAtUniverse`, and that form is proved unconditionally as
`DCAG.TwistPullbackPinned.twistPullbackAtUniverse`. So the first of the four named inputs of
`DCAG.AmpleImmersionReduction.immersionTwistGap_of_chartImmersionTwist` is not an input. -/
theorem twistPullback {X S : Scheme.{u}} (f : X ⟶ S) : TwistPullback f :=
  DCAG.TwistPullbackChart.twistPullback_of_atUniverse
    DCAG.TwistPullbackPinned.twistPullbackAtUniverse f

end DCAG.AmpleImmersionReduction

end
