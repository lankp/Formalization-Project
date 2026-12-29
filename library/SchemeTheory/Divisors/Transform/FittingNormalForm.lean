/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/Transform/FittingNormalForm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import SchemeTheory.Divisors.Admissible
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.AffineBlowupLift.Chart
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Preliminaries.SheavesOfModules.Flat.Stalk
public import Preliminaries.CohomologyOnSites.KFlat.BoundedAboveFlatComplexes
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PerfectDerivedPullback
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.DerivedPullback
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.Divisors.Transform.FittingKernel
public import SchemeTheory.Divisors.Transform.TwoTermResolution
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBaseChange
public import Preliminaries.CohomologyOfSheaves.FinitePresentationDegreeMinusOne
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleComparison
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.RelativeMayerVietoris.OpenImmersionPullback

/-!
# Normal form of a module of constant rank on a dense open after blowing up its Fitting ideal

Let `ℱ` be a perfect `𝒪_X`-module of Tor dimension at most one on a scheme `X` which is finite
locally free of constant rank `r` on a scheme-theoretically dense open `U ⊆ X`. Blowing up the
`r`-th Fitting ideal of `ℱ` produces a `U`-admissible blowup `b : X' ⟶ X` together with a
canonical short exact sequence

`0 ⟶ 𝒦 ⟶ b^*ℱ ⟶ 𝒬 ⟶ 0`

in which `𝒬` is the strict transform of `ℱ`, finite locally free of rank `r`, and `𝒦` is finitely
presented, perfect, of Tor dimension at most one, and vanishes over `U`. This is Stacks tag 0EST.

The blowup is taken in the spelling of tag 0ESN, namely as the base change
`DCAG.StrictTransform.baseChange (𝟙 X) (blowUpToBase I)` of the blowup along the identity of
`X`, with structure morphism the first projection; that is the scheme the strict transform of a
module lives on.

## Main results

Part (4) of tag 0ESN assumes less than tag 0EST does: it asks only that `ℱ` be finitely
presented, and it is about the blowup of the Fitting ideal specifically. Nothing in this file
states it at those hypotheses; the four declarations that do are in
`StacksFrontier/AlgebraicGeometry/Blowup/Transform/FittingPerfectTransform.lean`, proved from the
globalized resolution of tag 0F7M rather than from tag 0ESS. Two of them,
`AlgebraicGeometry.isPerfect_strictTransformKernel_of_isFinitePresentation` and
`AlgebraicGeometry.hasTorAmplitude_strictTransformKernel_of_isFinitePresentation`, generalize the
two about the kernel proved here.

The first section proves, for a morphism of ringed spaces whose module pullback preserves
homology, that the comparison `Lf^*K ⟶ f^*K` of tag 06YJ is invertible at every complex, hence
that perfectness and Tor amplitude of a module in degree `0` pass to the ordinary pullback. Those
statements are about an arbitrary such morphism, not about a blowup; they are here because the
only consumer is the transport below.

## Implementation notes

**The two spellings of the blowup.** Tag 0ESN is formalized in the base-change spelling: the
structure morphism of the blowup there is `CategoryTheory.Limits.pullback.fst (𝟙 X) (blowUpToBase
I)`, whereas tag 0ESS (`AlgebraicGeometry.isPerfect_modulePullback_blowUpToBase`) and
`AlgebraicGeometry.isAdmissibleBlowup_fittingIdeal` are about `AlgebraicGeometry.blowUpToBase I`
itself. The two differ by precomposition with `CategoryTheory.Limits.pullback.snd (𝟙 X)
(blowUpToBase I)`, which is an isomorphism because the other leg is an identity
(`CategoryTheory.Limits.pullback_snd_iso_of_left_iso`). For admissibility that costs nothing:
`DCAG.Blowup.IsAdmissibleBlowup.comp_iso` records that the predicate of tag 080K, which
exposes its isomorphism with the blowup, is insensitive to precomposition with an isomorphism.
For perfectness and Tor amplitude it costs the first section, because the two predicates are
stated of a derived object and have to be carried along a derived pullback.

**Why the comparison morphism is invertible for an exact pullback.** The pullback along an
isomorphism is an equivalence
(`DCAG.Cohomology.modulePullbackIso_isEquivalence`), hence exact, hence
preserves homology. For any such morphism, resolve a complex by a K-flat one
(`DCAG.Cohomology.KFlatDerivedPullback.exists_kFlatResolution`); the comparison is invertible
on a K-flat complex by tag 06YJ, and the resolution stays a quasi-isomorphism after pullback
precisely because pullback preserves homology, so
`AlgebraicGeometry.derivedPullbackComparison_isIso_of_quasiIso` transfers invertibility.

**Perfectness of the kernel.** The short exact sequence gives a distinguished triangle
`𝒦 ⟶ b^*ℱ ⟶ 𝒬 ⟶ 𝒦[1]` (`CategoryTheory.ShortComplex.ShortExact.singleTriangle`); `b^*ℱ` is
perfect by the transport above and `𝒬` is perfect because it is finite locally free
(`AlgebraicGeometry.isPerfect_singleFunctor_of_isFiniteLocallyFree`), so tag 08CR for the first
vertex applies.

**Tor dimension of the kernel.** The same triangle, with `b^*ℱ` of Tor amplitude in `[-1, 0]`
and `𝒬` flat, puts `𝒦` in Tor amplitude `[-1, 1]` by tag 08CJ (3). The degree `1` is removed by
right t-exactness of the derived tensor product: a module in degree `0` tensored with a module in
degree `0` lies in `D^{≤ 0}` (`DCAG.DerivedTensor.RingedSite.isLE_derivedTensorProduct`).

## References

* [Stacks Project, Tag 0EST](https://stacks.math.columbia.edu/tag/0EST)
* [Stacks Project, Tag 0ESN](https://stacks.math.columbia.edu/tag/0ESN)
* [Stacks Project, Tag 0ESS](https://stacks.math.columbia.edu/tag/0ESS)
* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 08CJ](https://stacks.math.columbia.edu/tag/08CJ)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.PerfectComplexes DCAG.Cohomology.TorAmplitude

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Blowup

/-- Being a `U`-admissible blowup is insensitive to precomposition with an isomorphism: the
predicate of tag 080K exposes an isomorphism of the source with the blowup of the centre, and the
two isomorphisms compose. -/
theorem IsAdmissibleBlowup.comp_iso {X X' X'' : AlgebraicGeometry.Scheme.{u}} {U : X.Opens}
    {f : X' ⟶ X} (h : IsAdmissibleBlowup U f) (e : X'' ≅ X') :
    IsAdmissibleBlowup U (e.hom ≫ f) := by
  obtain ⟨I, hfp, hdisj, e', he⟩ := h
  exact ⟨I, hfp, hdisj, e ≪≫ e', by rw [Iso.trans_hom, Category.assoc, he]⟩

end DCAG.Blowup

namespace AlgebraicGeometry

/-! ### The blowup in the base-change spelling -/

section Blowup

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The second projection of the base change of the blowup along the identity of `X` is an
isomorphism of sheaved spaces: it is an isomorphism of schemes because the other leg is an
identity, and the forgetful functor to sheaved spaces carries isomorphisms to isomorphisms. -/
theorem isIso_toShHom_pullback_snd_blowUpToBase :
    IsIso ((pullback.snd (𝟙 X) (blowUpToBase I)).toLRSHom.toShHom) := by
  have h : IsIso (pullback.snd (𝟙 X) (blowUpToBase I)) := by
    change IsIso (pullback.snd (𝟙 X) (show _ ⟶ X from blowUpToBase I))
    infer_instance
  have := h
  exact inferInstanceAs (IsIso ((Scheme.forgetToLocallyRingedSpace ⋙
    LocallyRingedSpace.forgetToSheafedSpace).map (pullback.snd (𝟙 X) (blowUpToBase I))))

/-- Module pullback along the second projection of the base change of the blowup along the
identity preserves homology: that projection is an isomorphism, so its module pullback is an
equivalence, hence exact. -/
instance preservesHomology_modulePullback_snd_blowUpToBase :
    (modulePullback ((pullback.snd (𝟙 X) (blowUpToBase I)).toLRSHom.toShHom)
      ).PreservesHomology := by
  have := isIso_toShHom_pullback_snd_blowUpToBase I
  have he : (modulePullback
      (asIso ((pullback.snd (𝟙 X) (blowUpToBase I)).toLRSHom.toShHom)).hom).IsEquivalence :=
    DCAG.Cohomology.modulePullbackIso_isEquivalence _
  have := he
  have : PreservesFiniteLimits (modulePullback
      ((pullback.snd (𝟙 X) (blowUpToBase I)).toLRSHom.toShHom)) := inferInstance
  have hc : PreservesColimits (modulePullback
      ((pullback.snd (𝟙 X) (blowUpToBase I)).toLRSHom.toShHom)) :=
    Adjunction.leftAdjoint_preservesColimits (modulePullbackPushforwardAdjunction _)
  have := hc
  have : PreservesFiniteColimits (modulePullback
      ((pullback.snd (𝟙 X) (blowUpToBase I)).toLRSHom.toShHom)) := inferInstance
  exact Functor.preservesHomologyOfExact _

end Blowup

end AlgebraicGeometry

end
