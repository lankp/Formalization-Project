/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/PerfectHomomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeTorAmplitudeBaseChange
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatOpcycles

/-!
# A blowup for a homomorphism of perfect modules of Tor dimension at most one

Let `X` be a scheme and `φ : ℱ ⟶ 𝒢` a homomorphism of perfect `𝒪_X`-modules of Tor dimension at
most one which vanishes on a scheme-theoretically dense open `U ⊆ X`. Stacks tag 0ESV produces a
`U`-admissible blowup `b : X' ⟶ X` after which the kernel, the image and the cokernel of `b^*φ`
are again perfect `𝒪_{X'}`-modules of Tor dimension at most one.

The source's proof is three steps. The two-term object `(ℱ ⟶ 𝒢)` of `D(𝒪_X)` — the cone of
`φ[0]` — is perfect by tag 08CR, and its restriction to `U` vanishes, so tag 0ESQ supplies a
`U`-admissible blowup on which every cohomology module of its derived pullback is perfect of Tor
dimension at most one. Tag 0ESS identifies the derived pullbacks of `ℱ[0]` and `𝒢[0]` along that
blowup with the ordinary ones, which turns the long exact cohomology sequence of the pulled-back
cone into the statement that its `H^{-1}` is the kernel of `b^*φ` and its `H^0` the cokernel.
Finally the image is the kernel of the cokernel, so it is perfect of Tor dimension at most one by
tag 08CR and the long exact sequences of the two short exact sequences it sits in.

## Main results

* Stacks tag 0ESV itself is
  `AlgebraicGeometry.exists_admissibleBlowup_isPerfectTorLEOne_ker_im_coker`, proved without any
  carried hypothesis in `StacksFrontier.AlgebraicGeometry.Blowup.PerfectHomomorphismFittingBlowup`.

## Implementation notes

**Tag 0ESQ is carried.** The one input of the source's proof that this repository does not have is
tag 0ESQ, the blowup that makes every cohomology module of the derived pullback of a perfect
complex perfect of Tor dimension at most one. It was therefore carried as the explicit hypothesis
`hESQ` of a conditional form of tag 0ESV, now superseded by the unconditional
`AlgebraicGeometry.exists_admissibleBlowup_isPerfectTorLEOne_ker_im_coker`; `hESQ` was phrased
entirely in notions this repository already has: for every perfect `E ∈ D(𝒪_X)` all of whose
cohomology on the scheme-theoretically dense open `U` vanishes, there is a quasi-coherent ideal
sheaf `I` on `X`, cutting out a closed subscheme of finite presentation supported away from `U`,
such that every `H^i(Lb^*E)` is perfect of Tor dimension at most one for the blowup
`b = blowUpToBase I`. Two remarks on that shape.

* It is tag 0ESQ at the rank function `r = 0`: the tag's hypothesis is that `H^i(E|_U)` is finite
  locally free of *constant rank* `r_i`, and a finite locally free module of rank `0` is the zero
  module, which is how the vanishing is written here. Specializing the rank is a *weakening* of
  the hypothesis, so the theorem below is correspondingly stronger than one assuming the tag in
  full.
* The blowup is presented as `blowUpToBase I` rather than as an abstract
  `U`-admissible blowup. That is what the source's proof of tag 0ESQ produces — it blows up the
  product of the Fitting ideal sheaves of `E` — and `DCAG.Blowup.isAdmissibleBlowup_iff`
  turns it into `U`-admissibility, which is what the conclusion asserts. It is needed because tag
  0ESS is available in this repository only at `blowUpToBase I`
  (`AlgebraicGeometry.isIso_derivedPullbackComparison_blowUpToBase`), not at every morphism
  isomorphic to it, and tag 0ESS is the second ingredient of the source's proof.

Every other hypothesis of the source is consumed: `hU` and `hFU`, `hGU` discharge the hypotheses
of `hESQ`, perfectness of `ℱ` and `𝒢` gives perfectness of the cone by tag 08CR, and the Tor
dimension bounds on `ℱ` and `𝒢` feed tag 0ESS and the Tor amplitude of the image. Nothing about
the conclusion is assumed: `hESQ` speaks about the cohomology modules of a derived pullback, and
turning those into the kernel, image and cokernel of `b^*φ` is the content of tag 0ESV.

**Vocabulary.** `Lf^*` is
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback`, the derived pullback of tag
06YJ, and `f^*` is `RingedSpaceModuleAdjunction.modulePullback`; both are taken at the morphism of
ringed spaces underlying a morphism of schemes, which is the spelling tags 0ESS and 0ESQ are
stated at in this repository. `H^i` is `DerivedCategory.homologyFunctor`, admissibility of a blowup
is `DCAG.Blowup.IsAdmissibleBlowup` (tag 080K) and scheme-theoretic density is
`AlgebraicGeometry.Scheme.Opens.IsSchemeTheoreticallyDense` (tag 01RB). The image is
`CategoryTheory.Abelian.image`, which *is* the source's "kernel of the cokernel".

## References

* [Stacks Project, Tag 0ESV](https://stacks.math.columbia.edu/tag/0ESV)
* [Stacks Project, Tag 0ESQ](https://stacks.math.columbia.edu/tag/0ESQ)
* [Stacks Project, Tag 0ESS](https://stacks.math.columbia.edu/tag/0ESS)
* [Stacks Project, Tag 08CR](https://stacks.math.columbia.edu/tag/08CR)
* [Stacks Project, Tag 08CM](https://stacks.math.columbia.edu/tag/08CM)
* [Stacks Project, Tag 08CG](https://stacks.math.columbia.edu/tag/08CG)
* [Stacks Project, Tag 09UA](https://stacks.math.columbia.edu/tag/09UA)
* [Stacks Project, Tag 080K](https://stacks.math.columbia.edu/tag/080K)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open StrictlyPerfect RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.AlgebraicGeometry.TopDegreeBaseChange

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-! ### The derived pullback of a module placed in degree zero -/

section SingleModule

variable {Y Z : RingedSpace.{u, u}} (f : Y ⟶ Z)

/-- **The canonical map `Lf^*(ℳ[d]) ⟶ (f^*ℳ)[d]` is invertible as soon as the derived-pullback
comparison is invertible at the single complex on `ℳ`.** Three of the four factors of
`DCAG.AlgebraicGeometry.TopDegreeBaseChange.derivedToOrdinaryPullbackSingle` are components of
natural isomorphisms; the fourth is that comparison. -/
theorem isIso_derivedToOrdinaryPullbackSingle (M : SheafOfModules.{u} (structureSheafRing Z))
    (d : ℤ) (h : IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient (SheafOfModules.{u} (structureSheafRing Z))
        (ComplexShape.up ℤ)).obj
        ((CochainComplex.singleFunctor (SheafOfModules.{u} (structureSheafRing Z)) d).obj M)))) :
    IsIso (derivedToOrdinaryPullbackSingle f M d) := by
  have h' : IsIso ((derivedPullbackComparison f).app
      ((HomotopyCategory.singleFunctor (SheafOfModules.{u} (structureSheafRing Z)) d).obj M)) := h
  unfold DCAG.AlgebraicGeometry.TopDegreeBaseChange.derivedToOrdinaryPullbackSingle
  infer_instance

end SingleModule

end AlgebraicGeometry

end
