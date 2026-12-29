/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/BoundedCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImage
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.QuasiCoherent
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.ResolvingDatumUnconditional
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import SchemeTheory.CohomologyOfSchemes.Morphisms.Proper.ProperClosedSubset
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
import Preliminaries.Tags.StacksAttribute

/-!
# A Fourier-Mukai functor and the bounded coherent derived category

Let `S` be a Noetherian scheme, let `X` and `Y` be of finite type over `S` and let
`K ∈ D^b_Coh(𝒪_{X ×_S Y})`. [Stacks, Tag 0FYU] asserts that the Fourier-Mukai functor

`Φ_K : D(𝒪_X) ⟶ D(𝒪_Y)`,  `M ⟼ R pr_{2,*}(L pr_1^* M ⊗^𝐋_{𝒪_{X ×_S Y}} K)`

of [Stacks, Tag 0FYQ] carries `D^b_Coh(𝒪_X)` into `D^b_Coh(𝒪_Y)` as soon as one of four
alternative conditions holds, and that in each of them the support condition is automatic when
`X ⟶ S` is proper.

This file carries the last of those assertions and the part of the argument that is common to
all four conditions; the whole tag, with each of the four conditions, is
`AlgebraicGeometry.fourierMukai_derivedCategoryBBounded` in
`Scheme/DerivedCategoriesOfVarieties/FourierMukai/BoundedCoherentConditions.lean`.

The source proof runs as follows. Write `T = L pr_1^* M ⊗^𝐋_{𝒪_{X ×_S Y}} K`, so that
`Φ_K(M) = R pr_{2,*} T`. The object `T` is pseudo-coherent, by [Stacks, Tag 09U7] for the
derived pullback and [Stacks, Tag 09J3] for the derived tensor product, hence has coherent
cohomology sheaves by [Stacks, Tag 08E8], `X ×_S Y` being locally Noetherian. The supports of
its cohomology sheaves are proper over `Y`. Granted a bound below on `T`, which is what each of
the four conditions is used to produce, [Stacks, Tag 08E2] applied to
`pr₂ : X ×_S Y ⟶ Y` then puts `R pr_{2,*} T` in `D^b_Coh(𝒪_Y)`.

## Main results

* `AlgebraicGeometry.isProperOver_of_isProper`: over a proper morphism every closed subset of
  the source is proper over the target.

## Implementation notes

*The model of the derived categories.* Everything is read at
`CategoryTheory.HasDerivedCategory.standard`, which `AlgebraicGeometry.fourierMukai` and
[Stacks, Tag 08E2] are both stated at; the priority of the local instance selects it over the
locally small model arriving with the imports.

*What the two main statements take as hypotheses, and why.*

The hypothesis `haff` is
`AlgebraicGeometry.ProperCoherentImage.HigherDirectImageIsCoherentOverAffineBase`, the named
`Prop` this library carries for [Stacks, Tag 02O5]. It is what this library's form of
[Stacks, Tag 08E2] takes, and it is passed straight through.

The hypothesis `hGE` is a bound below on `L pr_1^* M ⊗^𝐋 K`. The source reduces all four
conditions of the tag to exactly this — "Hence in each case it suffices to prove that this
tensor product is bounded below" — and each condition is a different way of producing it:
condition (1) assumes finite Tor dimension of `K` over `pr_1^{-1}𝒪_X` outright, conditions (2),
(3) and (4) each derive that finite Tor dimension and then quote condition (1). So `hGE` is the
case distinction of the tag, not its conclusion; the statements below are the content shared by
the four cases, with the case distinction left as a hypothesis.

Everything else the source's argument uses is discharged. The bound above on the tensor product,
which is the other half of what [Stacks, Tag 08E2] consumes, comes from right t-exactness of the
derived pullback (`isLE_fourierMukaiPullback`, proved here from a K-flat strictly bounded above
representative) and right t-exactness of the derived tensor product of [Stacks, Tag 06YU].

*The two spellings of the derived direct image.* `AlgebraicGeometry.fourierMukaiPushforward` is
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward` and
`AlgebraicGeometry.derivedPushforwardModules`, which [Stacks, Tag 08E2] is stated with, is
`AlgebraicGeometry.RingedSpace.derivedPushforward`; the two are the same total right derived
functor of the same degreewise pushforward, so the conclusion of the tag is read directly
against `Φ_K`.

## References

* [Stacks Project, Tag 0FYU](https://stacks.math.columbia.edu/tag/0FYU)
* [Stacks Project, Tag 0FYQ](https://stacks.math.columbia.edu/tag/0FYQ)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 08E8](https://stacks.math.columbia.edu/tag/08E8)
* [Stacks Project, Tag 09U7](https://stacks.math.columbia.edu/tag/09U7)
* [Stacks Project, Tag 09J3](https://stacks.math.columbia.edu/tag/09J3)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
* [Stacks Project, Tag 06YS](https://stacks.math.columbia.edu/tag/06YS)
* [Stacks Project, Tag 0CYN](https://stacks.math.columbia.edu/tag/0CYN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.ProperSupportCoherent

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Closed subsets of the source of a proper morphism -/

/-- **Every closed subset of the source of a proper morphism is proper over the target.** The
reduced induced closed subscheme on such a subset maps to the source by a closed immersion,
which is proper, and a composition of proper morphisms is proper. -/
theorem isProperOver_of_isProper {Z W : Scheme.{u}} (p : Z ⟶ W) [IsProper p] (T : Closeds Z) :
    IsProperOver p T := by
  change IsProper ((Scheme.IdealSheafData.vanishingIdeal T).subschemeι ≫ p)
  infer_instance

end AlgebraicGeometry

end
