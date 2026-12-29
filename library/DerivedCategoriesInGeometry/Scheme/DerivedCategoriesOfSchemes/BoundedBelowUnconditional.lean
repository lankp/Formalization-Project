/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/BoundedBelowUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowDerivedDirectImage
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The derived direct image of a bounded below coherent complex with proper support

Let `S` be a Noetherian scheme, let `f : X ⟶ S` be a morphism locally of finite type and let `E`
be an object of `D^+_Coh(𝒪_X)` such that the support of every `H^i(E)` is proper over `S`. Then
`Rf_*E` is an object of `D^+_Coh(𝒪_S)`. This is [Stacks, Tag 0D0B], with no hypothesis.

`Scheme/DerivedCategoriesOfSchemes/BoundedBelowDerivedDirectImage.lean` runs
the source's argument — apply `Rf_*` to the truncation triangle at each degree, use left
`t`-exactness to kill the third vertex and read off `H^n(Rf_*E) ≅ H^n(Rf_*τ_{≤n}E)`, then the
dévissage of [Stacks, Tag 08E2] on the bounded complex `τ_{≤n}E` — leaving [Stacks, Tag 02O5] as
the single hypothesis `haff`, in the named form
`AlgebraicGeometry.ProperCoherentImage.HigherDirectImageIsCoherentOverAffineBase`. That
hypothesis is a theorem:
`AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherentOverAffineBase` asserts
exactly the coherence of the higher direct images of a coherent module along a proper morphism to
an affine locally Noetherian base, with no hypothesis of its own. This file composes the two.

## Main results

* `derivedCategoryBPlus_derivedPushforward_of_properSupp`, in the namespace
  `DCAG.AlgebraicGeometry.ProperSupportCoherent`: **[Stacks, Tag 0D0B]**, with no hypothesis.

## Implementation notes

The discharge happens in a module of its own, as it does for [Stacks, Tag 08DS] in
`StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/Unconditional.lean`, because
`AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherentOverAffineBase` is proved by
dévissage over Chow's lemma, a development independent of the truncation argument above. The
import cone of Chow's lemma contributes a competing `CategoryTheory.HasDerivedCategory` instance,
so the precedence of the standard model is raised here, exactly as it is there, to keep the
statements below in the same derived category as the ones they consume.

## References

* [Stacks Project, Tag 0D0B](https://stacks.math.columbia.edu/tag/0D0B)
* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **[Stacks, Tag 0D0B].** Let `S` be a Noetherian scheme, let `f : X ⟶ S` be a morphism of
schemes which is locally of finite type and let `E` be an object of `D^+_Coh(𝒪_X)` such that the
support of `H^i(E)` is proper over `S` for all `i`. Then `Rf_*E` is an object of `D^+_Coh(𝒪_S)`.

This is `derivedCategoryBPlus_derivedPushforward_of_isProperOver_supp` with its appeal to
[Stacks, Tag 02O5] supplied by
`AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherentOverAffineBase`, a
theorem. -/
@[stacks 0D0B,
  ega "III 3.2.1" "Noetherian target",
  ega "III 3.2.4" "special case",
  ega "III 4.1.10" "more general"]
theorem derivedCategoryBPlus_derivedPushforward_of_properSupp [IsNoetherian S]
    [LocallyOfFiniteType f] (E : DerivedCategory X.Modules)
    (hE : DerivedCategoryB.derivedCategoryBPlus (fun M : X.Modules => M.IsCoherent) E)
    (hsupp : ∀ j : ℤ, IsProperOver f
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E),
        @SheafOfModules.isClosed_supp _ _ _ (hE.2 j).isFiniteType⟩) :
    DerivedCategoryB.derivedCategoryBPlus (fun N : S.Modules => N.IsCoherent)
      ((derivedPushforwardModules f).obj E) :=
  derivedCategoryBPlus_derivedPushforward_of_isProperOver_supp f E hE hsupp
    _root_.AlgebraicGeometry.ProperCoherenceWitness.higherDirectImageIsCoherentOverAffineBase

end DCAG.AlgebraicGeometry.ProperSupportCoherent

end
