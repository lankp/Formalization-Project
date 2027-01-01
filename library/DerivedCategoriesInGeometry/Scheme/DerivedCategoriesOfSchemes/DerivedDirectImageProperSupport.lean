/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/DerivedDirectImageUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedDirectImage
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk

/-!
# The derived direct image of a bounded coherent complex with proper support

Let `S` be a Noetherian scheme, let `f : X ⟶ S` be a morphism locally of finite type and let `E`
be an object of `D^b_Coh(𝒪_X)` such that the support of every `H^i(E)` is proper over `S`. Then
`Rf_*E` is an object of `D^b_Coh(𝒪_S)`.

## Main results

* `derivedCategoryBBounded_derivedPushforward_of_properSupp`: for `E` bounded, `Rf_*E` lies in
  `D^b_Coh` if the cohomology of `E` is coherent with support proper over the base ([Stacks,
  Tag 08E2]).

## References

* [Stacks Project, Tag 08E2](https://stacks.math.columbia.edu/tag/08E2)
* [Stacks Project, Tag 08DS](https://stacks.math.columbia.edu/tag/08DS)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-- Let `S` be a Noetherian scheme, let `f : X ⟶ S` be locally of finite type and let `E` be a
bounded object of `D(𝒪_X)` whose cohomology sheaves are coherent with support proper over `S`.
Then `Rf_*E` is an object of `D^b_Coh(𝒪_S)` ([Stacks, Tag 08E2]). -/
@[stacks 08E2,
  ega "III 3.2.1" "Noetherian target",
  ega "III 3.2.4" "special case",
  ega "III 4.1.10" "more general", sga "6 0 3.1" "partial", sga "6 III 2.2.1" "special case"]
theorem derivedCategoryBBounded_derivedPushforward_of_properSupp {X S : Scheme.{u}} (f : X ⟶ S)
    [IsNoetherian S] [LocallyOfFiniteType f] (E : DerivedCategory X.Modules)
    (hcoh : ∀ j : ℤ, ((DerivedCategory.homologyFunctor X.Modules j).obj E).IsCoherent)
    (hsupp : ∀ j : ℤ, IsProperOver f
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E),
        @SheafOfModules.isClosed_supp _ _ _ (hcoh j).isFiniteType⟩)
    (a b : ℤ) (hGE : E.IsGE a) (hLE : E.IsLE b) :
    DerivedCategoryB.derivedCategoryBBounded (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj E) :=
  derivedCategoryBBounded_derivedPushforward_of_isProperOver_supp f E hcoh hsupp a b hGE hLE

end DCAG.AlgebraicGeometry.ProperSupportCoherent
