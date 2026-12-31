/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/BoundedBelowUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedBelowDerivedDirectImage
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction

/-!
# The derived direct image of a bounded below coherent complex with proper support

Let `S` be a Noetherian scheme, `f : X ⟶ S` locally of finite type and `E` an object of
`D⁺_Coh(𝒪_X)` whose cohomology sheaves have support proper over `S`. Then `Rf_*E` is an object of
`D⁺_Coh(𝒪_S)`.

## Main results

In the namespace `DCAG.AlgebraicGeometry.ProperSupportCoherent`:

* `derivedCategoryBPlus_derivedPushforward_of_properSupp`: this statement.

## References

* [Stacks Project, Tag 0D0B](https://stacks.math.columbia.edu/tag/0D0B)
* [Stacks Project, Tag 02O5](https://stacks.math.columbia.edu/tag/02O5)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace DCAG.AlgebraicGeometry.ProperSupportCoherent

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- **[Stacks, Tag 0D0B].** Let `S` be a Noetherian scheme, `f : X ⟶ S` a morphism locally of finite
type and `E` an object of `D⁺_Coh(𝒪_X)` such that the support of `Hⁱ(E)` is proper over `S` for all
`i`. Then `Rf_*E` is an object of `D⁺_Coh(𝒪_S)`. See also [EGA, III 3.2.4], [EGA, III 4.1.10]. -/
@[stacks 0D0B, ega "III 3.2.1" "Noetherian target"]
theorem derivedCategoryBPlus_derivedPushforward_of_properSupp [IsNoetherian S]
    [LocallyOfFiniteType f] (E : DerivedCategory X.Modules)
    (hE : DerivedCategoryB.derivedCategoryBPlus (fun M : X.Modules ↦ M.IsCoherent) E)
    (hsupp : ∀ j : ℤ, IsProperOver f
      ⟨SheafOfModules.supp ((DerivedCategory.homologyFunctor X.Modules j).obj E),
        @SheafOfModules.isClosed_supp _ _ _ (hE.2 j).isFiniteType⟩) :
    DerivedCategoryB.derivedCategoryBPlus (fun N : S.Modules ↦ N.IsCoherent)
      ((derivedPushforwardModules f).obj E) :=
  derivedCategoryBPlus_derivedPushforward_of_isProperOver_supp f E hE hsupp

end DCAG.AlgebraicGeometry.ProperSupportCoherent
