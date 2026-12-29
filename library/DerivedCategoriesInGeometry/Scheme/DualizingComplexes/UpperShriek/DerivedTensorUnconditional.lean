/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/UpperShriek/DerivedTensorUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.CanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundlePerfect
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.CompleteIntersection
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.DerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.OpenImmersion
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundleConjugation
public import Preliminaries.MoreOnAlgebra.Perfect.LargeUniverse
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomPerfectTensor
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityInvertibleKernel
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.Finiteness.ModuleFinitePresentation
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.BaseChange
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.RingEquivIso
public import Mathlib.Algebra.Homology.Double
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.TensorComplex.TensorUnitIso
public import Preliminaries.MoreOnAlgebra.CompleteIntersection

/-!
# The upper shriek formalism at module universe equal to the ring universe

`Dualizing.upperShriekFunctor_iso_derivedExtensionScalars_of_bijective` (Stacks 0C0H) carries
`Dualizing.PolynomialEvalDuality`, the conclusion of Stacks 0BZH at the evaluation surjections.
That hypothesis is proved, as `Dualizing.polynomialEvalDuality`, so this file states that case of
Stacks 0C0H, a bijective ring map, with nothing carried.

The file also records the readings of Stacks 0BZU and Stacks 0E4B at module universe equal to the
ring universe. Those two tags hold at an arbitrary module universe, in
`DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.DerivedTensor` and
`DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.CompleteIntersection`; the
statements here are
those read at `v = u`, which is the generality the rest of this module works in, together with
`Dualizing.PolynomialPresentation.tensorFormula`, which builds the isomorphism at the *canonical*
Tate tensor factor and so makes no choice at all.

## Main results

* `Dualizing.PolynomialPresentation.nonempty_upperShriekFunctor_iso_derivedTensorProduct` —
  **Stacks 0BZU at module universe equal to the ring universe.**
* `nonempty_upperShriekFunctor_iso_derivedTensorProduct_of_perfect`, in that same
  namespace — **the same, with perfectness taken in the hypothesis shape of Stacks 0BZU itself**:
  that of a perfect homomorphism, rather than that of a perfect module over the polynomial
  algebra of the presentation.
* `Dualizing.PolynomialPresentation.tensorFormula` — **Stacks 0BZU with the isomorphism built at
  the canonical tensor factor**, with no existential witness chosen anywhere.

## Implementation notes

*Why `v = u` is still worth stating.* Stacks 0BZE is proved by
`Dualizing.exists_derivedHom_iso_derivedTensor` through a Tate resolution, and the differential
graded chapter (Tag 09JJ) states that argument at module universe equal to the ring universe:
`DifferentialGradedModule.degreeZeroDerivedEquivalence` reads the two derived categories as
`derivedCategory' (degreeZero R A) ≌ DerivedCategory (ModuleCat.{u} A)` for `R A : Type u`. So
`Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect` is a `v = u` statement, and
it is what `Dualizing.PolynomialPresentation.tensorFormula` uses — through
`Dualizing.derivedHomIsoCanonicalDerivedTensorOfPerfect`, which names the Tate resolution and is
therefore data rather than an existential witness. That canonicity is available at `v = u` and
nowhere else, which is why the data-valued form of Stacks 0BZU lives here.

The *propositional* forms need no such restriction.
`Dualizing.nonempty_derivedHom_iso_canonicalDerivedTensor_of_perfect_anyModuleUniverse` of
`DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundlePerfectAnyModuleUniverse`
renames the rings
along `ULift.ringEquiv` — for `R : Type u` the ring `ULift.{max v u} R` lives in the universe of
its own modules — and carries the three functors of the statement across the resulting
equivalence of derived categories: derived coextension of scalars by
`DCAG.DerivedRingEquivIso.derivedHomRingEquivIso`, and derived extension of scalars with
the derived change-of-rings tensor product by
`DCAG.DerivedRingEquivIso.derivedTensorBundleRingEquivIsoOfFactorIso`.

*What is still only `Nonempty`.* `Dualizing.PolynomialPresentation.tensorFormula` builds the
isomorphism, but at the tensor factor its own construction produces rather than at
`Dualizing.derivedTensorProductOver f (φ^!(R))`, whose factor is the representative of `φ^!(R)`
chosen by `objPreimage`. Passing between the two is
`Dualizing.InvertibleKernel.derivedTensorIsoOfDerivedIso`, which splits an isomorphism of `D(A)`
into a right fraction of quasi-isomorphisms by `DerivedCategory.right_fac` and so is a choice.
That is the one remaining non-canonical input of
`Dualizing.PolynomialPresentation.nonempty_upperShriekFunctor_iso_derivedTensorProduct`, and it
is the price of naming the factor `φ^!(R)` rather than a complex.

## References

* [Stacks Project, Tag 0BZU](https://stacks.math.columbia.edu/tag/0BZU)
* [Stacks Project, Tag 0E4B](https://stacks.math.columbia.edu/tag/0E4B)
* [Stacks Project, Tag 0C0H](https://stacks.math.columbia.edu/tag/0C0H)
* [Stacks Project, Tag 0BZE](https://stacks.math.columbia.edu/tag/0BZE)
-/

@[expose] public noncomputable section

open CategoryTheory CochainComplex CochainComplex.DerivedTensor

attribute [local instance 10000] HasDerivedCategory.standard

universe u v

namespace Dualizing.PolynomialPresentation

variable {R A : Type u} [CommRing R] [CommRing A] {f : R →+* A}

/-- **Stacks 0BZU, with no carried hypothesis.** Let `φ : R → A` be a ring homomorphism and `p` a
polynomial presentation of it whose polynomial algebra makes `A` a perfect
module. Then the algebraic upper shriek functor of `p` is derived tensor product over `R` with
the single object `φ^!(R)` of `D(A)`.

This is `Dualizing.PolynomialPresentation.upperShriekFunctor_iso_derivedTensorProduct` read at
module universe equal to the ring universe, which is the generality the rest of this module works
in; that statement holds at any module universe. -/
@[stacks 0BZU "at an arbitrary polynomial presentation, at module universe equal to the ring \
universe; the same statement at an arbitrary module universe is \
Dualizing.PolynomialPresentation.upperShriekFunctor_iso_derivedTensorProduct"]
theorem nonempty_upperShriekFunctor_iso_derivedTensorProduct
    (p : PolynomialPresentation f)
    (hp : letI : Module p.Poly A := Module.compHom A p.toRingHom
      DCAG.Perfect.IsPerfectModule.{u, u, u + 1} (R := p.Poly) A) :
    letI : MonoidalCategoryStruct (ModuleCat.{u} R) :=
      ModuleCat.liftedModuleMonoidalStruct.{u, u}
    letI : MonoidalCategory (ModuleCat.{u} R) :=
      ModuleCat.liftedModuleMonoidal.{u, u}
    let R₀ := (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj
      (MonoidalCategoryStruct.tensorUnit (ModuleCat.{u} R))
    Nonempty (p.upperShriekFunctor.{u, u} ≅
      derivedTensorProductOver.{u, u} f (p.upperShriekFunctor.{u, u}.obj R₀)) :=
  p.upperShriekFunctor_iso_derivedTensorProduct.{u, u} hp

end Dualizing.PolynomialPresentation

end
