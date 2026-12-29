/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/NoetherianExtension/Equivalence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineOpenPushforward
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorEquivalence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.NoetherianExtension.AffineOpenCompatible
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.NoetherianExtension.Basic
public import Preliminaries.Tags.StacksAttribute

/-!
# The derived category of quasi-coherent modules on a Noetherian scheme

Let `X` be a scheme and `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` the comparison functor of
[Stacks, Tag 06VT] from the derived category of the quasi-coherent `𝒪_X`-modules to the complexes
of `𝒪_X`-modules with quasi-coherent cohomology. If `X` is Noetherian, or quasi-compact and
separated, then `i_X` is an equivalence whose quasi-inverse is the derived coherator `RQ_X`
[Stacks, Tag 09T4].

## Main results

* `DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_isNoetherian`: the
  comparison functor of [Stacks, Tag 06VT] is an equivalence on a Noetherian scheme.

## Implementation notes

The statements are at the standard model `CategoryTheory.HasDerivedCategory.standard` of the two
derived categories of `X`, i.e. at `w = u + 1`, installed as a local instance of raised priority.

The quasi-inverse is identified for an arbitrary total right derived functor of the coherator
together with its derivation unit, since `RQ_X` is determined only up to canonical isomorphism.
The conclusion is stated after a `letI` introducing the equivalence, and is therefore wrapped in
`Nonempty`.

## References

* [Stacks Project, Tag 09T4](https://stacks.math.columbia.edu/tag/09T4)
* [Stacks Project, Tag 09T6](https://stacks.math.columbia.edu/tag/09T6)
* [Stacks Project, Tag 09T3](https://stacks.math.columbia.edu/tag/09T3)
* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 077P](https://stacks.math.columbia.edu/tag/077P)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u

namespace DCAG.DerivedQCoh

attribute [local instance 10000] HasDerivedCategory.standard

section Noetherian

/-- On a Noetherian scheme the comparison functor `i_X : D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` of
[Stacks, Tag 06VT] is an equivalence. -/
@[stacks 09T4 "equivalence"]
theorem derivedQuasicoherentComparison_isEquivalence_of_isNoetherian (X : Scheme.{u})
    [IsNoetherian X] : (derivedQuasicoherentComparison.{u + 1} X).IsEquivalence :=
  derivedQuasicoherentComparison_isEquivalence_of_affineOpenCompatible X
    (noetherianAffineOpenPushforwardCompatible X)

end Noetherian

end DCAG.DerivedQCoh

end
