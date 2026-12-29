/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Meromorphic/TensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Meromorphic.Denominators
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.SheavesOfModules.Invertible
public import SchemeTheory.LimitsOfSchemes.Invertible

/-!
# The sheaf of meromorphic sections of `L` is `L ⊗ K_X`

Let `X` be a scheme and `L` a sheaf of `𝒪_X`-modules. The sheaf `K_X(L)` of meromorphic
sections of `L` is defined as the extension of scalars of `L` along the canonical morphism
`𝒪_X ⟶ K_X` into the sheaf of total quotient rings. The Stacks project instead writes it as
the tensor product `L ⊗_{𝒪_X} K_X`. This file identifies the two, by specialising the general
comparison of extension of scalars with the sheafified tensor product to the morphism
`𝒪_X ⟶ K_X`.

The point of the identification is that the right-hand side is the image of `K_X` under the
functor `L ⊗_{𝒪_X} -`, which is an equivalence when `L` is invertible. So for invertible `L`
every statement about `K_X` transports to `K_X(L)`, which is the reduction "we may assume
`L = 𝒪_X`" that the source makes when it describes the ideal of denominators locally.

## Main definitions

* `AlgebraicGeometry.totalQuotientSheafAsModule`: `K_X`, read as a sheaf of `𝒪_X`-modules by
  restriction of scalars along `𝒪_X ⟶ K_X`.

## Implementation notes

The general comparison is
`DCAG.Sheaves.ChangeOfRings.changeOfRingsCompRestrictScalarsIso`, a natural isomorphism of
functors on sheaves of `𝒪_X`-modules; everything here is that isomorphism evaluated at `L`,
together with `DCAG.SheafOfModules.Invertible.tensorLeftFunctorSwap` for the braiding.

`AlgebraicGeometry.meromorphicSectionSheaf` fixes the two sheafification instances by a `letI`
rather than taking them from instance search. Both classes are propositions, so the instances
chosen here and the ones fixed there are the same by proof irrelevance and the comparison
applies with no transport.

## References

* [Stacks Project, Tag 01X4](https://stacks.math.columbia.edu/tag/01X4)
* [Stacks Project, Tag 02P0](https://stacks.math.columbia.edu/tag/02P0)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (X : Scheme.{u})

/-- The sheaf `K_X` of total quotient rings, read as a sheaf of `𝒪_X`-modules by restriction of
scalars along `𝒪_X ⟶ K_X`. This is the module that `K_X(-)` tensors by.

It is `DCAG.Sheaves.RingedToposModules.ringModSheaf` at `θ = 𝒪_X ⟶ K_X`, named here only
because that general declaration sits inside a `[SmallCategory C]` section of
`library/SchemeTheory/Divisors/Meromorphic/DenominatorsInclusion.lean`; do not coin a
third name for it. -/
def totalQuotientSheafAsModule :
    SheafOfModules.{u} (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
      X.sheaf) :=
  (SheafOfModules.restrictScalars (toTotalQuotientRingSheaf X)).obj
    (SheafOfModules.unit
      (DCAG.Sheaves.Differentials.ringSheaf (J := Opens.grothendieckTopology X)
        X.totalQuotientSheaf))

end AlgebraicGeometry
