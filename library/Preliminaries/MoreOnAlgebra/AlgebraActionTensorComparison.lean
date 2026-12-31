/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/AlgebraActionTensorComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.BridgeA.Basic
public import Preliminaries.MoreOnAlgebra.Dualizing.BaseChangeComparison

/-!
# The functor of tensoring with an algebra

The action of `A` on `K ⊗ᴸ_R A` is natural in `K`: on morphisms it is given by the bifunctor
`- ⊗ᴸ_R -` of [stacks 0A63].

## References

* [Stacks Project, Tag 0E2A](https://stacks.math.columbia.edu/tag/0E2A)
* [Stacks Project, Tag 0661](https://stacks.math.columbia.edu/tag/0661)
* [Stacks Project, Tag 0GMT](https://stacks.math.columbia.edu/tag/0GMT)
* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 0BZM](https://stacks.math.columbia.edu/tag/0BZM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits DCAG.DerivedHom
open CochainComplex.DerivedExtensionScalars
open scoped ChangeOfRings

attribute [local instance] HasDerivedCategory.standard

namespace Dualizing

universe uR uA uRp uS uT w v

/-- Tensoring with the algebra computes its action on morphisms off the tensor bifunctor: the
projection formula's target `Dualizing.derivedExtendRestrictScalarsTensorFunctor` is the partial
application `DCAG.DerivedHom.DerivedHomAdjunction.tensorAt` of the bifunctor of
[stacks 0A63] at `Dualizing.derivedAlgebraSingle`, so this is one unfolding. -/
theorem derivedExtendRestrictScalarsTensorFunctor_map {S : Type uS} {T : Type uT} [CommRing S]
    [CommRing T] (g : S →+* T)
    {X Y : DerivedCategory (ModuleCat.{max w uS uT} S)} (h : X ⟶ Y) :
    (derivedExtendRestrictScalarsTensorFunctor.{uS, uT, w} g).map h =
      (derivedHomAdjunctionOverRing.{uS, max w uS uT, max w uS uT + 1} S).tensor.map
        ((h, 𝟙 (derivedAlgebraSingle.{uS, uT, w} g)) :
          (X, derivedAlgebraSingle.{uS, uT, w} g) ⟶
            (Y, derivedAlgebraSingle.{uS, uT, w} g)) :=
  rfl

end Dualizing
