/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/DerivedTensorSheafHomAdjunctionSlot.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Preliminaries.CohomologyOnSites.DerivedTensor.BraidingNatIso
public import Preliminaries.CohomologyOnSites.DerivedTensor.Associativity
public import Preliminaries.CohomologyOnSites.DerivedTensor.DerivedSymmetryAndUnit
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedCurryTargetNaturality
public import Preliminaries.CohomologyOnSites.Monoidal.InterfaceDerivedTensorComparison

/-!
# [Stacks, Tag 08J8] tensoring on the other side, and the diagonal of [Stacks, Tag 0BYS] it gives

Let `(C, O)` be a ringed site. [Stacks, Tag 08J8] fixes the *second* tensor slot, so the
adjunction `AlgebraicGeometry.RingedSite.derivedTensorSheafHomAdjunction` is

`- ⊗^𝐋_O B ⊣ RSheafHom(B, -)`,

whereas the derived tensor–Hom diagonal of [Stacks, Tag 0BYS] and the tensor–Hom adjunction at
`Ri_* 𝒪_Z` of
`DCAG.Duality.TensorHomTorAmplitude.tensorSheafHomAdjunctionAtPushforwardStructureSheaf` tensor
on the *first*. This file moves the slot and reads off the consequences.

Three things are needed and all three are now available. The commutativity constraint of
[Stacks, Tag 0FPT] is an isomorphism of bifunctors,
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.braidingNatIso`; a ringed site's two
independently chosen derived tensor products are isomorphic,
`DCAG.SheafOfModules.DerivedMonoidal.interfaceTensorCanonicalIso`; and flipping a bifunctor is
functorial, `CategoryTheory.flipFunctor`. Composing the three gives an isomorphism of bifunctors
`- ⊗^𝐋_O - ≅ (- ⊗^𝐋_O -)ᶠˡⁱᵖ` for the tensor product [Stacks, Tag 08J8] is stated over, and
`CategoryTheory.Adjunction.ofNatIsoLeft` at its value at `B` moves the slot.

With the slot moved, `CategoryTheory.Adjunction.tensorHomDiagonal` applies, and the
interchange it asks for is
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.middleSwapIso`. The result is a morphism

`K ⊗^𝐋_O RSheafHom(M, L) ⟶ RSheafHom(M, K ⊗^𝐋_O L)`

of the type of the diagonal of [Stacks, Tag 0BYS], **at an arbitrary ringed site and an
arbitrary `M`**, built from [Stacks, Tag 08J8] and from nothing else, with the adjunction
equation that pins it down.

## Main results

* `AlgebraicGeometry.RingedSite.derivedTensorSheafHomAdjunction_counit_app`: **the counit of
  [Stacks, Tag 08J8] is the derived evaluation morphism** `RSheafHom(B, Z) ⊗^𝐋_O B ⟶ Z`, the
  transpose of the identity under the tensor–internal-Hom bijection.

## What this is for, and what it is not

`AlgebraicGeometry.RingedSite.derivedTensorHomDiagonal` is the class of the complex-level
morphism of [Stacks, Tag 0BYR] between a chosen K-flat and a chosen K-injective representative,
conjugated by two model comparisons. It is **not** identified with `curryTensorHomDiagonal`
here, and no tag is placed below: [Stacks, Tag 0BYS] sits on the complex-model morphism, and a
second registration on a morphism not compared with it would assert the identification that is
missing.

The comparison the route through `Ri_*` of [Stacks, Tag 0E2N] needs is an equation between the
complex-model diagonal and a morphism built by adjointness under the *composite* of
[Stacks, Tag 079W] and [Stacks, Tag 0A76], whose counit is assembled from the units and counits of
those two. It factors through `curryTensorHomDiagonal` into two equations, each stated between
morphisms already in the library:

* that `derivedTensorHomDiagonal` is `curryTensorHomDiagonal`, which lives entirely inside the
  derived-internal-Hom development: by `eq_curryTensorHomDiagonal` it is the adjunction equation
  for the complex-model morphism, and by
  `derivedTensorSheafHomAdjunction_counit_app` the counit occurring in it is the transpose of the
  identity under `AlgebraicGeometry.RingedSite.derivedCurryHomEquiv`, with no pushforward and no
  projection formula in sight;
* that the two adjunctions `B ⊗^𝐋_O - ⊣ RSheafHom(B, -)` at `B = Ri_* 𝒪_Z` — this one and the
  composite one — agree. By `CategoryTheory.Adjunction.tensorHomDiagonal_eq_of_counit_eq` the
  diagonal depends on an adjunction only through its **counit**, so what has to be compared is
  the evaluation morphism of [Stacks, Tag 08J8] with the evaluation morphism assembled from
  [Stacks, Tag 079W] and [Stacks, Tag 0A76]; the units need not be compared separately, and a
  note of
`StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportSiteTensorHomDiagonal.lean`
  that put the comparison at the units is corrected there.

## Implementation notes

The hom-set equivalence of [Stacks, Tag 08J8] is an explicit `Equiv` whose inverse function is
`derivedCurryHomEquiv` itself, so the counit — the value of that inverse at an identity — is
reached by rewriting with `CategoryTheory.Adjunction.mkOfHomEquiv_counit_app` and then
`Equiv.symm_mk` and `Equiv.coe_fn_mk`. Closing the same goal by `rfl` exhausts the recursion
depth at these arguments, and raising that limit by a compiler option is a workaround this
development does not accept; this is the discipline recorded in
`library/Preliminaries/CohomologyOnSites/InternalHom/DerivedCurryTargetNaturality.lean`.

Everything else below is a term or a single `exact`, with the rewriting done one level up over an
abstract bifunctor in `StacksFrontier/CategoryTheory/Adjunction/TensorHomDiagonal.lean`.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
* [Stacks Project, Tag 0BYS](https://stacks.math.columbia.edu/tag/0BYS)
* [Stacks Project, Tag 0BYR](https://stacks.math.columbia.edu/tag/0BYR)
* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
* [Stacks Project, Tag 0E2N](https://stacks.math.columbia.edu/tag/0E2N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open DCAG.DerivedTensor.RingedSite

namespace AlgebraicGeometry.RingedSite

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance] _root_.SheafOfModules.monoidalCategorySheafTensor
  _root_.SheafOfModules.symmetricCategorySheafTensor
  _root_.SheafOfModules.monoidalPreadditiveSheafTensor
  _root_.SheafOfModules.monoidalClosedSheafTensor
  _root_.SheafOfModules.preservesColimit_tensorRight_sheafTensor

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [(DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((DCAG.SheafOfModules.Tensor.sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : HomologicalComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf.{u, u,
    u} X.O))
      (ComplexShape.up ℤ)),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (DCAG.SheafOfModules.Tensor.sheafTensor X.O)
      (ComplexShape.up ℤ)]

/-! ### The counit of [Stacks, Tag 08J8] -/

/-- **The counit of [Stacks, Tag 08J8] is the derived evaluation morphism**

`RSheafHom(B, Z) ⊗^𝐋_O B ⟶ Z`,

the transpose of the identity of `RSheafHom(B, Z)` under the tensor–internal-Hom bijection
`AlgebraicGeometry.RingedSite.derivedCurryHomEquiv`. The adjunction is built from that bijection
by `CategoryTheory.Adjunction.mkOfHomEquiv`, whose counit is the value of the inverse of the
hom-set equivalence at an identity, and that inverse is `derivedCurryHomEquiv` itself. -/
theorem derivedTensorSheafHomAdjunction_counit_app
    (B Z : DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O))) :
    (derivedTensorSheafHomAdjunction X B).counit.app Z =
      derivedCurryHomEquiv X (((derivedSheafHomBifunctor X).obj (op B)).obj Z) B Z (𝟙 _) := by
  rw [derivedTensorSheafHomAdjunction, Adjunction.mkOfHomEquiv_counit_app, Equiv.symm_mk,
    Equiv.coe_fn_mk]

end AlgebraicGeometry.RingedSite

end
